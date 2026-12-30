//! 无第三方依赖的确定性解析器模糊冒烟：固定种子生成畸形/随机输入，断言绝不 panic。

use yue_bank::{parse_hex, Manifest};
use yue_codec::lossy_wire;
use yue_codec::{
    FrameConfig, FrameDecoder, FrameEncoder, FrameError, ImaAdpcmBackend, LossyDecoder,
    LossyEncoder, PcmFrameDecoder, LOSSY_HEADER_BYTES,
};
use yue_graph::{
    compile_exec, compile_exec_with_resampling, BiquadCoeffs, ExecError, ExecNode, Executor, Rate,
    ResampleMode, BIQUAD_COEF_MAX, MAX_SLEW_STEP,
};
use yue_phys::{decode_abi_impulse_v1, parse_events, parse_manifest};
use yue_resample::{Resampler, MAX_HALF_LEN, MAX_PHASES};
use yue_voice::{Pool, StartOutcome, VoiceState};

fn exercise_frame_decoders(data: &[u8]) {
    let cfg = FrameConfig::new(48_000, 1, 8).expect("valid test config");
    let mut pcm = PcmFrameDecoder::new(cfg).expect("pcm decoder");
    let mut pcm_out = Vec::new();
    let _ = pcm.decode_into(data, &mut pcm_out);

    let backend = ImaAdpcmBackend::new(cfg).expect("adpcm backend");
    let mut lossy = LossyDecoder::new(cfg, backend).expect("lossy decoder");
    let mut lossy_out = Vec::new();
    let _ = lossy.decode_into(data, &mut lossy_out);
    let mut concealed = Vec::new();
    let _ = lossy.conceal_into(&mut concealed);
}

fn decode_lossy_checked(
    dec: &mut LossyDecoder<ImaAdpcmBackend>,
    packet: &[u8],
    out: &mut Vec<i16>,
    sample_count: usize,
    payload_bytes: u32,
) -> bool {
    let before_index = dec.expected_index();
    let before_len = out.len();
    match dec.decode_into(packet, out) {
        Ok(info) => {
            assert_eq!(info.frame_index, before_index);
            assert_eq!(dec.expected_index(), before_index.wrapping_add(1));
            assert_eq!(out.len(), before_len + sample_count);
            assert_eq!(info.payload_bytes, payload_bytes);
            assert!(!info.concealed);
            true
        }
        Err(_) => {
            assert_eq!(dec.expected_index(), before_index);
            assert_eq!(out.len(), before_len);
            false
        }
    }
}

fn exercise_frame_codec(data: &[u8]) {
    if data.len() < 6 {
        return;
    }
    let raw_rate = u32::from(data[0]) | (u32::from(data[1]) << 8) | (u32::from(data[2]) << 16);
    let sample_rate = 1 + raw_rate % 192_000;
    let channels = 1 + data[3] % 2;
    let samples_per_channel = 1 + u16::from(data[4] % 32);
    let cfg = match FrameConfig::new(sample_rate, channels, samples_per_channel) {
        Ok(c) => c,
        Err(_) => return,
    };
    let sample_count = cfg.sample_count();
    let payload_bytes = match u32::try_from(ImaAdpcmBackend::payload_bytes(&cfg)) {
        Ok(n) => n,
        Err(_) => return,
    };
    let start_index = match data[5] % 4 {
        0 => 0,
        1 => u32::MAX - 1,
        2 => u32::MAX,
        _ => u32::from_le_bytes([data[0], data[1], data[2], data[3]]),
    };
    let backend = match ImaAdpcmBackend::new(cfg) {
        Ok(b) => b,
        Err(_) => return,
    };
    let mut encoder = match LossyEncoder::with_start_index(cfg, backend.clone(), start_index) {
        Ok(e) => e,
        Err(_) => return,
    };
    let mut decoder = match LossyDecoder::with_start_index(cfg, backend, start_index) {
        Ok(d) => d,
        Err(_) => return,
    };
    let mut packets: Vec<Vec<u8>> = Vec::new();
    let mut decoded: Vec<i16> = Vec::new();
    for chunk in data[6..].chunks(4).take(48) {
        let op = chunk[0] % 8;
        let arg1 = chunk.get(1).copied().unwrap_or(0);
        let arg2 = chunk.get(2).copied().unwrap_or(0);
        match op {
            0 => {
                let pcm: Vec<i16> = (0..sample_count)
                    .map(|k| {
                        let b = chunk[k % chunk.len()];
                        (i16::from(b) - 128) * 200
                    })
                    .collect();
                let before_index = encoder.next_index();
                let mut packet = vec![0x5Au8; 3];
                let info = encoder
                    .encode_into(&pcm, &mut packet)
                    .expect("valid IMA frame encodes");
                assert_eq!(info.frame_index, before_index);
                assert_eq!(info.payload_bytes, payload_bytes);
                assert_eq!(encoder.next_index(), before_index.wrapping_add(1));
                assert_eq!(&packet[..3], &[0x5A; 3]);
                assert_eq!(
                    packet.len(),
                    3 + LOSSY_HEADER_BYTES + payload_bytes as usize
                );
                packets.push(packet[3..].to_vec());
                if packets.len() > 8 {
                    packets.remove(0);
                }
            }
            1 => {
                if let Some(packet) = packets.last() {
                    let _ = decode_lossy_checked(
                        &mut decoder,
                        packet,
                        &mut decoded,
                        sample_count,
                        payload_bytes,
                    );
                }
            }
            2 => {
                if let Some(last) = packets.last().cloned() {
                    let mut bad = last;
                    match arg1 % 3 {
                        0 => {
                            let keep = arg2 as usize % bad.len();
                            bad.truncate(keep);
                        }
                        1 => {
                            let idx = arg2 as usize % bad.len();
                            bad[idx] ^= 1;
                        }
                        _ => bad.push(0xAA),
                    }
                    let accepted = decode_lossy_checked(
                        &mut decoder,
                        &bad,
                        &mut decoded,
                        sample_count,
                        payload_bytes,
                    );
                    assert!(!accepted, "corrupted packet must not decode");
                }
            }
            3 => {
                let before_index = decoder.expected_index();
                let before_len = decoded.len();
                let info = decoder.conceal_into(&mut decoded).expect("conceal");
                assert!(info.concealed);
                assert_eq!(info.frame_index, before_index);
                assert_eq!(info.payload_bytes, 0);
                assert_eq!(decoder.expected_index(), before_index.wrapping_add(1));
                assert_eq!(decoded.len(), before_len + sample_count);
                assert!(decoded[before_len..].iter().all(|&x| x == 0));
            }
            4 => {
                encoder.reset();
                decoder.reset();
                assert_eq!(encoder.next_index(), 0);
                assert_eq!(decoder.expected_index(), 0);
            }
            5 => {
                let wrong_len = if arg1 & 1 == 0 {
                    sample_count - 1
                } else {
                    sample_count + 1
                };
                let wrong = vec![0i16; wrong_len];
                let before_index = encoder.next_index();
                let mut out = vec![0xA5u8; 3];
                let res = encoder.encode_into(&wrong, &mut out);
                assert!(matches!(res, Err(FrameError::WrongFrameSize { .. })));
                assert_eq!(encoder.next_index(), before_index);
                assert_eq!(out, vec![0xA5u8; 3]);
            }
            6 => {
                if !packets.is_empty() {
                    let packet = &packets[arg1 as usize % packets.len()];
                    let _ = decode_lossy_checked(
                        &mut decoder,
                        packet,
                        &mut decoded,
                        sample_count,
                        payload_bytes,
                    );
                }
            }
            _ => {
                let _ = decode_lossy_checked(
                    &mut decoder,
                    &chunk[1..],
                    &mut decoded,
                    sample_count,
                    payload_bytes,
                );
            }
        }
    }
}

fn exercise_voice_pool(data: &[u8]) {
    if data.is_empty() {
        return;
    }
    let max_active = usize::from(data[0] % 8) + 1;
    let mut pool = Pool::new(max_active);
    let mut ids: Vec<u32> = Vec::new();
    for chunk in data[1..].chunks(4) {
        let op = chunk[0] % 5;
        let a = chunk.get(1).copied().unwrap_or(0);
        let b = chunk.get(2).copied().unwrap_or(0);
        let pick_id = || {
            if ids.is_empty() {
                u32::from(b)
            } else {
                ids[usize::from(b) % ids.len()]
            }
        };
        match op {
            0 | 1 => match pool.start(a, u64::from(a) * 17) {
                StartOutcome::Started(id) | StartOutcome::Virtualized(id) => ids.push(id),
                StartOutcome::Stolen { id, victim } => {
                    assert_eq!(pool.get(victim).map(|v| v.state), Some(VoiceState::Stopped));
                    ids.push(id);
                }
            },
            2 => {
                let _ = pool.stop(pick_id());
            }
            3 => {
                let _ = pool.revive(pick_id());
            }
            _ => {
                let active = pool.active();
                assert!(active <= max_active);
                let mut buf = vec![0u32; active];
                assert_eq!(pool.active_ids_into(&mut buf), Ok(active));
                assert_eq!(buf, pool.active_ids());
                if active > 0 {
                    let mut small = vec![0xAAAA_AAAAu32; active - 1];
                    assert_eq!(pool.active_ids_into(&mut small), Err(active));
                    assert!(small.iter().all(|&x| x == 0xAAAA_AAAA));
                }
            }
        }
        assert!(pool.active() <= max_active);
    }
}

fn exercise_graph(data: &[u8]) {
    if data.is_empty() {
        return;
    }
    let count = usize::from(data[0] % 13);
    let mut nodes = Vec::with_capacity(count);
    for i in 0..count {
        let base = 1 + i * 4;
        let b = |k: usize| data.get(base + k).copied().unwrap_or(0);
        let rate = Rate::new(u32::from(b(0) % 7) + 1, u32::from((b(0) / 7) % 7) + 1)
            .expect("nonzero rate");
        let mut node = match if i == 0 { 0 } else { b(1) % 16 } {
            0 => ExecNode::source(format!("n{i}"), rate),
            1 => {
                let input = b(2) as usize % i;
                let gain = i32::from(b(3) as i8) * 1024;
                ExecNode::gain(format!("n{i}"), rate, input, gain)
            }
            2 => {
                let fan_in = 1 + (b(2) as usize % i.min(3));
                let inputs = (0..fan_in)
                    .map(|k| (usize::from(b(3)) + k * 7) % i)
                    .collect();
                ExecNode::mix(format!("n{i}"), rate, inputs)
            }
            3 => {
                let input = b(2) as usize % i;
                let len = [1usize, 3, 5][usize::from(b(3) % 3)];
                let taps = (0..len)
                    .map(|k| i32::from(b(4 + k).wrapping_mul(37) as i8) * 4096)
                    .collect();
                ExecNode::fir(format!("n{i}"), rate, input, taps)
            }
            4 => {
                let input = b(2) as usize % i;
                let coeff_at = |k: usize| -> i64 {
                    match b(2) % 4 {
                        0 => BIQUAD_COEF_MAX,
                        1 => -BIQUAD_COEF_MAX,
                        _ => i64::from(b(4 + k) as i8) << 23,
                    }
                };
                let coeffs = BiquadCoeffs::new(
                    coeff_at(0),
                    coeff_at(1),
                    coeff_at(2),
                    coeff_at(3),
                    coeff_at(4),
                );
                ExecNode::biquad(format!("n{i}"), rate, input, coeffs)
            }
            6 => {
                let a = b(2) as usize % i;
                let c = b(3) as usize % i;
                ExecNode::mul(format!("n{i}"), rate, a, c)
            }
            7 => {
                let input = b(2) as usize % i;
                let step = match b(3) % 4 {
                    0 => 0,
                    1 => MAX_SLEW_STEP,
                    2 => i64::from(b(3)) << 22,
                    _ => ((i64::from(b(3)) << 24) | (i64::from(b(2)) << 12)) % (MAX_SLEW_STEP + 1),
                };
                ExecNode::slew(format!("n{i}"), rate, input, step)
            }
            8 => {
                let input = b(2) as usize % i;
                let r = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    2 => 1 << 29,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::dcblock(format!("n{i}"), rate, input, r)
            }
            9 => {
                let input = b(2) as usize % i;
                let limit = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    2 => 1 << 29,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::clamp(format!("n{i}"), rate, input, limit)
            }
            10 => {
                let input = b(2) as usize % i;
                ExecNode::abs(format!("n{i}"), rate, input)
            }
            11 => {
                let input = b(2) as usize % i;
                let bias = match b(3) % 4 {
                    0 => -(1 << 30),
                    1 => 0,
                    2 => 1 << 30,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::bias(format!("n{i}"), rate, input, bias)
            }
            12 => {
                let value = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    2 => -(1 << 30),
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::constant(format!("n{i}"), rate, value)
            }
            13 => {
                let a = b(2) as usize % i;
                let c = (a + 1 + usize::from(b(3)) % i) % i;
                ExecNode::min(format!("n{i}"), rate, a, c)
            }
            14 => {
                let a = b(2) as usize % i;
                let c = (a + 1 + usize::from(b(3)) % i) % i;
                ExecNode::max(format!("n{i}"), rate, a, c)
            }
            15 => {
                let input = b(2) as usize % i;
                ExecNode::square(format!("n{i}"), rate, input)
            }
            _ => {
                let input = b(2) as usize % i;
                let k = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::onepole(format!("n{i}"), rate, input, k)
            }
        };
        if b(3) % 5 == 0 && !matches!(node.op, yue_graph::Op::Fir) {
            node = node.with_latency(u32::from(b(3)) % 33);
        }
        nodes.push(node);
    }
    let tail = data.get(1 + count * 4).copied().unwrap_or(0);
    let master = if nodes.is_empty() {
        0
    } else {
        usize::from(tail) % nodes.len()
    };
    let max_block = 1 + usize::from(tail % 32);
    if tail & 0x80 != 0 {
        let rate = Rate::new(1, 1).expect("unit rate");
        let cyclic = vec![
            ExecNode::gain("a", rate, 1, 0),
            ExecNode::gain("b", rate, 0, 0),
        ];
        assert_eq!(compile_exec(&cyclic, 0), Err(ExecError::Cycle));
        assert_eq!(
            compile_exec_with_resampling(&cyclic, 0, ResampleMode::PolyphaseFir),
            Err(ExecError::Cycle)
        );
    }
    for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
        let _ = compile_exec(&nodes, master);
        let _ = compile_exec_with_resampling(&nodes, master, mode);
        if let Ok(mut executor) = Executor::prepare_with_resampling(&nodes, master, max_block, mode)
        {
            let source_count = executor.compiled().source_nodes.len();
            let source_buf: Vec<i32> = data
                .iter()
                .take(32)
                .map(|&x| i32::from(x as i8) * 512)
                .collect();
            let sources: Vec<&[i32]> = (0..source_count).map(|_| source_buf.as_slice()).collect();
            let mut out = vec![0i32; executor.max_output_block()];
            for _ in 0..5 {
                match executor.process_block(max_block, &sources, &mut out) {
                    Ok(written) => assert!(written <= out.len()),
                    Err(_) => break,
                }
            }
        }
    }
}

fn exercise_resampler(data: &[u8]) {
    if data.len() < 8 {
        return;
    }
    let up_any = u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
    let down_any = u32::from_le_bytes([data[4], data[5], data[6], data[7]]);
    let _ = Resampler::plan_default(up_any, down_any);
    let _ = Resampler::default_work_samples(up_any, down_any);
    let flag = data.get(3).copied().unwrap_or(0);
    let (up, down) = match flag {
        0xFF => (MAX_PHASES, 1),
        0xFE => (160, 147),
        0xFD => (1, 1_000_000),
        0xFC => (2047, 1_000_000),
        _ => (1 + u32::from(data[0]) % 64, 1 + u32::from(data[1]) % 64),
    };
    let half = match flag {
        0xFB => MAX_HALF_LEN,
        0xFA => 1,
        _ => 1 + usize::from(data.get(2).copied().unwrap_or(0) % 8),
    };
    if let Ok(mut resampler) = Resampler::with_half_len(up, down, half) {
        assert_eq!(resampler.up(), up / gcd(up, down));
        assert_eq!(resampler.down(), down / gcd(up, down));
        let input_len = if up >= 512 { 4 } else { data.len().min(32) };
        let input: Vec<i32> = data
            .iter()
            .take(input_len)
            .map(|&b| i32::from(b as i8) * 4096)
            .collect();
        let capacity = resampler
            .output_capacity(input.len())
            .unwrap_or(0)
            .min(32768);
        let mut out = vec![0i32; capacity.max(32768)];
        let _ = resampler.process_into(&input, &mut out);
        let _ = resampler.flush_into(&mut out);
        let _ = resampler.output_capacity(usize::MAX);
        resampler.reset();
    }
    let _ = Resampler::with_half_len(up_any, down_any, usize::from(data[2]));
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn bytes(&mut self, max: usize) -> Vec<u8> {
        let n = (self.next() as usize) % (max + 1);
        (0..n).map(|_| (self.next() & 0xff) as u8).collect()
    }
}

#[test]
fn parsers_survive_deterministic_adversarial_smoke() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let ascii = b"{}[]\":,.0123456789abcdefABCDEF\\u\n\r\t -+eE manifest events v frame position normal energy material checksum source sample_rate channels frame_count delay_samples";
    for i in 0..3_000 {
        let mut data = rng.bytes(192);
        if i % 3 == 0 {
            let n = (rng.next() as usize) % 160;
            data.clear();
            for _ in 0..n {
                data.push(ascii[(rng.next() as usize) % ascii.len()]);
            }
        }
        let _ = yue_codec::decode_rle(&data);
        let _ = yue_codec::decode_wav(&data);
        exercise_frame_decoders(&data);
        exercise_frame_codec(&data);
        exercise_voice_pool(&data);
        exercise_graph(&data);
        exercise_resampler(&data);
        let _ = decode_abi_impulse_v1(&data, 0);
        let _ = decode_abi_impulse_v1(&data, 4096);
        if let Ok(text) = std::str::from_utf8(&data) {
            let _ = Manifest::parse(text);
            let _ = parse_manifest(text);
            let _ = parse_events(text, 0);
            let _ = parse_events(text, 4096);
            let _ = yue_phys::parse_bundle(text, text);
            let _ = parse_hex(text);
        }
        if let Ok(header) = lossy_wire::read_header(&data) {
            let _ = lossy_wire::validate_magic(&header);
            let _ = lossy_wire::validate_version(&header);
            let _ = lossy_wire::validate_format(&header, 240);
            let _ = lossy_wire::validate_reserved(&header);
            let _ = lossy_wire::check_packet_len(data.len(), header.payload_len);
            if data.len() > lossy_wire::LOSSY_PREFIX_BYTES {
                let start = lossy_wire::LOSSY_HEADER_BYTES.min(data.len());
                let _ = lossy_wire::verify_crc(
                    &data[..lossy_wire::LOSSY_PREFIX_BYTES],
                    &data[start..],
                    header.crc32,
                );
            }
        }
    }
}

#[test]
fn committed_fuzz_seed_corpus_is_exercised() {
    use std::fs;
    use std::path::PathBuf;

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fuzz/corpus");
    let mut total = 0usize;
    let mut rle_seen = 0usize;
    let mut dir = fs::read_dir(&root).expect("fuzz corpus directory");
    let mut target_dirs: Vec<PathBuf> = dir
        .by_ref()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    target_dirs.sort();
    for target_dir in target_dirs {
        let name = target_dir
            .file_name()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let mut files = fs::read_dir(&target_dir).expect("corpus target directory");
        let mut entries: Vec<PathBuf> = files
            .by_ref()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        entries.sort();
        assert!(!entries.is_empty(), "corpus dir {name} must not be empty");
        for path in entries {
            let data = fs::read(&path).expect("seed readable");
            total += 1;
            match name.as_str() {
                "rle" => {
                    rle_seen += 1;
                    let _ = yue_codec::decode_rle(&data);
                    let _ = lossy_wire::read_header(&data);
                }
                "manifest" => {
                    if let Ok(text) = std::str::from_utf8(&data) {
                        let _ = Manifest::parse(text);
                        let _ = parse_hex(text);
                        let _ = yue_bank::ManifestSignature::parse(text);
                    }
                }
                "phys" => {
                    if let Ok(text) = std::str::from_utf8(&data) {
                        let _ = parse_manifest(text);
                        let _ = parse_events(text, 1024);
                        let _ = parse_events(text, 0);
                        let _ = yue_phys::parse_bundle(text, text);
                    }
                    let _ = decode_abi_impulse_v1(&data, 1024);
                    let _ = decode_abi_impulse_v1(&data, 0);
                }
                "lossy_wire" => {
                    if let Ok(header) = lossy_wire::read_header(&data) {
                        let _ = lossy_wire::validate_magic(&header);
                        let _ = lossy_wire::validate_version(&header);
                        let _ = lossy_wire::validate_format(&header, 240);
                        let _ = lossy_wire::validate_reserved(&header);
                        let _ = lossy_wire::check_packet_len(data.len(), header.payload_len);
                        if data.len() > lossy_wire::LOSSY_PREFIX_BYTES {
                            let start = lossy_wire::LOSSY_HEADER_BYTES.min(data.len());
                            let _ = lossy_wire::verify_crc(
                                &data[..lossy_wire::LOSSY_PREFIX_BYTES],
                                &data[start..],
                                header.crc32,
                            );
                        }
                    }
                }
                "wav" => {
                    let _ = yue_codec::decode_wav(&data);
                }
                "frame" => {
                    exercise_frame_decoders(&data);
                }
                "frame_codec" => exercise_frame_codec(&data),
                "voice" => exercise_voice_pool(&data),
                "graph" => exercise_graph(&data),
                "resample" => exercise_resampler(&data),
                other => panic!("unknown corpus target dir: {other}"),
            }
        }
    }
    assert!(total >= 70, "expected committed seed files, got {total}");
    assert!(rle_seen >= 5, "expected RLE seeds, got {rle_seen}");
}

#[test]
fn committed_valid_frame_seeds_reach_backend_decode() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fuzz/corpus/frame");
    let cfg = FrameConfig::new(48_000, 1, 8).expect("valid test config");
    let yfr1 = std::fs::read(root.join("yfr1_valid")).expect("yfr1 seed");
    let mut pcm = PcmFrameDecoder::new(cfg).expect("pcm decoder");
    let mut out = Vec::new();
    let info = pcm.decode_into(&yfr1, &mut out).expect("valid YFR1 seed");
    assert_eq!(info.payload_bytes, 16);
    assert_eq!(out.len(), 8);

    let yla1 = std::fs::read(root.join("yla1_valid")).expect("yla1 seed");
    let backend = ImaAdpcmBackend::new(cfg).expect("adpcm backend");
    let mut lossy = LossyDecoder::new(cfg, backend).expect("lossy decoder");
    let mut out = Vec::new();
    let info = lossy.decode_into(&yla1, &mut out).expect("valid YLA1 seed");
    assert_eq!(info.payload_bytes, 4);
    assert_eq!(out.len(), 8);
}
