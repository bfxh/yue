#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_voice::{Pool, StartOutcome, VoiceState};

fuzz_target!(|data: &[u8]| {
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
            0 | 1 => {
                let outcome = pool.start(a, u64::from(a) * 17);
                match outcome {
                    StartOutcome::Started(id) | StartOutcome::Virtualized(id) => ids.push(id),
                    StartOutcome::Stolen { id, victim } => {
                        assert_eq!(pool.get(victim).map(|v| v.state), Some(VoiceState::Stopped));
                        ids.push(id);
                    }
                }
            }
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
});
