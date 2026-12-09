//! 图一致性：随机 DAG 的拓扑序、到达时间与 PDC 对齐。

use yue_graph::{compile, Node};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

#[test]
fn random_dags_respect_latency_algebra() {
    let mut seed = 11u64;
    for case in 0..100 {
        let n = 3 + (lcg(&mut seed) % 8) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            let latency = lcg(&mut seed) % 64;
            nodes.push(Node::new(format!("n{i}"), latency, inputs));
        }
        let c = compile(&nodes).expect("DAG must compile");
        assert_eq!(c.order.len(), n, "case {case}");

        for i in 0..n {
            let max_in = nodes[i]
                .inputs
                .iter()
                .map(|&j| c.arrival[j])
                .max()
                .unwrap_or(0);
            assert_eq!(
                c.arrival[i],
                max_in + nodes[i].latency,
                "case {case} node {i}"
            );
            for (k, &j) in nodes[i].inputs.iter().enumerate() {
                assert_eq!(
                    c.arrival[j] + c.pad[i][k],
                    max_in,
                    "case {case} node {i} input {k}"
                );
            }
        }

        let referenced: Vec<bool> = {
            let mut r = vec![false; n];
            for node in &nodes {
                for &j in &node.inputs {
                    r[j] = true;
                }
            }
            r
        };
        let expected_total = (0..n)
            .filter(|&i| !referenced[i])
            .map(|i| c.arrival[i])
            .max()
            .unwrap_or(0);
        assert_eq!(c.total_latency, expected_total, "case {case}");
    }
}

#[test]
fn topological_order_puts_inputs_first() {
    let mut seed = 13u64;
    for _ in 0..50 {
        let n = 2 + (lcg(&mut seed) % 10) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 2 == 0 {
                    inputs.push(j);
                }
            }
            nodes.push(Node::new(format!("n{i}"), 1, inputs));
        }
        let c = compile(&nodes).unwrap();
        let mut pos = vec![0usize; n];
        for (p, &i) in c.order.iter().enumerate() {
            pos[i] = p;
        }
        for (i, node) in nodes.iter().enumerate() {
            for &j in &node.inputs {
                assert!(pos[j] < pos[i]);
            }
        }
    }
}
