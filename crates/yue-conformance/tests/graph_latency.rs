//! 图一致性：随机 DAG 的拓扑序、到达时间与 PDC 对齐。

use yue_graph::{compile, GraphError, Node};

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

fn shuffled(n: usize, seed: &mut u64) -> Vec<usize> {
    let mut p: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = (lcg(seed) as usize) % (i + 1);
        p.swap(i, j);
    }
    p
}

fn oracle_has_cycle(nodes: &[Node]) -> bool {
    fn visit(i: usize, nodes: &[Node], color: &mut [u8]) -> bool {
        if color[i] == 1 {
            return true;
        }
        if color[i] == 2 {
            return false;
        }
        color[i] = 1;
        for &j in &nodes[i].inputs {
            if visit(j, nodes, color) {
                return true;
            }
        }
        color[i] = 2;
        false
    }
    let mut color = vec![0u8; nodes.len()];
    (0..nodes.len()).any(|i| visit(i, nodes, &mut color))
}

fn oracle_arrivals(nodes: &[Node]) -> Vec<u32> {
    fn calc(i: usize, nodes: &[Node], memo: &mut [Option<u32>]) -> u32 {
        if let Some(v) = memo[i] {
            return v;
        }
        let max_in = nodes[i]
            .inputs
            .iter()
            .map(|&j| calc(j, nodes, memo))
            .max()
            .unwrap_or(0);
        let v = nodes[i].latency + max_in;
        memo[i] = Some(v);
        v
    }
    let mut memo = vec![None; nodes.len()];
    (0..nodes.len())
        .map(|i| calc(i, nodes, &mut memo))
        .collect()
}

fn assert_matches_oracle(nodes: &[Node], context: &str) {
    let expected_arrival = oracle_arrivals(nodes);
    let c = compile(nodes).unwrap_or_else(|e| panic!("{context}: compile failed: {e:?}"));
    let n = nodes.len();
    assert_eq!(c.order.len(), n, "{context}: order length");
    let mut seen = vec![false; n];
    let mut pos = vec![usize::MAX; n];
    for (p, &i) in c.order.iter().enumerate() {
        assert!(!seen[i], "{context}: duplicate node {i} in order");
        seen[i] = true;
        pos[i] = p;
    }
    for (i, node) in nodes.iter().enumerate() {
        assert_eq!(
            c.arrival[i], expected_arrival[i],
            "{context}: arrival node {i}"
        );
        let max_in = node
            .inputs
            .iter()
            .map(|&j| expected_arrival[j])
            .max()
            .unwrap_or(0);
        assert_eq!(
            c.arrival[i],
            max_in + node.latency,
            "{context}: recurrence node {i}"
        );
        assert_eq!(
            c.pad[i].len(),
            node.inputs.len(),
            "{context}: pad len node {i}"
        );
        for (k, &j) in node.inputs.iter().enumerate() {
            assert!(pos[j] < pos[i], "{context}: input {j} after consumer {i}");
            assert_eq!(
                expected_arrival[j] + c.pad[i][k],
                max_in,
                "{context}: pad node {i} input {k}"
            );
        }
    }
    let mut referenced = vec![false; n];
    for node in nodes {
        for &j in &node.inputs {
            referenced[j] = true;
        }
    }
    let expected_total = (0..n)
        .filter(|&i| !referenced[i])
        .map(|i| c.arrival[i])
        .max()
        .unwrap_or(0);
    assert_eq!(c.total_latency, expected_total, "{context}: total latency");
}

#[test]
fn random_permuted_dags_match_independent_oracle() {
    let mut seed = 0x5eed_1234_u64;
    for case in 0..200 {
        let n = 1 + (lcg(&mut seed) % 12) as usize;
        let ranks = shuffled(n, &mut seed);
        let mut nodes = vec![Node::new("", 0, Vec::new()); n];
        for (consumer_pos, &consumer) in ranks.iter().enumerate() {
            let mut inputs = Vec::new();
            for &producer in &ranks[..consumer_pos] {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(producer);
                }
            }
            for i in (1..inputs.len()).rev() {
                let j = (lcg(&mut seed) as usize) % (i + 1);
                inputs.swap(i, j);
            }
            nodes[consumer] = Node::new(format!("n{consumer}"), lcg(&mut seed) % 1000, inputs);
        }
        assert!(
            !oracle_has_cycle(&nodes),
            "generated DAG has cycle case {case}"
        );
        assert_matches_oracle(&nodes, &format!("permuted dag case {case}"));
    }
}

#[test]
fn random_arbitrary_graphs_match_cycle_and_latency_oracle() {
    let mut seed = 0xabcd_9876_u64;
    let mut saw_cycle = false;
    let mut saw_acyclic = false;
    for case in 0..250 {
        let n = 1 + (lcg(&mut seed) % 10) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            let fan = (lcg(&mut seed) % 5) as usize;
            for _ in 0..fan {
                let j = (lcg(&mut seed) as usize) % n;
                if j != i {
                    inputs.push(j);
                }
            }
            nodes.push(Node::new(format!("n{i}"), lcg(&mut seed) % 500, inputs));
        }
        if oracle_has_cycle(&nodes) {
            saw_cycle = true;
            assert_eq!(
                compile(&nodes).unwrap_err(),
                GraphError::Cycle,
                "cyclic graph case {case}"
            );
        } else {
            saw_acyclic = true;
            assert_matches_oracle(&nodes, &format!("random graph case {case}"));
        }
    }
    assert!(saw_cycle, "oracle test should cover cyclic graphs");
    assert!(saw_acyclic, "oracle test should cover acyclic graphs");
}
