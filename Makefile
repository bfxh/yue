.PHONY: check fmt clippy test doc policy proofs bench clean

check: fmt clippy test doc policy proofs

fmt:
	cargo fmt --all --check

clippy:
	cargo clippy --workspace --all-targets --all-features -- -D warnings

test:
	cargo test --workspace --all-features

doc:
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --all-features --no-deps

policy:
	python3 scripts/check_repo.py

proofs:
	cd proofs && lake build

bench:
	cargo run --release -p yue-cli --bin yue-bench > bench.json
	python3 scripts/check_bench.py bench.json

clean:
	cargo clean
	rm -rf proofs/.lake bench.json
