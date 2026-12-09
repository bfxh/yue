.PHONY: check fmt clippy test doc policy proofs clean

check: fmt clippy test doc policy proofs

fmt:
	cargo fmt --all --check

clippy:
	cargo clippy --workspace --all-targets -- -D warnings

test:
	cargo test --workspace

doc:
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

policy:
	python3 scripts/check_repo.py

proofs:
	cd proofs && lake build

clean:
	cargo clean
	rm -rf proofs/.lake
