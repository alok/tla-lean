# `tla-lean`

**Fast, formally verified TLA+ interpreter, model checker, and proof checker in Lean 4.**

Zero external dependencies in the core package — pure Lean 4 (`v4.36.0`), designed for Reservoir distribution, native compiled speed, kernel-checked soundness properties, and differential parity with `tla-ts` and TLC.

---

## Quick Start

### Add from Reservoir (or Git)

In `lakefile.toml`:
```toml
[[require]]
name = "tla-lean"
scope = "alok"
```

Or directly via Git before Reservoir's daily crawl indexes the package:
```toml
[[require]]
name = "tla-lean"
git = "https://github.com/alok/tla-lean"
rev = "main"
```

### Build & Run Locally

```bash
lake build              # Build Tla library and tla-lean CLI
lake test               # Run the test suite (tla-test)
lake exe tla-lean --help
```

---

## Development & Reservoir Checks

```bash
lake reservoir-config 1.0.0   # Inspect Reservoir metadata JSON
lake check-build && lake build
lake check-test && lake test
```

See [CLAUDE.md](CLAUDE.md) for the Lean 4 Speed & Proof-First Engineering Checklist, Veil-inspired fingerprinting/trace-recovery design rules, and benchmarking standards.

---

## License

Apache-2.0 — see [LICENSE](LICENSE).
