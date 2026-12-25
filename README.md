# Ethereum Lean Consensus PoC — 3SF-mini Formal Verification in Lean 4

[![Lean 4.36.0 Build & Axiom Audit](https://github.com/abdulrahimiqbal/ef-lean-consensus-poc/actions/workflows/ci.yml/badge.svg)](https://github.com/abdulrahimiqbal/ef-lean-consensus-poc/actions/workflows/ci.yml)
[![Lean Toolchain](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: Apache-2.0 OR MIT](https://img.shields.io/badge/License-Apache--2.0%20OR%20MIT-green.svg)](#license)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verification--axiom-audit)

A self-contained, zero-`sorry`, zero-`native_decide` **Lean `v4.36.0`** formal verification proof-of-concept for Ethereum's **3SF-mini / Lean Consensus** specification — targeting the exact toolchain (`leanprover/lean4:v4.36.0`) pinned by [`ethereum/EthLib`](https://github.com/ethereum/EthLib) and [`leanEthereum/leanVM`](https://github.com/leanEthereum/leanVM), and formalizing core consensus invariants, live devnet issues (`#1206`, `#1207`, `#1211`), and a **constructive shifted-anchor accountable-safety counterexample** from [`leanEthereum/leanSpec`](https://github.com/leanEthereum/leanSpec).

> **Minimal Trusted Computing Base:** All five consensus modules (`EFConsensus/*.lean`) rely solely on Lean `v4.36.0` core (`Init`) — zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms — while pinning Mathlib `v4.36.0` in `lakefile.toml` / `lake-manifest.json` for Milestone 2–3 extensions (`EthLib`, `LeanDA`, and recursive `leanVM` aggregation).

---

## Headline Formal Discovery: Shifted-Anchor Counterexample & Strengthened Slashing

Under `leanSpec`'s dynamic-anchor relative-delta rule `IsJustifiableAfter(slot, finalized_slot)` (`slot.py`), **classical Casper FFG slashing (`DoubleVote ∨ StrictSurround`) does NOT imply Accountable Safety** when two forks finalize on shifted anchors:

- **Theorem `leanSpec_shifted_anchor_counterexample`** constructively proves, for *every* nonempty validator registry `N > 0`, that:
  - **Fork A** validly executes `0 → 5 → 9 → 12` (under frozen anchor `F = 0`) and finalizes **`B9_A`**,
  - **Fork B** validly executes `0 → 5 → 6` (finalizing `B5` and shifting anchor to `F = 5`), then `6 → 11 → 14` (where `11 - 5 = 6` and `14 - 5 = 9` are adjacent rungs after `5`) and finalizes conflicting **`B11_B`**,
  - Yet **zero validators commit a `DoubleVote`** and **zero validators commit a `StrictSurround`**.
- **Theorem `accountable_safety_dynamic_anchor_strengthened`** proves that strengthening surround slashing to non-strict interval containment (`SpanContainment`: `s₁ ≤ s₂ ∧ t₂ ≤ t₁ ∧ (s₁ < s₂ ∨ t₂ < t₁)`) **restores full `≥ N/3` Accountable Safety** across *all* chronological dynamic-anchor executions for *any* two-argument justifiability predicate.

---

## Module Architecture & Verified Theorem Table (25 Axiom-Audited Theorems)

| Module | Target Spec / Issue | Audited Theorems (`CheckAxioms.lean`) | Summary |
|---|---|---|---|
| [`EFConsensus/SlotLadder.lean`](EFConsensus/SlotLadder.lean) | `leanSpec/slot.py` (`is_justifiable_after`) | `sqrt_mul_self`, `sqrt_mul_self_eq_iff`, `pronic_discriminant_iff`, `isJustifiableAfterBool_eq_true_iff`, `ladderRung_gap_exact`, `no_justifiable_between_rungs`, `isJustifiableDelta_iff_exists_rung`, `ladderRung_sqrt_growth`, `finalization_gap_iff_adjacent_rungs` | Exact executable-to-spec soundness/completeness, closed-form rung bijection, $\Theta(\sqrt{\delta})$ rung-gap growth, and exact adjacent-rung characterization of finalization gaps. |
| [`EFConsensus/Quorum.lean`](EFConsensus/Quorum.lean) | `state_transition.py` (`3 * votes ≥ 2 * N`) | `countV_union_add_inter`, `quorum_intersection_third`, `quorum_intersection_nonempty`, `quorum_intersection_honest_witness`, `slashable_quorum_lower_bound` | Constructive finite inclusion-exclusion over `Fin N`, exact $N/3$ supermajority intersection, honest witness extraction under $< N/3$ Byzantine stake, and slashable lower bound. |
| [`EFConsensus/AccountableSafety.lean`](EFConsensus/AccountableSafety.lean) | Casper FFG / 3SF-mini Safety | `accountable_safety_fixed_ladder`, `accountable_safety_adjacent_unconditional`, `leanSpec_shifted_anchor_counterexample`, `accountable_safety_dynamic_anchor_strengthened` | Fixed-ladder accountable safety, unconditional adjacent-slot safety, constructive 7-node shifted-anchor counterexample (`B9_A` vs `B11_B`), and full dynamic-anchor safety restoration under `SpanContainment`. |
| [`EFConsensus/TargetWalk.lean`](EFConsensus/TargetWalk.lean) | `validator_duties.py`, Issues `#1206`, `#1207`, `#1211` | `issue_1206_assertion_violation`, `pr_1207_clamp_soundness`, `issue_1211_stall_trace_verified` | Mechanized reproduction of devnet crash `#1206` (`target = 45 < 49 = justified`), universal soundness of the PR `#1207` clamp, and full verification of the `#1211` 68-minute stall trace & `(961 → 992)` adjacent-rung escape. |
| [`EFConsensus/StateTransition.lean`](EFConsensus/StateTransition.lean) | `state_transition.py` & Casper Liveness | `process_attestations_monotonicity`, `finalized_le_justified_invariant`, `rebase_preserves_justification_semantics`, `plausible_liveness_casper_ffg` | Monotonicity of finalized/justified slots, `finalized ≤ justified` preservation, semantic soundness of `justified_slots.data[delta:]` bitfield rebasing, and constructive Plausible Liveness. |

---

## Verification & Axiom Audit

GitHub Actions CI (`.github/workflows/ci.yml`) automatically verifies on every push and pull request:

1. **Static hygiene audit:** zero `sorry`, zero `admit`, zero `native_decide`, and zero custom `axiom` declarations across all `.lean` files.
2. **Full Lean `v4.36.0` build:** `lake exe cache get && lake build`.
3. **Kernel axiom audit:** `lake env lean CheckAxioms.lean` verifies all 25 headline theorems depend solely on subsets of Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).

### Reproduce Locally

```bash
# Requires elan (https://github.com/leanprover/elan)
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

---

## Ethereum Foundation Lean Consensus Roadmap Alignment

This PoC serves as the verified foundation for a broader **Ethereum Foundation Ecosystem Support Program (ESP)** formal verification effort aligned with the Ethereum Lean Consensus roadmap:

- [`ethereum/EthLib`](https://github.com/ethereum/EthLib) — Canonical Lean `v4.36.0` Ethereum specification & proof library (Casper FFG, LMD-GHOST, Fast Confirmation Rule, SSZ Merkleization).
- [`leanEthereum/leanVM`](https://github.com/leanEthereum/leanVM) — Minimal post-quantum aggregation zkVM (`leanXMSS`, `leanSPHINCS`, `LeanDA`).
- [`leanEthereum/leanSpec`](https://github.com/leanEthereum/leanSpec) — Executable 3SF-mini consensus reference specification.
- [Ethereum Foundation Lean Consensus / Protocol Security Roadmap](https://ethereum.org/roadmap/) — 3-Slot Finality (3SF), dynamic-validator Fast Confirmation, independent multi-kernel replay (`Comparator` + `con-ron` + `nanoda`), and end-to-end recursive zkVM verification.

---

## License

Dual-licensed under either of:

- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE))
- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT))

at your option, matching `ethereum/EthLib` and `leanEthereum/leanVM`.
