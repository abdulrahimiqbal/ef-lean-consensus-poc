import EFConsensus

-- Module 1: SlotLadder (leanSpec/slot.py)
#print axioms EFConsensus.sqrt_mul_self
#print axioms EFConsensus.sqrt_mul_self_eq_iff
#print axioms EFConsensus.pronic_discriminant_iff
#print axioms EFConsensus.isJustifiableAfterBool_eq_true_iff
#print axioms EFConsensus.ladderRung_gap_exact
#print axioms EFConsensus.no_justifiable_between_rungs
#print axioms EFConsensus.isJustifiableDelta_iff_exists_rung
#print axioms EFConsensus.ladderRung_sqrt_growth
#print axioms EFConsensus.finalization_gap_iff_adjacent_rungs

-- Module 2: Quorum (3 * count >= 2 * N)
#print axioms EFConsensus.countV_union_add_inter
#print axioms EFConsensus.quorum_intersection_third
#print axioms EFConsensus.quorum_intersection_nonempty
#print axioms EFConsensus.quorum_intersection_honest_witness
#print axioms EFConsensus.slashable_quorum_lower_bound

-- Module 3: AccountableSafety & Shifted-Anchor Counterexample
#print axioms EFConsensus.accountable_safety_fixed_ladder
#print axioms EFConsensus.accountable_safety_adjacent_unconditional
#print axioms EFConsensus.leanSpec_shifted_anchor_counterexample
#print axioms EFConsensus.accountable_safety_dynamic_anchor_strengthened

-- Module 4: TargetWalk (Issues #1206/#1207 & #1211)
#print axioms EFConsensus.issue_1206_assertion_violation
#print axioms EFConsensus.pr_1207_clamp_soundness
#print axioms EFConsensus.issue_1211_stall_trace_verified

-- Module 5: StateTransition & Plausible Liveness
#print axioms EFConsensus.process_attestations_monotonicity
#print axioms EFConsensus.finalized_le_justified_invariant
#print axioms EFConsensus.rebase_preserves_justification_semantics
#print axioms EFConsensus.plausible_liveness_casper_ffg
