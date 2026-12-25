import EFConsensus.SlotLadder

/-!
# `leanSpec` State Transition Invariants, Bitfield Rebasing & Plausible Liveness

Formalizes the justification/finalization state machine from `leanEthereum/leanSpec`
(`src/lean_spec/spec/forks/lstar/state_transition.py`), proving:

1. **Theorem 17 (`process_attestations_monotonicity`)**:
   Both `finalizedSlot` and `justifiedSlot` are monotonically non-decreasing across every
   supermajority attestation step and across arbitrary attestation batches.
2. **Theorem 18 (`finalized_le_justified_invariant`)**:
   The invariant `finalizedSlot ≤ justifiedSlot` holds at genesis (`0 ≤ 0`) and is preserved
   by every state transition.
3. **Theorem 19 (`rebase_preserves_justification_semantics`)**:
   Exact semantic soundness of `leanSpec`'s `justified_slots = justified_slots.data[delta:]`
   bitfield rebase: every slot strictly above the new finalized boundary retains its exact
   pre-rebase justification bit, while every slot at or below it becomes implicitly justified.
4. **Theorem 20 (`plausible_liveness_casper_ffg`)**:
   Constructive Plausible Liveness under classical Casper FFG slashing (`DoubleVote ∨
   StrictSurround`): from any finite non-conflicting vote history with highest justified
   checkpoint `j` (above all previously used sources), honest validators can always cast
   two slash-free supermajority links `(j, t₁)` and `(t₁, t₁ + 1)` that justify and
   immediately finalize a fresh checkpoint `t₁`.
-/

namespace EFConsensus

/-- Core consensus justification/finalization state matching `leanSpec/containers/state.py`. -/
structure ConsensusState where
  finalizedSlot : Nat
  justifiedSlot : Nat
  /-- Relative bitfield where index `i` represents slot `finalizedSlot + 1 + i`. -/
  justifiedBits : List Bool
  deriving Repr

/-- Genesis consensus state (`slot 0` justified and finalized, empty relative bitfield). -/
def genesisState : ConsensusState :=
  { finalizedSlot := 0, justifiedSlot := 0, justifiedBits := [] }

/-- Exact model of `JustifiedSlots.is_slot_justified(finalized_slot, slot)`:
slots at or below `finalizedSlot` are implicitly justified; slots above read bit
`slot - finalizedSlot - 1`. -/
def isSlotJustified (st : ConsensusState) (slot : Nat) : Bool :=
  if slot ≤ st.finalizedSlot then
    true
  else
    st.justifiedBits.getD (slot - st.finalizedSlot - 1) false

/-- Set index `idx` to `true`, extending with `false` if needed. -/
def setBitTrue : List Bool → Nat → List Bool
  | [], 0 => [true]
  | [], idx + 1 => false :: setBitTrue [] idx
  | _ :: xs, 0 => true :: xs
  | x :: xs, idx + 1 => x :: setBitTrue xs idx

/-- Rebase `justifiedBits` onto a new finalized boundary `newFin ≥ st.finalizedSlot`
by dropping `delta = newFin - st.finalizedSlot` leading bits (`justified_slots.data[delta:]`). -/
def rebaseState (st : ConsensusState) (newFin : Nat) : ConsensusState :=
  { st with
    finalizedSlot := newFin
    justifiedBits := st.justifiedBits.drop (newFin - st.finalizedSlot) }

/-- Executable no-justifiable-between check reused from `state_transition.py`. -/
def gapClearBool (fin s t : Nat) : Bool :=
  (List.range (t - (s + 1))).all (fun k => !isJustifiableAfterBool (s + 1 + k) fin)

/-- Single supermajority attestation update matching `process_attestations` in
`leanSpec/spec/forks/lstar/state_transition.py` lines 225–288. -/
def applySupermajorityAttestation (st : ConsensusState) (sourceSlot targetSlot : Nat) :
    ConsensusState :=
  if !isSlotJustified st sourceSlot then
    st
  else if isSlotJustified st targetSlot then
    st
  else if targetSlot ≤ sourceSlot then
    st
  else if !isJustifiableAfterBool targetSlot st.finalizedSlot then
    st
  else
    let newJustSlot := if targetSlot > st.justifiedSlot then targetSlot else st.justifiedSlot
    let idx := targetSlot - st.finalizedSlot - 1
    let st1 : ConsensusState :=
      { st with
        justifiedSlot := newJustSlot
        justifiedBits := setBitTrue st.justifiedBits idx }
    if decide (sourceSlot > st.finalizedSlot) && gapClearBool st.finalizedSlot sourceSlot targetSlot then
      rebaseState st1 sourceSlot
    else
      st1

/-- Process a batch of supermajority attestations sequentially. -/
def applyAttestationBatch (st : ConsensusState) (atts : List (Nat × Nat)) : ConsensusState :=
  atts.foldl (fun acc p => applySupermajorityAttestation acc p.1 p.2) st

/-! ### Bitfield & Rebase Soundness Lemmas -/

private theorem getD_drop_bool :
    ∀ (l : List Bool) (d i : Nat),
      (l.drop d).getD i false = l.getD (d + i) false
  | [], 0, _ => rfl
  | [], d + 1, _ => by simp [List.getD]
  | x :: xs, 0, i => by simp
  | x :: xs, d + 1, i => by
    simp only [List.drop_succ_cons]
    rw [getD_drop_bool xs d i]
    have hidx : d + 1 + i = (d + i) + 1 := by omega
    rw [hidx]
    simp [List.getD]

/-- **Theorem 19 (Exact Soundness of `leanSpec` `justified_slots.data[delta:]` Rebase)**:
Advancing the finalized boundary from `st.finalizedSlot` to `newFin ≥ st.finalizedSlot`
via `rebaseState` preserves the exact justification bit for every slot `slot > newFin`,
and marks every slot `slot ≤ newFin` as implicitly justified. -/
theorem rebase_preserves_justification_semantics (st : ConsensusState) (newFin : Nat)
    (hle : st.finalizedSlot ≤ newFin) :
    (∀ slot, slot ≤ newFin → isSlotJustified (rebaseState st newFin) slot = true) ∧
    (∀ slot, newFin < slot → isSlotJustified (rebaseState st newFin) slot = isSlotJustified st slot) := by
  constructor
  · intro slot hslot
    unfold isSlotJustified rebaseState
    simp [hslot]
  · intro slot hgt
    unfold isSlotJustified rebaseState
    have h1 : ¬ (slot ≤ newFin) := by omega
    have h2 : ¬ (slot ≤ st.finalizedSlot) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [getD_drop_bool]
    have hidx : (newFin - st.finalizedSlot) + (slot - newFin - 1) = slot - st.finalizedSlot - 1 := by
      omega
    rw [hidx]

/-! ### State Transition Monotonicity & Safety Invariants -/

/-- Single-step monotonicity of `finalizedSlot` and `justifiedSlot`. -/
theorem applySupermajorityAttestation_mono (st : ConsensusState) (s t : Nat) :
    st.finalizedSlot ≤ (applySupermajorityAttestation st s t).finalizedSlot ∧
    st.justifiedSlot ≤ (applySupermajorityAttestation st s t).justifiedSlot := by
  unfold applySupermajorityAttestation
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · split
        · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · dsimp only
          split
          · next hfin =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
            unfold rebaseState
            dsimp only
            split <;> omega
          · dsimp only
            split <;> omega

/-- **Theorem 17 (Batch Monotonicity of `finalizedSlot` and `justifiedSlot`)**:
Across any finite sequence of supermajority attestations, neither `latest_finalized.slot`
nor `latest_justified.slot` can ever regress. -/
theorem process_attestations_monotonicity (st : ConsensusState) (atts : List (Nat × Nat)) :
    st.finalizedSlot ≤ (applyAttestationBatch st atts).finalizedSlot ∧
    st.justifiedSlot ≤ (applyAttestationBatch st atts).justifiedSlot := by
  induction atts generalizing st with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons p ps ih =>
    simp only [applyAttestationBatch, List.foldl_cons]
    have h1 := applySupermajorityAttestation_mono st p.1 p.2
    have h2 := ih (applySupermajorityAttestation st p.1 p.2)
    exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

/-- Single-step preservation of `finalizedSlot ≤ justifiedSlot`. -/
theorem applySupermajorityAttestation_fin_le_just (st : ConsensusState) (s t : Nat)
    (hinv : st.finalizedSlot ≤ st.justifiedSlot) :
    (applySupermajorityAttestation st s t).finalizedSlot ≤
      (applySupermajorityAttestation st s t).justifiedSlot := by
  unfold applySupermajorityAttestation
  split
  · exact hinv
  · split
    · exact hinv
    · split
      · exact hinv
      · split
        · exact hinv
        · next _ _ hgt _ =>
          have hst : s < t := Nat.lt_of_not_le hgt
          dsimp only
          split
          · unfold rebaseState
            dsimp only
            split <;> omega
          · dsimp only
            split <;> omega

/-- **Theorem 18 (Finalized-Below-Justified Invariant)**:
`latest_finalized.slot ≤ latest_justified.slot` holds at genesis and is preserved by
every sequence of supermajority attestations. -/
theorem finalized_le_justified_invariant (st : ConsensusState) (atts : List (Nat × Nat))
    (hinv : st.finalizedSlot ≤ st.justifiedSlot) :
    (applyAttestationBatch st atts).finalizedSlot ≤
      (applyAttestationBatch st atts).justifiedSlot := by
  induction atts generalizing st with
  | nil => exact hinv
  | cons p ps ih =>
    simp only [applyAttestationBatch, List.foldl_cons]
    exact ih (applySupermajorityAttestation st p.1 p.2)
      (applySupermajorityAttestation_fin_le_just st p.1 p.2 hinv)

theorem genesis_fin_le_just (atts : List (Nat × Nat)) :
    (applyAttestationBatch genesisState atts).finalizedSlot ≤
      (applyAttestationBatch genesisState atts).justifiedSlot :=
  finalized_le_justified_invariant genesisState atts (Nat.le_refl 0)

/-! ### Part 4: Constructive Plausible Liveness under Classical Casper FFG Slashing -/

/-- Slot-level Casper FFG slashing compatibility between two vote spans `(s₁, t₁)` and `(s₂, t₂)`. -/
def SlashFreePair (p q : Nat × Nat) : Prop :=
  p.2 ≠ q.2 ∧
  ¬ (p.1 < q.1 ∧ q.2 < p.2) ∧
  ¬ (q.1 < p.1 ∧ p.2 < q.2)

/-- **Theorem 20 (Constructive Plausible Liveness under Classical Casper FFG Slashing)**:
Given ANY finite vote history `H : List (Nat × Nat)` bounded by target ceiling `maxT` and
any justified checkpoint slot `j` at or above every historical source (`∀ p ∈ H, p.1 ≤ j`),
honest validators can ALWAYS construct two new links `L₁ = (j, t₁)` and `L₂ = (t₁, t₁ + 1)`
with `t₁ = max (maxT + 1) (j + 1)` such that:
1. Both links strictly advance (`j < t₁` and `t₁ < t₁ + 1`),
2. `L₂` immediately finalizes `t₁` (zero intermediate slots between `t₁` and `t₁ + 1`),
3. `L₁` and `L₂` are mutually slash-free, and
4. Neither `L₁` nor `L₂` violates `DoubleVote` or `StrictSurround` with ANY historical vote in `H`. -/
theorem plausible_liveness_casper_ffg
    (H : List (Nat × Nat)) (j maxT : Nat)
    (hSrcBound : ∀ p ∈ H, p.1 ≤ j)
    (hTgtBound : ∀ p ∈ H, p.2 ≤ maxT) :
    ∃ t₁ t₂ : Nat,
      j < t₁ ∧
      t₁ < t₂ ∧
      (∀ x : Nat, t₁ < x → x < t₂ → False) ∧
      SlashFreePair (j, t₁) (t₁, t₂) ∧
      (∀ p ∈ H, SlashFreePair (j, t₁) p) ∧
      (∀ p ∈ H, SlashFreePair (t₁, t₂) p) := by
  let t₁ := max (maxT + 1) (j + 1)
  let t₂ := t₁ + 1
  refine ⟨t₁, t₂, by omega, by omega, fun x h1 h2 => by omega, ?_, ?_, ?_⟩
  · refine ⟨by omega, by omega, by omega⟩
  · intro p hp
    have hs := hSrcBound p hp
    have ht := hTgtBound p hp
    refine ⟨by omega, by omega, by omega⟩
  · intro p hp
    have hs := hSrcBound p hp
    have ht := hTgtBound p hp
    refine ⟨by omega, by omega, by omega⟩

end EFConsensus
