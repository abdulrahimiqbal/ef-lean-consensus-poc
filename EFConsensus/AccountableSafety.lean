import EFConsensus.SlotLadder
import EFConsensus.Quorum

/-!
# Accountable Safety & Shifted-Anchor Counterexample for 3SF-mini (`leanSpec`)

Formalizes the Casper FFG / 3SF-mini checkpoint tree, supermajority links, slashing
predicates, and both static-ladder and dynamic-anchor finalization semantics from
`leanEthereum/leanSpec` (`src/lean_spec/spec/forks/lstar/state_transition.py`).

## Headline Results

1. **Theorem 10 (`accountable_safety_fixed_ladder`)**:
   For *any* anchor-independent justifiability predicate `J : Nat → Prop`, classical
   Casper FFG slashing (`DoubleVote ∨ StrictSurround`) unconditionally guarantees
   Accountable Safety: any two conflicting finalized checkpoints expose two supermajority
   links whose `≥ N/3` validator intersection is provably slashable.
2. **Theorem 11 (`accountable_safety_adjacent_unconditional`)**:
   In the healthy `δ ≤ 5` immediate-finalization regime (`target.slot = source.slot + 1`),
   Accountable Safety holds unconditionally under classical Casper FFG slashing regardless
   of any dynamic anchor shifts.
3. **Theorem 12 (`leanSpec_shifted_anchor_counterexample` — Formal Discovery)**:
   Under `leanSpec`'s exact relative-delta `IsJustifiableAfter(slot, finalized_slot)`
   dynamic-anchor finalization rule, **classical Casper FFG slashing (`DoubleVote ∨
   StrictSurround`) DOES NOT imply Accountable Safety**. We constructively exhibit a
   valid two-fork 3SF-mini execution (`N > 0`, 100% honest single-vote-per-slot progression)
   where Fork A (`0→5, 5→9, 9→12`) finalizes `B9_A` and Fork B (`0→5, 5→6, 6→11, 11→14`)
   finalizes conflicting `B11_B` with **ZERO double votes and ZERO strict surround votes**.
4. **Theorem 13 (`accountable_safety_dynamic_anchor_strengthened`)**:
   Strengthening surround-vote slashing to non-strict interval containment
   (`SpanContainment`: `s₁ ≤ s₂ ∧ t₂ ≤ t₁ ∧ (s₁ < s₂ ∨ t₂ < t₁)`) restores full
   Accountable Safety across ALL chronological dynamic-anchor executions for *any*
   two-argument justifiability predicate `IsJust : Nat → Nat → Prop`.
-/

namespace EFConsensus

/-! ### Abstract Block Tree & Voting System -/

/-- Axiomatized block/checkpoint tree rooted at `genesis` (slot 0). -/
structure BlockTree where
  Checkpoint : Type
  slot : Checkpoint → Nat
  genesis : Checkpoint
  genesis_slot : slot genesis = 0
  Ancestor : Checkpoint → Checkpoint → Prop
  ancestor_refl : ∀ c, Ancestor c c
  ancestor_trans : ∀ {a b c}, Ancestor a b → Ancestor b c → Ancestor a c
  ancestor_slot_le : ∀ {a b}, Ancestor a b → slot a ≤ slot b
  ancestor_same_slot : ∀ {a b}, Ancestor a b → slot a = slot b → a = b
  ancestor_genesis : ∀ c, Ancestor genesis c

/-- Two checkpoints conflict if neither is an ancestor of the other. -/
def Conflicting (T : BlockTree) (a b : T.Checkpoint) : Prop :=
  ¬ T.Ancestor a b ∧ ¬ T.Ancestor b a

theorem conflicting_symm {T : BlockTree} {a b : T.Checkpoint}
    (h : Conflicting T a b) : Conflicting T b a :=
  ⟨h.2, h.1⟩

/-- A voting record over `N` validators (`Fin N`) casting `(source, target)` attestations. -/
structure VoteSystem (T : BlockTree) (N : Nat) where
  voted : Fin N → T.Checkpoint → T.Checkpoint → Bool

/-- Supermajority link `s → t` (`slot s < slot t`, `Ancestor s t`, `3 * votes ≥ 2 * N`). -/
def SMLink {T : BlockTree} {N : Nat} (V : VoteSystem T N) (s t : T.Checkpoint) : Prop :=
  T.slot s < T.slot t ∧ T.Ancestor s t ∧ HasSupermajority N (fun v => V.voted v s t)

/-! ### Slashing Predicates -/

/-- Casper FFG Condition 1 (Double Vote): two distinct target checkpoints at the same slot. -/
def DoubleVote {T : BlockTree} {N : Nat} (V : VoteSystem T N) (v : Fin N) : Prop :=
  ∃ s₁ t₁ s₂ t₂,
    V.voted v s₁ t₁ = true ∧ V.voted v s₂ t₂ = true ∧
    T.slot t₁ = T.slot t₂ ∧ t₁ ≠ t₂

/-- Casper FFG Condition 2 (Strict Surround Vote): `s₁ < s₂ < t₂ < t₁`. -/
def StrictSurround {T : BlockTree} {N : Nat} (V : VoteSystem T N) (v : Fin N) : Prop :=
  ∃ s₁ t₁ s₂ t₂,
    V.voted v s₁ t₁ = true ∧ V.voted v s₂ t₂ = true ∧
    T.slot s₁ < T.slot s₂ ∧ T.slot t₂ < T.slot t₁

/-- Strengthened 3SF-mini Condition (Non-Strict Span Containment): `[s₂, t₂] ⊊ [s₁, t₁]`. -/
def SpanContainment {T : BlockTree} {N : Nat} (V : VoteSystem T N) (v : Fin N) : Prop :=
  ∃ s₁ t₁ s₂ t₂,
    V.voted v s₁ t₁ = true ∧ V.voted v s₂ t₂ = true ∧
    T.slot s₁ ≤ T.slot s₂ ∧ T.slot t₂ ≤ T.slot t₁ ∧
    (T.slot s₁ < T.slot s₂ ∨ T.slot t₂ < T.slot t₁)

/-- Classical Casper FFG slashable offense. -/
def CasperSlashable {T : BlockTree} {N : Nat} (V : VoteSystem T N) (v : Fin N) : Prop :=
  DoubleVote V v ∨ StrictSurround V v

/-- Strengthened dynamic-anchor slashable offense. -/
def StrengthenedSlashable {T : BlockTree} {N : Nat} (V : VoteSystem T N) (v : Fin N) : Prop :=
  DoubleVote V v ∨ SpanContainment V v

/-- Accountable safety witness: an explicit pair of supermajority links whose entire
`≥ N/3` intersection satisfies slashing predicate `P`. -/
def HasAccountableSlash {T : BlockTree} {N : Nat} (V : VoteSystem T N)
    (P : Fin N → Prop) : Prop :=
  ∃ s₁ t₁ s₂ t₂,
    SMLink V s₁ t₁ ∧ SMLink V s₂ t₂ ∧
    ∀ v : Fin N, V.voted v s₁ t₁ = true → V.voted v s₂ t₂ = true → P v

/-- Any accountable slash witness immediately proves `≥ N/3` validators are slashable. -/
theorem hasAccountableSlash_one_third {T : BlockTree} {N : Nat} {V : VoteSystem T N}
    {P : Fin N → Prop} {Slashed : ValidatorSet N}
    (hw : HasAccountableSlash V P)
    (hcov : ∀ v : Fin N, P v → Slashed v = true) :
    HasOneThird N Slashed := by
  obtain ⟨s₁, t₁, s₂, t₂, h1, h2, hP⟩ := hw
  exact slashable_quorum_lower_bound h1.2.2 h2.2.2 (fun v hv1 hv2 => hcov v (hP v hv1 hv2))

private theorem doubleVote_slash {T : BlockTree} {N : Nat} {V : VoteSystem T N}
    {s₁ t₁ s₂ t₂ : T.Checkpoint}
    (h1 : SMLink V s₁ t₁) (h2 : SMLink V s₂ t₂)
    (hslot : T.slot t₁ = T.slot t₂) (hne : t₁ ≠ t₂) :
    HasAccountableSlash V (CasperSlashable V) :=
  ⟨s₁, t₁, s₂, t₂, h1, h2, fun _ hv1 hv2 =>
    Or.inl ⟨s₁, t₁, s₂, t₂, hv1, hv2, hslot, hne⟩⟩

private theorem strictSurround_slash {T : BlockTree} {N : Nat} {V : VoteSystem T N}
    {s₁ t₁ s₂ t₂ : T.Checkpoint}
    (h1 : SMLink V s₁ t₁) (h2 : SMLink V s₂ t₂)
    (hs : T.slot s₁ < T.slot s₂) (ht : T.slot t₂ < T.slot t₁) :
    HasAccountableSlash V (CasperSlashable V) :=
  ⟨s₁, t₁, s₂, t₂, h1, h2, fun _ hv1 hv2 =>
    Or.inr ⟨s₁, t₁, s₂, t₂, hv1, hv2, hs, ht⟩⟩

/-! ### Part 1: Fixed-Ladder & Adjacent-Slot Accountable Safety -/

/-- Justification chain whose every non-genesis checkpoint lies on fixed ladder `J`. -/
inductive JustChainOn {T : BlockTree} {N : Nat} (J : Nat → Prop) (V : VoteSystem T N) :
    T.Checkpoint → Prop where
  | base : JustChainOn J V T.genesis
  | step {s t : T.Checkpoint} :
      JustChainOn J V s → SMLink V s t → J (T.slot t) → JustChainOn J V t

/-- Every justified checkpoint at a positive slot was reached via a supermajority link. -/
theorem justChainOn_pos_link {T : BlockTree} {N : Nat} {J : Nat → Prop} {V : VoteSystem T N}
    {c : T.Checkpoint} (hc : JustChainOn J V c) (hpos : 0 < T.slot c) :
    ∃ s, SMLink V s c := by
  cases hc with
  | base =>
    rw [T.genesis_slot] at hpos
    omega
  | step _ hsm _ =>
    exact ⟨_, hsm⟩

/-- Every justification chain reaching above `k` contains a link crossing `k`. -/
theorem justChainOn_crossing {T : BlockTree} {N : Nat} {J : Nat → Prop} {V : VoteSystem T N}
    {c : T.Checkpoint} (hc : JustChainOn J V c) {k : Nat} (hk : k < T.slot c) :
    ∃ s t, JustChainOn J V s ∧ SMLink V s t ∧ J (T.slot t) ∧
      T.Ancestor t c ∧ T.slot s ≤ k ∧ k < T.slot t := by
  induction hc with
  | base =>
    rw [T.genesis_slot] at hk
    omega
  | @step s t hs hsm hJt ih =>
    by_cases hle : T.slot s ≤ k
    · exact ⟨s, t, hs, hsm, hJt, T.ancestor_refl t, hle, hk⟩
    · have hlt : k < T.slot s := Nat.lt_of_not_le hle
      obtain ⟨u, v, hu, hsm', hJv, hanc, h1, h2⟩ := ih hlt
      exact ⟨u, v, hu, hsm', hJv, T.ancestor_trans hanc hsm.2.1, h1, h2⟩

/-- Core ordered case (`T.slot a ≤ T.slot b`) of generalized fixed-ladder Accountable Safety. -/
private theorem accountable_safety_fixed_ladder_le {T : BlockTree} {N : Nat}
    {J : Nat → Prop} {V : VoteSystem T N}
    {a a' b : T.Checkpoint}
    (hJa : JustChainOn J V a)
    (hFina : SMLink V a a')
    (hGapa : ∀ x, T.slot a < x → x < T.slot a' → ¬ J x)
    (hJb : JustChainOn J V b)
    (hconf : Conflicting T a b)
    (hle : T.slot a ≤ T.slot b) :
    HasAccountableSlash V (CasperSlashable V) := by
  have ha_pos : 0 < T.slot a := by
    by_cases h0 : T.slot a = 0
    · exfalso
      have hga : T.Ancestor T.genesis a := T.ancestor_genesis a
      have hge : T.genesis = a := T.ancestor_same_slot hga (by rw [T.genesis_slot, h0])
      rw [← hge] at hconf
      exact hconf.1 (T.ancestor_genesis b)
    · omega
  by_cases heq : T.slot a = T.slot b
  · have hb_pos : 0 < T.slot b := by omega
    obtain ⟨sa, hsma⟩ := justChainOn_pos_link hJa ha_pos
    obtain ⟨sb, hsmb⟩ := justChainOn_pos_link hJb hb_pos
    have hne : a ≠ b := fun h => hconf.1 (h ▸ T.ancestor_refl a)
    exact doubleVote_slash hsma hsmb heq hne
  · have hlt : T.slot a < T.slot b := by omega
    obtain ⟨s, t, hJs, hsmt, hJt, hanc_tb, hs_le, ht_gt⟩ := justChainOn_crossing hJb hlt
    by_cases hs_eq : T.slot s = T.slot a
    · have hs_pos : 0 < T.slot s := by omega
      obtain ⟨sa, hsma⟩ := justChainOn_pos_link hJa ha_pos
      obtain ⟨ss, hsmss⟩ := justChainOn_pos_link hJs hs_pos
      have hne : s ≠ a := by
        intro h
        subst h
        exact hconf.1 (T.ancestor_trans hsmt.2.1 hanc_tb)
      exact doubleVote_slash hsmss hsma hs_eq hne
    · have hs_lt : T.slot s < T.slot a := by omega
      have ht_ge : T.slot a' ≤ T.slot t :=
        Nat.le_of_not_lt fun hlt' => hGapa (T.slot t) ht_gt hlt' hJt
      by_cases ht_eq : T.slot t = T.slot a'
      · have hne : t ≠ a' := by
          intro h
          subst h
          exact hconf.1 (T.ancestor_trans hFina.2.1 hanc_tb)
        exact doubleVote_slash hsmt hFina ht_eq hne
      · have ht_gt' : T.slot a' < T.slot t := by omega
        exact strictSurround_slash hsmt hFina hs_lt ht_gt'

/-- **Theorem 10 (Accountable Safety for Any Anchor-Independent Justifiability Ladder)**:
For *any* fixed ladder `J : Nat → Prop`, if two conflicting checkpoints `a` and `b` are
finalized (via `a → a'` and `b → b'` with no `J`-slot strictly inside either gap), then
there is an explicit pair of supermajority links exposing `≥ N/3` classical Casper FFG
slashable validators (`DoubleVote ∨ StrictSurround`). -/
theorem accountable_safety_fixed_ladder {T : BlockTree} {N : Nat}
    {J : Nat → Prop} {V : VoteSystem T N}
    {a a' b b' : T.Checkpoint}
    (hJa : JustChainOn J V a)
    (hFina : SMLink V a a')
    (hGapa : ∀ x, T.slot a < x → x < T.slot a' → ¬ J x)
    (hJb : JustChainOn J V b)
    (hFinb : SMLink V b b')
    (hGapb : ∀ x, T.slot b < x → x < T.slot b' → ¬ J x)
    (hconf : Conflicting T a b) :
    HasAccountableSlash V (CasperSlashable V) := by
  by_cases hle : T.slot a ≤ T.slot b
  · exact accountable_safety_fixed_ladder_le hJa hFina hGapa hJb hconf hle
  · have hle' : T.slot b ≤ T.slot a := Nat.le_of_not_le hle
    exact accountable_safety_fixed_ladder_le hJb hFinb hGapb hJa (conflicting_symm hconf) hle'

/-- **Theorem 11 (Unconditional Accountable Safety of Adjacent-Slot Finalization)**:
In the healthy `δ ≤ 5` immediate-finalization regime (`target.slot = source.slot + 1`),
classical Casper FFG Accountable Safety holds *unconditionally*, independent of any
dynamic anchor shifts, because `(s, s + 1)` contains no integers at all. -/
theorem accountable_safety_adjacent_unconditional {T : BlockTree} {N : Nat}
    {V : VoteSystem T N}
    {a a' b b' : T.Checkpoint}
    (hJa : JustChainOn (fun _ => True) V a)
    (hFina : SMLink V a a')
    (hAdja : T.slot a' = T.slot a + 1)
    (hJb : JustChainOn (fun _ => True) V b)
    (hFinb : SMLink V b b')
    (hAdjb : T.slot b' = T.slot b + 1)
    (hconf : Conflicting T a b) :
    HasAccountableSlash V (CasperSlashable V) :=
  accountable_safety_fixed_ladder
    hJa hFina (fun x h1 h2 _ => by omega)
    hJb hFinb (fun x h1 h2 _ => by omega)
    hconf

/-! ### Part 2: Dynamic-Anchor 3SF-mini Semantics & Shifted-Anchor Counterexample -/

/-- Exact chronological dynamic-anchor 3SF-mini execution semantics (`leanSpec/state_transition.py`),
parameterized by an arbitrary two-argument justifiability predicate `IsJust target finalized`. -/
inductive DynamicExec {T : BlockTree} {N : Nat}
    (IsJust : Nat → Nat → Prop) (V : VoteSystem T N) :
    List T.Checkpoint → T.Checkpoint → Prop where
  | init : DynamicExec IsJust V [T.genesis] T.genesis
  | stepNoFin {just : List T.Checkpoint} {fin s t : T.Checkpoint} :
      DynamicExec IsJust V just fin →
      s ∈ just →
      SMLink V s t →
      (∀ c ∈ just, T.slot c < T.slot t) →
      IsJust (T.slot t) (T.slot fin) →
      DynamicExec IsJust V (t :: just) fin
  | stepFin {just : List T.Checkpoint} {fin s t : T.Checkpoint} :
      DynamicExec IsJust V just fin →
      s ∈ just →
      SMLink V s t →
      (∀ c ∈ just, T.slot c < T.slot t) →
      IsJust (T.slot t) (T.slot fin) →
      T.slot fin < T.slot s →
      (∀ x, T.slot s < x → x < T.slot t → ¬ IsJust x (T.slot fin)) →
      DynamicExec IsJust V (t :: just) s

/-! #### Explicit 7-Checkpoint Fork Tree Counterexample (`B9_A` vs `B11_B`) -/

/-- Concrete 7-block fork tree witnessing shifted-anchor desynchronization:
common prefix `G(0) ← B5(5)`, Fork A `B5 ← B9_A(9) ← B12_A(12)`,
Fork B `B5 ← B6_B(6) ← B11_B(11) ← B14_B(14)`. -/
inductive CexNode where
  | G | B5 | B6_B | B9_A | B11_B | B12_A | B14_B
  deriving DecidableEq, Repr

def cexSlot : CexNode → Nat
  | .G => 0
  | .B5 => 5
  | .B6_B => 6
  | .B9_A => 9
  | .B11_B => 11
  | .B12_A => 12
  | .B14_B => 14

def cexAncBool : CexNode → CexNode → Bool
  | .G, _ => true
  | .B5, .G => false
  | .B5, _ => true
  | .B6_B, .B6_B => true
  | .B6_B, .B11_B => true
  | .B6_B, .B14_B => true
  | .B6_B, _ => false
  | .B9_A, .B9_A => true
  | .B9_A, .B12_A => true
  | .B9_A, _ => false
  | .B11_B, .B11_B => true
  | .B11_B, .B14_B => true
  | .B11_B, _ => false
  | .B12_A, .B12_A => true
  | .B12_A, _ => false
  | .B14_B, .B14_B => true
  | .B14_B, _ => false

def cexTree : BlockTree where
  Checkpoint := CexNode
  slot := cexSlot
  genesis := .G
  genesis_slot := rfl
  Ancestor := fun a b => cexAncBool a b = true
  ancestor_refl := by intro c; cases c <;> rfl
  ancestor_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  ancestor_slot_le := by intro a b; cases a <;> cases b <;> decide
  ancestor_same_slot := by intro a b; cases a <;> cases b <;> decide
  ancestor_genesis := by intro c; cases c <;> rfl

/-- The 6 supermajority links cast by all `N` validators in the shifted-anchor witness. -/
def cexLinkBool : CexNode → CexNode → Bool
  | .G, .B5 => true
  | .B5, .B9_A => true
  | .B9_A, .B12_A => true
  | .B5, .B6_B => true
  | .B6_B, .B11_B => true
  | .B11_B, .B14_B => true
  | _, _ => false

def cexVotes (N : Nat) : VoteSystem cexTree N where
  voted := fun _ s t => cexLinkBool s t

private theorem cex_smlink {N : Nat} (hN : 0 < N) {s t : CexNode}
    (hlt : cexSlot s < cexSlot t)
    (hanc : cexAncBool s t = true)
    (hlink : cexLinkBool s t = true) :
    SMLink (cexVotes N) s t := by
  refine ⟨hlt, hanc, ?_⟩
  change HasSupermajority N (fun _ => cexLinkBool s t)
  rw [hlink]
  exact hasSupermajority_all hN

private theorem cex_link_no_double (s₁ t₁ s₂ t₂ : CexNode)
    (h1 : cexLinkBool s₁ t₁ = true) (h2 : cexLinkBool s₂ t₂ = true)
    (hslot : cexSlot t₁ = cexSlot t₂) : t₁ = t₂ := by
  cases s₁ <;> cases t₁ <;> try (cases h1)
  all_goals (cases s₂ <;> cases t₂ <;> try (cases h2))
  all_goals first | rfl | (simp [cexSlot] at hslot)

private theorem cex_link_no_surround (s₁ t₁ s₂ t₂ : CexNode)
    (h1 : cexLinkBool s₁ t₁ = true) (h2 : cexLinkBool s₂ t₂ = true)
    (hs : cexSlot s₁ < cexSlot s₂) (ht : cexSlot t₂ < cexSlot t₁) : False := by
  cases s₁ <;> cases t₁ <;> try (cases h1)
  all_goals (cases s₂ <;> cases t₂ <;> try (cases h2))
  all_goals (simp [cexSlot] at hs ht; omega)

/-- **Theorem 12 (Insufficiency of Classical Casper FFG Slashing under `leanSpec` Dynamic Anchor)**:
For EVERY nonempty validator registry `N > 0`, under `leanSpec`'s exact relative-delta
`IsJustifiableAfter(slot, finalized_slot)` rule:
- Fork A validly executes `(0→5, 5→9, 9→12)` and **finalizes `B9_A`**,
- Fork B validly executes `(0→5, 5→6, 6→11, 11→14)` and **finalizes `B11_B`**,
- `B9_A` and `B11_B` are **conflicting checkpoints**,
- Yet **ZERO validators commit a `DoubleVote`** and **ZERO validators commit a `StrictSurround`**. -/
theorem leanSpec_shifted_anchor_counterexample {N : Nat} (hN : 0 < N) :
    DynamicExec IsJustifiableAfter (cexVotes N)
      ([CexNode.B12_A, CexNode.B9_A, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.B9_A ∧
    DynamicExec IsJustifiableAfter (cexVotes N)
      ([CexNode.B14_B, CexNode.B11_B, CexNode.B6_B, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.B11_B ∧
    Conflicting cexTree CexNode.B9_A CexNode.B11_B ∧
    (∀ v : Fin N, ¬ DoubleVote (cexVotes N) v) ∧
    (∀ v : Fin N, ¬ StrictSurround (cexVotes N) v) := by
  have hSM_0_5 : SMLink (cexVotes N) CexNode.G CexNode.B5 := cex_smlink hN (by decide) rfl rfl
  have hSM_5_9 : SMLink (cexVotes N) CexNode.B5 CexNode.B9_A := cex_smlink hN (by decide) rfl rfl
  have hSM_9_12 : SMLink (cexVotes N) CexNode.B9_A CexNode.B12_A := cex_smlink hN (by decide) rfl rfl
  have hSM_5_6 : SMLink (cexVotes N) CexNode.B5 CexNode.B6_B := cex_smlink hN (by decide) rfl rfl
  have hSM_6_11 : SMLink (cexVotes N) CexNode.B6_B CexNode.B11_B := cex_smlink hN (by decide) rfl rfl
  have hSM_11_14 : SMLink (cexVotes N) CexNode.B11_B CexNode.B14_B := cex_smlink hN (by decide) rfl rfl
  have hstep5 : DynamicExec IsJustifiableAfter (cexVotes N)
      ([CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.G := by
    apply DynamicExec.stepNoFin (T := cexTree) DynamicExec.init
      List.mem_cons_self hSM_0_5
    · intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hnil
      · decide
      · cases hnil
    · exact ⟨by omega, Or.inl (by decide)⟩
  -- Fork A: 0->5, 5->9, 9->12 (finalizes B9_A under F=0)
  have hForkA : DynamicExec IsJustifiableAfter (cexVotes N)
      ([CexNode.B12_A, CexNode.B9_A, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.B9_A := by
    have hstep9 : DynamicExec IsJustifiableAfter (cexVotes N)
        ([CexNode.B9_A, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.G := by
      apply DynamicExec.stepNoFin (T := cexTree) hstep5 List.mem_cons_self hSM_5_9
      · intro c hc
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        cases hc
      · exact ⟨by omega, Or.inr (Or.inl ⟨3, rfl⟩)⟩
    apply DynamicExec.stepFin (T := cexTree) hstep9 List.mem_cons_self hSM_9_12
    · intro c hc
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      cases hc
    · exact ⟨by omega, Or.inr (Or.inr ⟨3, rfl⟩)⟩
    · decide
    · intro x h1 h2 ⟨_, hjd⟩
      change 9 < x at h1
      change x < 12 at h2
      have hsub : x - 0 = x := by omega
      rw [hsub] at hjd
      exact no_justifiable_between_rungs 7 x (by change 9 < x; omega) (by change x < 12; omega) hjd
  -- Fork B: 0->5, 5->6 (finalizes B5!), 6->11 (11-5=6 justifiable!), 11->14 (finalizes B11_B!)
  have hForkB : DynamicExec IsJustifiableAfter (cexVotes N)
      ([CexNode.B14_B, CexNode.B11_B, CexNode.B6_B, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.B11_B := by
    have hstep6 : DynamicExec IsJustifiableAfter (cexVotes N)
        ([CexNode.B6_B, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.B5 := by
      apply DynamicExec.stepFin (T := cexTree) hstep5 List.mem_cons_self hSM_5_6
      · intro c hc
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        cases hc
      · exact ⟨by omega, Or.inr (Or.inr ⟨2, rfl⟩)⟩
      · decide
      · intro x h1 h2; change 5 < x at h1; change x < 6 at h2; omega
    have hstep11 : DynamicExec IsJustifiableAfter (cexVotes N)
        ([CexNode.B11_B, CexNode.B6_B, CexNode.B5, CexNode.G] : List cexTree.Checkpoint) CexNode.B5 := by
      apply DynamicExec.stepNoFin (T := cexTree) hstep6 List.mem_cons_self hSM_6_11
      · intro c hc
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
        cases hc
      · exact ⟨by omega, Or.inr (Or.inr ⟨2, rfl⟩)⟩
    apply DynamicExec.stepFin (T := cexTree) hstep11 List.mem_cons_self hSM_11_14
    · intro c hc
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      rw [List.mem_cons] at hc; rcases hc with rfl | hc; · decide
      cases hc
    · exact ⟨by omega, Or.inr (Or.inl ⟨3, rfl⟩)⟩
    · decide
    · intro x h1 h2 ⟨_, hjd⟩
      change 11 < x at h1
      change x < 14 at h2
      have hd1 : ladderRung 6 < x - 5 := by change 6 < x - 5; omega
      have hd2 : x - 5 < ladderRung 7 := by change x - 5 < 9; omega
      exact no_justifiable_between_rungs 6 (x - 5) hd1 hd2 hjd
  refine ⟨hForkA, hForkB, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro _ ⟨s₁, t₁, s₂, t₂, hv1, hv2, hslot, hne⟩
    exact hne (cex_link_no_double s₁ t₁ s₂ t₂ hv1 hv2 hslot)
  · intro _ ⟨s₁, t₁, s₂, t₂, hv1, hv2, hs, ht⟩
    exact cex_link_no_surround s₁ t₁ s₂ t₂ hv1 hv2 hs ht

/-! ### Part 3: Restored Full Dynamic-Anchor Accountable Safety under `SpanContainment` -/

/-- A reversed chronological list `[c_k, ..., c_0]` is a tight supermajority chain rooted at
`genesis` if every adjacent pair is an `SMLink`. -/
inductive TightChain {T : BlockTree} {N : Nat} (V : VoteSystem T N) :
    List T.Checkpoint → Prop where
  | base : TightChain V [T.genesis]
  | cons {s t : T.Checkpoint} {rest : List T.Checkpoint} :
      SMLink V s t → TightChain V (s :: rest) → TightChain V (t :: s :: rest)

private theorem tightChain_head_max {T : BlockTree} {N : Nat} {V : VoteSystem T N} :
    ∀ {l : List T.Checkpoint} {h : T.Checkpoint},
      TightChain V (h :: l) → ∀ c ∈ h :: l, T.slot c ≤ T.slot h
  | [], _, _, c, hc => by
    rw [List.mem_cons] at hc
    rcases hc with rfl | hnil
    · exact Nat.le_refl _
    · cases hnil
  | s :: rest, h, TightChain.cons hsm hrest, c, hc => by
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact Nat.le_refl _
    · have := tightChain_head_max hrest c hc'
      have := hsm.1
      omega

private theorem tightChain_anc_head {T : BlockTree} {N : Nat} {V : VoteSystem T N} :
    ∀ {h : T.Checkpoint} {l : List T.Checkpoint},
      TightChain V (h :: l) → ∀ c ∈ h :: l, T.Ancestor c h
  | _, [], TightChain.base, c, hc => by
    rw [List.mem_cons] at hc
    rcases hc with rfl | hnil
    · exact T.ancestor_refl _
    · cases hnil
  | t, s :: rest, TightChain.cons hsm hrest, c, hc => by
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact T.ancestor_refl t
    · exact T.ancestor_trans (tightChain_anc_head hrest c hc') hsm.2.1

private theorem tightChain_comparable {T : BlockTree} {N : Nat} {V : VoteSystem T N} :
    ∀ {l : List T.Checkpoint}, TightChain V l →
      ∀ a ∈ l, ∀ b ∈ l, T.Ancestor a b ∨ T.Ancestor b a
  | _, TightChain.base, a, ha, b, hb => by
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact Or.inl (T.ancestor_refl _)
      · cases hb'
    · cases ha'
  | _, @TightChain.cons _ _ _ s t rest hsm hrest, a, ha, b, hb => by
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact Or.inl (T.ancestor_refl t)
    · exact Or.inr (T.ancestor_trans (tightChain_anc_head hrest b hb') hsm.2.1)
    · exact Or.inl (T.ancestor_trans (tightChain_anc_head hrest a ha') hsm.2.1)
    · exact tightChain_comparable hrest a ha' b hb'

private theorem dynamicExec_fin_mem {T : BlockTree} {N : Nat}
    {IsJust : Nat → Nat → Prop} {V : VoteSystem T N}
    {just : List T.Checkpoint} {fin : T.Checkpoint}
    (h : DynamicExec IsJust V just fin) : fin ∈ just := by
  induction h with
  | init => exact List.mem_cons_self
  | stepNoFin _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
  | stepFin _ hs _ _ _ _ _ _ => exact List.mem_cons_of_mem _ hs

/-- Absence of `SpanContainment` across all supermajority links forces every chronological
`DynamicExec` to be a `TightChain` (each new link anchors strictly on the latest head). -/
private theorem dynamicExec_tightChain {T : BlockTree} {N : Nat}
    {IsJust : Nat → Nat → Prop} {V : VoteSystem T N}
    (hNoCont : ∀ s₁ t₁ s₂ t₂, SMLink V s₁ t₁ → SMLink V s₂ t₂ →
      ¬ (T.slot s₁ ≤ T.slot s₂ ∧ T.slot t₂ ≤ T.slot t₁ ∧
        (T.slot s₁ < T.slot s₂ ∨ T.slot t₂ < T.slot t₁)))
    {just : List T.Checkpoint} {fin : T.Checkpoint}
    (h : DynamicExec IsJust V just fin) : TightChain V just := by
  induction h with
  | init => exact TightChain.base
  | @stepNoFin just fin s t _ hs hsm hmax _ ih =>
    cases ih with
    | base =>
      rw [List.mem_cons] at hs
      rcases hs with rfl | hnil
      · exact TightChain.cons hsm TightChain.base
      · cases hnil
    | @cons prev head rest hsm_prev hrest =>
      rw [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact TightChain.cons hsm (TightChain.cons hsm_prev hrest)
      · exfalso
        have hs_le : T.slot s ≤ T.slot prev := tightChain_head_max hrest s hs'
        have ht_gt : T.slot head < T.slot t := hmax head List.mem_cons_self
        exact hNoCont s t prev head hsm hsm_prev
          ⟨hs_le, Nat.le_of_lt ht_gt, Or.inr ht_gt⟩
  | @stepFin just fin s t _ hs hsm hmax _ _ _ ih =>
    cases ih with
    | base =>
      rw [List.mem_cons] at hs
      rcases hs with rfl | hnil
      · exact TightChain.cons hsm TightChain.base
      · cases hnil
    | @cons prev head rest hsm_prev hrest =>
      rw [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact TightChain.cons hsm (TightChain.cons hsm_prev hrest)
      · exfalso
        have hs_le : T.slot s ≤ T.slot prev := tightChain_head_max hrest s hs'
        have ht_gt : T.slot head < T.slot t := hmax head List.mem_cons_self
        exact hNoCont s t prev head hsm hsm_prev
          ⟨hs_le, Nat.le_of_lt ht_gt, Or.inr ht_gt⟩

/-- Forward chain representation (from genesis upward) for prefix comparison. -/
private inductive ForwardChain {T : BlockTree} {N : Nat} (V : VoteSystem T N) :
    List T.Checkpoint → Prop where
  | single (c : T.Checkpoint) : ForwardChain V [c]
  | step {s t : T.Checkpoint} {rest : List T.Checkpoint} :
      SMLink V s t → ForwardChain V (t :: rest) → ForwardChain V (s :: t :: rest)

private theorem forwardChain_append {T : BlockTree} {N : Nat} {V : VoteSystem T N} :
    ∀ (l : List T.Checkpoint) {s t : T.Checkpoint},
      ForwardChain V (l ++ [s]) → SMLink V s t → ForwardChain V (l ++ [s, t])
  | [], s, t, _, hsm => ForwardChain.step hsm (ForwardChain.single t)
  | x :: xs, s, t, hfc, hsm => by
    cases xs with
    | nil =>
      cases hfc with
      | step hsm0 _ =>
        exact ForwardChain.step hsm0 (ForwardChain.step hsm (ForwardChain.single t))
    | cons y ys =>
      change ForwardChain V (x :: y :: (ys ++ [s])) at hfc
      cases hfc with
      | step hsm0 hrest =>
        have hrest' : ForwardChain V ((y :: ys) ++ [s]) := hrest
        exact ForwardChain.step hsm0 (forwardChain_append (y :: ys) hrest' hsm)

private theorem tightChain_to_forwardChain {T : BlockTree} {N : Nat} {V : VoteSystem T N} :
    ∀ {l : List T.Checkpoint}, TightChain V l →
      ∃ pre, l.reverse = T.genesis :: pre ∧ ForwardChain V l.reverse
  | _, TightChain.base => ⟨[], rfl, ForwardChain.single T.genesis⟩
  | _, @TightChain.cons _ _ _ s t rest hsm hrest => by
    obtain ⟨pre, hrev, hfc⟩ := tightChain_to_forwardChain hrest
    have hsplit : (s :: rest).reverse = rest.reverse ++ [s] := by simp
    have hfc' : ForwardChain V (rest.reverse ++ [s]) := hsplit ▸ hfc
    have hfc2 : ForwardChain V (rest.reverse ++ [s, t]) := forwardChain_append rest.reverse hfc' hsm
    have hrev2 : (t :: s :: rest).reverse = rest.reverse ++ [s, t] := by simp
    refine ⟨pre ++ [t], ?_, hrev2 ▸ hfc2⟩
    have : (t :: s :: rest).reverse = (s :: rest).reverse ++ [t] := by simp
    rw [this, hrev]
    rfl

/-- Two `ForwardChain`s starting from the same checkpoint satisfy subset inclusion under
no-double-vote (`hNoDbl`) and no-containment (`hNoCont`). -/
private theorem forwardChain_subset {T : BlockTree} {N : Nat} {V : VoteSystem T N}
    (hNoDbl : ∀ s₁ t₁ s₂ t₂, SMLink V s₁ t₁ → SMLink V s₂ t₂ → T.slot t₁ = T.slot t₂ → t₁ = t₂)
    (hNoCont : ∀ s₁ t₁ s₂ t₂, SMLink V s₁ t₁ → SMLink V s₂ t₂ →
      ¬ (T.slot s₁ ≤ T.slot s₂ ∧ T.slot t₂ ≤ T.slot t₁ ∧
        (T.slot s₁ < T.slot s₂ ∨ T.slot t₂ < T.slot t₁))) :
    ∀ {x : T.Checkpoint} {l₁ l₂ : List T.Checkpoint},
      ForwardChain V (x :: l₁) → ForwardChain V (x :: l₂) →
      (∀ c ∈ x :: l₁, c ∈ x :: l₂) ∨ (∀ c ∈ x :: l₂, c ∈ x :: l₁)
  | x, [], _, _, _ => Or.inl (fun c hc => by
      rw [List.mem_cons] at hc; rcases hc with rfl | hnil; · exact List.mem_cons_self; · cases hnil)
  | x, _, [], _, _ => Or.inr (fun c hc => by
      rw [List.mem_cons] at hc; rcases hc with rfl | hnil; · exact List.mem_cons_self; · cases hnil)
  | x, y₁ :: r₁, y₂ :: r₂, ForwardChain.step h1 hr1, ForwardChain.step h2 hr2 => by
    have hy : y₁ = y₂ := by
      by_cases hlt1 : T.slot y₁ < T.slot y₂
      · exfalso
        exact hNoCont x y₂ x y₁ h2 h1 ⟨Nat.le_refl _, Nat.le_of_lt hlt1, Or.inr hlt1⟩
      · by_cases hlt2 : T.slot y₂ < T.slot y₁
        · exfalso
          exact hNoCont x y₁ x y₂ h1 h2 ⟨Nat.le_refl _, Nat.le_of_lt hlt2, Or.inr hlt2⟩
        · have heq : T.slot y₁ = T.slot y₂ := by omega
          exact hNoDbl x y₁ x y₂ h1 h2 heq
    subst hy
    rcases forwardChain_subset hNoDbl hNoCont hr1 hr2 with hsub | hsub
    · exact Or.inl fun c hc => by
        rw [List.mem_cons] at hc ⊢
        rcases hc with rfl | hc'
        · exact Or.inl rfl
        · exact Or.inr (hsub c hc')
    · exact Or.inr fun c hc => by
        rw [List.mem_cons] at hc ⊢
        rcases hc with rfl | hc'
        · exact Or.inl rfl
        · exact Or.inr (hsub c hc')

/-- **Theorem 13 (Restored Accountable Safety for Full Dynamic-Anchor 3SF-mini)**:
For *any* block tree `T`, *any* validator registry `N`, and *any* two-argument
justifiability predicate `IsJust : Nat → Nat → Prop` (including `leanSpec`'s exact
`IsJustifiableAfter`), if two chronological dynamic-anchor executions finalize conflicting
checkpoints `finA` and `finB`, then for any validator subset `Slashed` covering
`DoubleVote ∨ SpanContainment`, at least `N / 3` validators are slashable (`3 * count ≥ N`). -/
theorem accountable_safety_dynamic_anchor_strengthened {T : BlockTree} {N : Nat}
    {IsJust : Nat → Nat → Prop} {V : VoteSystem T N}
    {justA justB : List T.Checkpoint} {finA finB : T.Checkpoint}
    (hExecA : DynamicExec IsJust V justA finA)
    (hExecB : DynamicExec IsJust V justB finB)
    (hconf : Conflicting T finA finB)
    (Slashed : ValidatorSet N)
    (hcov : ∀ v : Fin N, StrengthenedSlashable V v → Slashed v = true) :
    HasOneThird N Slashed := by
  unfold HasOneThird
  exact Nat.le_of_not_lt fun hlt => by
    have hNoDbl : ∀ s₁ t₁ s₂ t₂, SMLink V s₁ t₁ → SMLink V s₂ t₂ →
        T.slot t₁ = T.slot t₂ → t₁ = t₂ := by
      intro s₁ t₁ s₂ t₂ h1 h2 hslot
      by_cases heq : t₁ = t₂
      · exact heq
      · exfalso
        obtain ⟨v, hv1, hv2, hnot⟩ := quorum_intersection_honest_witness h1.2.2 h2.2.2 hlt
        have hsl : Slashed v = true :=
          hcov v (Or.inl ⟨s₁, t₁, s₂, t₂, hv1, hv2, hslot, heq⟩)
        rw [hsl] at hnot
        cases hnot
    have hNoCont : ∀ s₁ t₁ s₂ t₂, SMLink V s₁ t₁ → SMLink V s₂ t₂ →
        ¬ (T.slot s₁ ≤ T.slot s₂ ∧ T.slot t₂ ≤ T.slot t₁ ∧
          (T.slot s₁ < T.slot s₂ ∨ T.slot t₂ < T.slot t₁)) := by
      intro s₁ t₁ s₂ t₂ h1 h2 hc
      obtain ⟨v, hv1, hv2, hnot⟩ := quorum_intersection_honest_witness h1.2.2 h2.2.2 hlt
      have hsl : Slashed v = true :=
        hcov v (Or.inr ⟨s₁, t₁, s₂, t₂, hv1, hv2, hc.1, hc.2.1, hc.2.2⟩)
      rw [hsl] at hnot
      cases hnot
    have hTA : TightChain V justA := dynamicExec_tightChain hNoCont hExecA
    have hTB : TightChain V justB := dynamicExec_tightChain hNoCont hExecB
    obtain ⟨preA, hrevA, hfcA⟩ := tightChain_to_forwardChain hTA
    obtain ⟨preB, hrevB, hfcB⟩ := tightChain_to_forwardChain hTB
    rw [hrevA] at hfcA
    rw [hrevB] at hfcB
    have hfinA_mem : finA ∈ justA := dynamicExec_fin_mem hExecA
    have hfinB_mem : finB ∈ justB := dynamicExec_fin_mem hExecB
    rcases forwardChain_subset hNoDbl hNoCont hfcA hfcB with hsub | hsub
    · have hfinA_in_B : finA ∈ justB := by
        have h1 : finA ∈ T.genesis :: preA := hrevA ▸ List.mem_reverse.mpr hfinA_mem
        have h2 : finA ∈ T.genesis :: preB := hsub finA h1
        exact List.mem_reverse.mp (hrevB.symm ▸ h2)
      rcases tightChain_comparable hTB finA hfinA_in_B finB hfinB_mem with hab | hba
      · exact hconf.1 hab
      · exact hconf.2 hba
    · have hfinB_in_A : finB ∈ justA := by
        have h1 : finB ∈ T.genesis :: preB := hrevB ▸ List.mem_reverse.mpr hfinB_mem
        have h2 : finB ∈ T.genesis :: preA := hsub finB h1
        exact List.mem_reverse.mp (hrevA.symm ▸ h2)
      rcases tightChain_comparable hTA finA hfinA_mem finB hfinB_in_A with hab | hba
      · exact hconf.1 hab
      · exact hconf.2 hba

end EFConsensus
