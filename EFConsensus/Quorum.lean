/-!
# Exact Supermajority Quorum Intersection (`3 * votes ≥ 2 * N`)

Formalizes the integer supermajority arithmetic from `leanEthereum/leanSpec`
(`src/lean_spec/spec/forks/lstar/state_transition.py`, `3 * count >= 2 * validator_count`)
over a finite validator registry `Fin N`, completely constructively in Lean 4.36.0 core.

Main theorems:
- `countV_union_add_inter`: Exact inclusion-exclusion over `Fin N`.
- `quorum_intersection_third`: Any two `2/3`-supermajority validator sets intersect in at
  least `N / 3` validators (`3 * countV (vInter A B) ≥ N`).
- `quorum_intersection_honest_witness`: If strictly fewer than `N / 3` validators are
  Byzantine (`3 * countV Byz < N`), then any two supermajorities share an honest validator.
- `slashable_quorum_lower_bound`: If every validator in the intersection of two
  supermajorities is slashable, then at least `N / 3` validators are slashable.
-/

namespace EFConsensus

/-- A validator subset of the `N`-validator registry represented as a boolean indicator. -/
abbrev ValidatorSet (N : Nat) := Fin N → Bool

/-- Pointwise union of validator subsets. -/
def vUnion {N : Nat} (A B : ValidatorSet N) : ValidatorSet N :=
  fun v => A v || B v

/-- Pointwise intersection of validator subsets. -/
def vInter {N : Nat} (A B : ValidatorSet N) : ValidatorSet N :=
  fun v => A v && B v

/-- Pointwise subset inclusion (`A ⊆ B`). -/
def vSub {N : Nat} (A B : ValidatorSet N) : Prop :=
  ∀ v : Fin N, A v = true → B v = true

/-- Exact validator count via `List.finRange N`. -/
def countV {N : Nat} (A : ValidatorSet N) : Nat :=
  ((List.finRange N).filter A).length

/-- Exact integer `2/3` supermajority predicate matching `leanSpec/state_transition.py`:
`0 < N ∧ 3 * count >= 2 * N`. -/
def HasSupermajority (N : Nat) (A : ValidatorSet N) : Prop :=
  0 < N ∧ 3 * countV A ≥ 2 * N

/-- Exact integer `1/3` accountable slashing threshold: `3 * count ≥ N`. -/
def HasOneThird (N : Nat) (A : ValidatorSet N) : Prop :=
  3 * countV A ≥ N

/-! ### List-Filter Cardinality Lemmas -/

private theorem filter_length_le {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter, List.length]
    cases p x <;> simp <;> have := filter_length_le p xs <;> omega

private theorem filter_length_mono {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter]
    have ih := filter_length_mono h xs
    cases hp : p x
    · cases q x <;> simp <;> omega
    · have hq : q x = true := h x hp
      simp [hq]
      omega

private theorem filter_union_add_inter {α : Type} (p q : α → Bool) :
    ∀ l : List α,
      (l.filter (fun x => p x || q x)).length + (l.filter (fun x => p x && q x)).length =
      (l.filter p).length + (l.filter q).length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter]
    have ih := filter_union_add_inter p q xs
    cases p x <;> cases q x <;> simp <;> omega

private theorem exists_mem_of_filter_lt {α : Type} {p q : α → Bool} :
    ∀ l : List α, (l.filter q).length < (l.filter p).length →
      ∃ x ∈ l, p x = true ∧ q x = false
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.filter] at h
    cases hp : p x
    · cases hq : q x
      · simp only [hp, hq] at h
        obtain ⟨y, hy, hpy, hqy⟩ := exists_mem_of_filter_lt xs h
        exact ⟨y, List.mem_cons_of_mem x hy, hpy, hqy⟩
      · simp only [hp, hq, List.length_cons] at h
        have hlt : (xs.filter q).length < (xs.filter p).length := by omega
        obtain ⟨y, hy, hpy, hqy⟩ := exists_mem_of_filter_lt xs hlt
        exact ⟨y, List.mem_cons_of_mem x hy, hpy, hqy⟩
    · cases hq : q x
      · exact ⟨x, List.mem_cons_self, hp, hq⟩
      · simp only [hp, hq, List.length_cons] at h
        have hlt : (xs.filter q).length < (xs.filter p).length := by omega
        obtain ⟨y, hy, hpy, hqy⟩ := exists_mem_of_filter_lt xs hlt
        exact ⟨y, List.mem_cons_of_mem x hy, hpy, hqy⟩

/-! ### Quorum Intersection & Byzantine Accountability Theorems -/

/-- Every validator subset has size at most `N`. -/
theorem countV_le_N {N : Nat} (A : ValidatorSet N) : countV A ≤ N := by
  unfold countV
  have h1 := filter_length_le A (List.finRange N)
  rw [List.length_finRange] at h1
  exact h1

/-- Monotonicity of validator cardinality under subset inclusion. -/
theorem countV_mono {N : Nat} {A B : ValidatorSet N} (h : vSub A B) :
    countV A ≤ countV B :=
  filter_length_mono h (List.finRange N)

/-- Inclusion-exclusion for validator subsets over `Fin N`. -/
theorem countV_union_add_inter {N : Nat} (A B : ValidatorSet N) :
    countV (vUnion A B) + countV (vInter A B) = countV A + countV B :=
  filter_union_add_inter A B (List.finRange N)

/-- **Theorem 7 (Exact 1/3 Quorum Intersection)**:
Any two `2/3`-supermajorities `A, B` intersect in at least `N / 3` validators
(`3 * countV (vInter A B) ≥ N`). -/
theorem quorum_intersection_third {N : Nat} {A B : ValidatorSet N}
    (hA : HasSupermajority N A) (hB : HasSupermajority N B) :
    HasOneThird N (vInter A B) := by
  unfold HasOneThird
  have hie := countV_union_add_inter A B
  have hunion := countV_le_N (vUnion A B)
  have h1 := hA.2
  have h2 := hB.2
  omega

/-- Every pair of `2/3`-supermajorities has a nonempty intersection. -/
theorem quorum_intersection_nonempty {N : Nat} {A B : ValidatorSet N}
    (hA : HasSupermajority N A) (hB : HasSupermajority N B) :
    ∃ v : Fin N, A v = true ∧ B v = true := by
  have h3 := quorum_intersection_third hA hB
  unfold HasOneThird at h3
  have hpos : 0 < countV (vInter A B) := by
    have hN := hA.1
    omega
  simp only [countV, List.length_pos_iff_exists_mem, List.mem_filter, List.mem_finRange,
    true_and] at hpos
  obtain ⟨v, hv⟩ := hpos
  unfold vInter at hv
  simp only [Bool.and_eq_true] at hv
  exact ⟨v, hv⟩

/-- **Theorem 8 (Honest Witness in Quorum Intersection)**:
If `A` and `B` are `2/3`-supermajorities and `Byz` contains strictly fewer than `N / 3`
validators (`3 * countV Byz < N`), then there exists a validator `v ∈ A ∩ B \ Byz`. -/
theorem quorum_intersection_honest_witness {N : Nat} {A B Byz : ValidatorSet N}
    (hA : HasSupermajority N A) (hB : HasSupermajority N B)
    (hByz : 3 * countV Byz < N) :
    ∃ v : Fin N, A v = true ∧ B v = true ∧ Byz v = false := by
  have h3 := quorum_intersection_third hA hB
  unfold HasOneThird at h3
  have hlt : countV Byz < countV (vInter A B) := by omega
  obtain ⟨v, _, hinter, hnotbyz⟩ := exists_mem_of_filter_lt (List.finRange N) hlt
  unfold vInter at hinter
  simp only [Bool.and_eq_true] at hinter
  exact ⟨v, hinter.1, hinter.2, hnotbyz⟩

/-- **Theorem 9 (Accountable Slashing Lower Bound)**:
If every validator in the intersection of two `2/3`-supermajorities is marked in `Slashable`,
then at least `N / 3` validators are slashable (`3 * countV Slashable ≥ N`). -/
theorem slashable_quorum_lower_bound {N : Nat} {A B Slashable : ValidatorSet N}
    (hA : HasSupermajority N A) (hB : HasSupermajority N B)
    (hcov : ∀ v : Fin N, A v = true → B v = true → Slashable v = true) :
    HasOneThird N Slashable := by
  have hsub : vSub (vInter A B) Slashable := by
    intro v hv
    unfold vInter at hv
    simp only [Bool.and_eq_true] at hv
    exact hcov v hv.1 hv.2
  have hmono := countV_mono hsub
  have h3 := quorum_intersection_third hA hB
  unfold HasOneThird at h3 ⊢
  omega

/-- Full registry (`fun _ => true`) has cardinality `N` and is a supermajority for `N > 0`. -/
theorem countV_all (N : Nat) : countV (fun _ : Fin N => true) = N := by
  unfold countV
  have h : (List.finRange N).filter (fun _ => true) = List.finRange N := by
    induction List.finRange N with
    | nil => rfl
    | cons x xs ih => simp [List.filter, ih]
  rw [h, List.length_finRange]

theorem hasSupermajority_all {N : Nat} (hN : 0 < N) :
    HasSupermajority N (fun _ : Fin N => true) := by
  refine ⟨hN, ?_⟩
  rw [countV_all]
  omega

end EFConsensus
