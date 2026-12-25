/-!
# 3SF-mini / `leanSpec` Candidate Justifiability Ladder (`slot.py`)

Formalizes `Slot.is_justifiable_after` from `leanEthereum/leanSpec`
(`src/lean_spec/spec/forks/lstar/slot.py`) and proves:

1. **Executable-to-Specification Soundness & Completeness**:
   `isJustifiableAfterBool slot fin = true ↔ IsJustifiableAfter slot fin`,
   including the exact odd-discriminant characterization `4 * d + 1 = (2n + 1)^2 ↔ d = n * (n + 1)`.
2. **Closed-Form Rung Bijection**:
   `ladderRung k` enumerates all justifiable deltas strictly monotonically, with
   `highRung m = (m / 2) * ((m + 1) / 2)` for `k ≥ 6`.
3. **Exact Rung Gap & Θ(√δ) Sparsening**:
   For `k ≥ 6`, `ladderRung (k + 1) - ladderRung k = k / 2`, and no justifiable delta lies
   strictly between `ladderRung k` and `ladderRung (k + 1)`.
4. **Exact Gap-Check Characterization (Issue #1211)**:
   An interval `(s, t)` contains no justifiable slot after `fin` if and only if
   `s` and `t` are adjacent rungs. Skipping any intermediate rung forces `leanSpec`
   `state_transition.py` to refuse finalization.
-/

namespace EFConsensus

/-- `IMMEDIATE_JUSTIFICATION_WINDOW` from `leanSpec/spec/forks/lstar/slot.py`. -/
def IMMEDIATE_JUSTIFICATION_WINDOW : Nat := 5

/-- A natural number `d` is a perfect square: `d = n * n`. -/
def IsSquare (d : Nat) : Prop :=
  ∃ n : Nat, d = n * n

/-- A natural number `d` is a pronic (oblong) number: `d = n * (n + 1)`. -/
def IsPronic (d : Nat) : Prop :=
  ∃ n : Nat, d = n * (n + 1)

/-- Declarative 3SF-mini justifiability predicate on slot distance `delta = slot - finalized`. -/
def IsJustifiableDelta (d : Nat) : Prop :=
  d ≤ IMMEDIATE_JUSTIFICATION_WINDOW ∨ IsSquare d ∨ IsPronic d

/-- Declarative 3SF-mini `is_justifiable_after(slot, finalizedSlot)`. -/
def IsJustifiableAfter (slot finalizedSlot : Nat) : Prop :=
  finalizedSlot ≤ slot ∧ IsJustifiableDelta (slot - finalizedSlot)

/-- Executable translation of `Slot.is_justifiable_after` from `leanSpec/slot.py`
using integer square root and the odd pronic discriminant `4 * delta + 1`. -/
def isJustifiableDeltaBool (d : Nat) : Bool :=
  if d ≤ IMMEDIATE_JUSTIFICATION_WINDOW then
    true
  else if Nat.sqrt d * Nat.sqrt d == d then
    true
  else
    let disc := 4 * d + 1
    let r := Nat.sqrt disc
    (r * r == disc) && (r % 2 == 1)

/-- Executable translation of `Slot.is_justifiable_after(finalized_slot)`. -/
def isJustifiableAfterBool (slot finalizedSlot : Nat) : Bool :=
  if slot < finalizedSlot then
    false
  else
    isJustifiableDeltaBool (slot - finalizedSlot)

/-- `Slot.justified_index_after` from `leanSpec/slot.py`: returns `none` for slots at or
before the finalized boundary, and `some (slot - finalizedSlot - 1)` above it. -/
def justifiedIndexAfter (slot finalizedSlot : Nat) : Option Nat :=
  if slot ≤ finalizedSlot then
    none
  else
    some (slot - finalizedSlot - 1)

/-! ### Square-Root & Discriminant Equivalence -/

private theorem even_or_odd_nat (m : Nat) :
    (∃ n : Nat, m = 2 * n) ∨ (∃ n : Nat, m = 2 * n + 1) := by
  by_cases h : m % 2 = 0
  · exact Or.inl ⟨m / 2, by omega⟩
  · exact Or.inr ⟨m / 2, by omega⟩

private theorem mul_le_mul_self {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

private theorem mul_lt_mul_self {a b : Nat} (h : a < b) : a * a < b * b := by
  have h1 : a + 1 ≤ b := h
  have h2 : (a + 1) * (a + 1) ≤ b * b := mul_le_mul_self h1
  have h3 : a * a < (a + 1) * (a + 1) := by
    have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  omega

/-- Exact square root of a perfect square. -/
theorem sqrt_mul_self (n : Nat) : Nat.sqrt (n * n) = n := by
  have hle : Nat.sqrt (n * n) * Nat.sqrt (n * n) ≤ n * n := Nat.sqrt_le (n * n)
  have hlt : n * n < (Nat.sqrt (n * n) + 1) * (Nat.sqrt (n * n) + 1) :=
    Nat.lt_succ_sqrt (n * n)
  have h1 : Nat.sqrt (n * n) ≤ n :=
    Nat.le_of_not_lt fun hgt => by
      have := mul_lt_mul_self hgt
      omega
  have h2 : n ≤ Nat.sqrt (n * n) :=
    Nat.le_of_not_lt fun hlt' => by
      have hle' : Nat.sqrt (n * n) + 1 ≤ n := hlt'
      have := mul_le_mul_self hle'
      omega
  omega

/-- `Nat.sqrt d * Nat.sqrt d = d` characterizes perfect squares exactly. -/
theorem sqrt_mul_self_eq_iff (d : Nat) :
    Nat.sqrt d * Nat.sqrt d = d ↔ IsSquare d := by
  constructor
  · intro h
    exact ⟨Nat.sqrt d, h.symm⟩
  · rintro ⟨n, rfl⟩
    rw [sqrt_mul_self]

/-- Exact characterization of pronic numbers via the `leanSpec` odd discriminant `4*d + 1`. -/
theorem pronic_discriminant_iff (d : Nat) :
    (Nat.sqrt (4 * d + 1) * Nat.sqrt (4 * d + 1) = 4 * d + 1 ∧
      Nat.sqrt (4 * d + 1) % 2 = 1) ↔ IsPronic d := by
  constructor
  · rintro ⟨hsq, hodd⟩
    let r := Nat.sqrt (4 * d + 1)
    have hsq' : r * r = 4 * d + 1 := hsq
    have hr : r = 2 * (r / 2) + 1 := by omega
    refine ⟨r / 2, ?_⟩
    have hexp : r * r = 4 * ((r / 2) * (r / 2 + 1)) + 1 := by
      have h1 : r * r = (2 * (r / 2) + 1) * (2 * (r / 2) + 1) := by rw [← hr]
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : (2 * (r / 2)) * (2 * (r / 2)) = 4 * ((r / 2) * (r / 2)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (r / 2) 2 (r / 2), ← Nat.mul_assoc]
      have h3 : 4 * ((r / 2) * (r / 2 + 1)) = 4 * ((r / 2) * (r / 2)) + 4 * (r / 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    omega
  · rintro ⟨n, rfl⟩
    have hid : 4 * (n * (n + 1)) + 1 = (2 * n + 1) * (2 * n + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : (2 * n) * (2 * n) = 4 * (n * n) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm n 2 n, ← Nat.mul_assoc]
      omega
    rw [hid, sqrt_mul_self]
    exact ⟨rfl, by omega⟩

/-- Soundness and completeness of `isJustifiableDeltaBool` against `IsJustifiableDelta`. -/
theorem isJustifiableDeltaBool_eq_true_iff (d : Nat) :
    isJustifiableDeltaBool d = true ↔ IsJustifiableDelta d := by
  unfold isJustifiableDeltaBool IsJustifiableDelta
  by_cases hwin : d ≤ IMMEDIATE_JUSTIFICATION_WINDOW
  · simp [hwin]
  · simp only [hwin, ↓reduceIte, false_or]
    by_cases hsq : Nat.sqrt d * Nat.sqrt d = d
    · simp [hsq, (sqrt_mul_self_eq_iff d).mp hsq]
    · simp only [beq_iff_eq, hsq, ↓reduceIte, Bool.and_eq_true]
      rw [pronic_discriminant_iff]
      constructor
      · intro hp; exact Or.inr hp
      · rintro (hs | hp)
        · exact absurd ((sqrt_mul_self_eq_iff d).mpr hs) hsq
        · exact hp

/-- **Theorem 1 (`leanSpec/slot.py` Soundness & Completeness)**:
The executable `is_justifiable_after` implementation agrees with the declarative
3SF-mini justifiability specification on all pairs of natural-number slots. -/
theorem isJustifiableAfterBool_eq_true_iff (slot finalizedSlot : Nat) :
    isJustifiableAfterBool slot finalizedSlot = true ↔
      IsJustifiableAfter slot finalizedSlot := by
  unfold isJustifiableAfterBool IsJustifiableAfter
  by_cases hlt : slot < finalizedSlot
  · simp [hlt]
    omega
  · have hle : finalizedSlot ≤ slot := Nat.le_of_not_lt hlt
    simp [hlt, hle, isJustifiableDeltaBool_eq_true_iff]

/-- Decidability of `IsJustifiableAfter` certified directly via `isJustifiableAfterBool`. -/
instance decidableIsJustifiableAfter (slot finalizedSlot : Nat) :
    Decidable (IsJustifiableAfter slot finalizedSlot) :=
  decidable_of_iff (isJustifiableAfterBool slot finalizedSlot = true)
    (isJustifiableAfterBool_eq_true_iff slot finalizedSlot)

/-! ### Closed-Form Candidate Ladder Enumeration & Exact Gap Bounds -/

/-- Unified formula generating squares (`m = 2n → n²`) and pronics (`m = 2n+1 → n(n+1)`). -/
def highRung (m : Nat) : Nat :=
  (m / 2) * ((m + 1) / 2)

/-- Exact closed-form enumeration of all justifiable deltas `0, 1, 2, 3, 4, 5, 6, 9, 12, 16, ...`. -/
def ladderRung (k : Nat) : Nat :=
  if k ≤ 5 then k else highRung (k - 1)

theorem highRung_even (n : Nat) : highRung (2 * n) = n * n := by
  unfold highRung
  have h1 : (2 * n) / 2 = n := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]

theorem highRung_odd (n : Nat) : highRung (2 * n + 1) = n * (n + 1) := by
  unfold highRung
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  rw [h1, h2]

/-- Exact step size between consecutive `highRung` values:
`highRung (m + 1) - highRung m = (m + 1) / 2`. -/
theorem highRung_succ (m : Nat) :
    highRung (m + 1) = highRung m + (m + 1) / 2 := by
  rcases even_or_odd_nat m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [highRung_even, highRung_odd]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv, Nat.mul_add, Nat.mul_one]
  · rw [highRung_odd]
    have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [h2, highRung_even]
    have hdiv : (2 * (n + 1)) / 2 = n + 1 := by omega
    rw [hdiv, Nat.add_mul, Nat.one_mul]

theorem highRung_strictMono_succ (m : Nat) (hm : 1 ≤ m) :
    highRung m < highRung (m + 1) := by
  rw [highRung_succ]
  omega

/-- Every `highRung m` is either a square or a pronic, hence justifiable. -/
theorem highRung_justifiable (m : Nat) : IsJustifiableDelta (highRung m) := by
  rcases even_or_odd_nat m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [highRung_even]
    exact Or.inr (Or.inl ⟨n, rfl⟩)
  · rw [highRung_odd]
    exact Or.inr (Or.inr ⟨n, rfl⟩)

/-- Every `ladderRung k` is justifiable. -/
theorem ladderRung_justifiable (k : Nat) : IsJustifiableDelta (ladderRung k) := by
  unfold ladderRung
  split
  · next h => exact Or.inl h
  · exact highRung_justifiable (k - 1)

/-- **Theorem 2 (Exact Rung Step Width — Θ(√δ) Sparsening)**:
For every rung index `k ≥ 6`, the distance to the next justifiable rung is exactly `k / 2`. -/
theorem ladderRung_gap_exact (k : Nat) (hk : 6 ≤ k) :
    ladderRung (k + 1) = ladderRung k + k / 2 := by
  unfold ladderRung
  have h1 : ¬ (k + 1 ≤ 5) := by omega
  have h2 : ¬ (k ≤ 5) := by omega
  simp only [h1, h2, ↓reduceIte]
  have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [hsub, highRung_succ]
  have hsub2 : k - 1 + 1 = k := by omega
  rw [hsub2]

/-- Strict monotonicity of `ladderRung` across all `k : Nat`. -/
theorem ladderRung_strictMono_succ (k : Nat) : ladderRung k < ladderRung (k + 1) := by
  by_cases h5 : k < 5
  · unfold ladderRung
    have h1 : k ≤ 5 := by omega
    have h2 : k + 1 ≤ 5 := by omega
    simp [h1, h2]
  · by_cases heq : k = 5
    · subst heq
      decide
    · have hk : 6 ≤ k := by omega
      rw [ladderRung_gap_exact k hk]
      omega

theorem ladderRung_strictMono {i j : Nat} (h : i < j) : ladderRung i < ladderRung j := by
  induction h with
  | refl => exact ladderRung_strictMono_succ i
  | step _ ih => exact Nat.lt_trans ih (ladderRung_strictMono_succ _)

/-- No square or pronic number lies strictly between `highRung m` and `highRung (m + 1)`. -/
theorem no_square_or_pronic_between_highRung (m d : Nat)
    (h1 : highRung m < d) (h2 : d < highRung (m + 1)) :
    ¬ IsSquare d ∧ ¬ IsPronic d := by
  rcases even_or_odd_nat m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [highRung_even] at h1
    rw [highRung_odd] at h2
    constructor
    · rintro ⟨a, rfl⟩
      have hgt : n < a :=
        Nat.lt_of_not_le fun hle => by
          have := mul_le_mul_self hle
          omega
      have hge : (n + 1) * (n + 1) ≤ a * a := mul_le_mul_self hgt
      have hcmp : n * (n + 1) < (n + 1) * (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      omega
    · rintro ⟨a, rfl⟩
      by_cases hle : a < n
      · have hle' : a + 1 ≤ n := hle
        have : a * (a + 1) ≤ n * n := by
          have := Nat.mul_le_mul (Nat.le_of_lt hle) hle'
          omega
        omega
      · have hge : n ≤ a := Nat.le_of_not_lt hle
        have : n * (n + 1) ≤ a * (a + 1) := Nat.mul_le_mul hge (Nat.add_le_add_right hge 1)
        omega
  · rw [highRung_odd] at h1
    have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [hsucc, highRung_even] at h2
    constructor
    · rintro ⟨a, rfl⟩
      by_cases hle : a ≤ n
      · have := mul_le_mul_self hle
        have : n * n ≤ n * (n + 1) := Nat.mul_le_mul_left n (Nat.le_succ n)
        omega
      · have hge : n + 1 ≤ a := Nat.lt_of_not_le hle
        have := mul_le_mul_self hge
        omega
    · rintro ⟨a, rfl⟩
      by_cases hle : a ≤ n
      · have : a * (a + 1) ≤ n * (n + 1) := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
        omega
      · have hge : n + 1 ≤ a := Nat.lt_of_not_le hle
        have h1' : (n + 1) * (n + 1) ≤ (n + 1) * (n + 2) :=
          Nat.mul_le_mul_left (n + 1) (Nat.le_succ (n + 1))
        have h2' : (n + 1) * (n + 2) ≤ a * (a + 1) :=
          Nat.mul_le_mul hge (Nat.add_le_add_right hge 1)
        omega

/-- **Theorem 3 (Empty Inter-Rung Gap Theorem)**:
No justifiable delta lies strictly between consecutive rungs `ladderRung k` and
`ladderRung (k + 1)`. -/
theorem no_justifiable_between_rungs (k d : Nat)
    (h1 : ladderRung k < d) (h2 : d < ladderRung (k + 1)) :
    ¬ IsJustifiableDelta d := by
  by_cases hk : k < 5
  · unfold ladderRung at h1 h2
    have ha : k ≤ 5 := by omega
    have hb : k + 1 ≤ 5 := by omega
    simp only [ha, hb, ↓reduceIte] at h1 h2
    omega
  · by_cases hk5 : k = 5
    · subst hk5
      change 5 < d at h1
      change d < 6 at h2
      omega
    · have hk6 : 6 ≤ k := by omega
      unfold ladderRung at h1 h2
      have ha : ¬ (k ≤ 5) := by omega
      have hb : ¬ (k + 1 ≤ 5) := by omega
      simp only [ha, hb, ↓reduceIte] at h1 h2
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub] at h2
      have ⟨hnsq, hnpr⟩ := no_square_or_pronic_between_highRung (k - 1) d h1 h2
      have hge6 : 6 ≤ highRung (k - 1) := by
        have h5le : 5 ≤ k - 1 := by omega
        have hmono : ∀ m, 5 ≤ m → 6 ≤ highRung m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm5 : m = 4
            · subst hm5; decide
            · have hm' : 5 ≤ m := by omega
              have := ih hm'
              rw [highRung_succ]
              omega
        exact hmono (k - 1) h5le
      rintro (hwin | hsq | hpr)
      · unfold IMMEDIATE_JUSTIFICATION_WINDOW at hwin; omega
      · exact hnsq hsq
      · exact hnpr hpr

/-- **Theorem 4 (Surjectivity / Exact Bijection of `ladderRung`)**:
`IsJustifiableDelta d ↔ ∃ k, ladderRung k = d`. -/
theorem isJustifiableDelta_iff_exists_rung (d : Nat) :
    IsJustifiableDelta d ↔ ∃ k : Nat, ladderRung k = d := by
  constructor
  · intro hd
    rcases hd with hwin | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨d, by unfold ladderRung IMMEDIATE_JUSTIFICATION_WINDOW at *; simp [hwin]⟩
    · by_cases hn : n ≤ 2
      · have hle : n * n ≤ 5 := Nat.le_trans (Nat.mul_le_mul hn hn) (by decide)
        exact ⟨n * n, by unfold ladderRung; simp [hle]⟩
      · refine ⟨2 * n + 1, ?_⟩
        unfold ladderRung
        have hgt : ¬ (2 * n + 1 ≤ 5) := by omega
        simp only [hgt, ↓reduceIte]
        have hsub : 2 * n + 1 - 1 = 2 * n := by omega
        rw [hsub, highRung_even]
    · by_cases hn : n ≤ 1
      · have hle : n * (n + 1) ≤ 5 :=
          Nat.le_trans (Nat.mul_le_mul hn (Nat.add_le_add_right hn 1)) (by decide)
        exact ⟨n * (n + 1), by unfold ladderRung; simp [hle]⟩
      · refine ⟨2 * n + 2, ?_⟩
        unfold ladderRung
        have hgt : ¬ (2 * n + 2 ≤ 5) := by omega
        simp only [hgt, ↓reduceIte]
        have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
        rw [hsub, highRung_odd]
  · rintro ⟨k, rfl⟩
    exact ladderRung_justifiable k

/-- **Theorem 5 (Quadratic-Growth Lower Bound on Inter-Rung Spacing)**:
For every rung index `k ≥ 6`, letting `gap = ladderRung (k + 1) - ladderRung k`,
we have `gap = k / 2`, `4 * gap * gap ≤ 4 * ladderRung k + 4 * gap`, and
`ladderRung k ≤ (gap + 1) * (gap + 1)` — certifying exact `Θ(√δ)` rung sparsening. -/
theorem ladderRung_sqrt_growth (k : Nat) (hk : 6 ≤ k) :
    let gap := ladderRung (k + 1) - ladderRung k
    gap = k / 2 ∧
    4 * gap * gap ≤ 4 * ladderRung k + 4 * gap ∧
    ladderRung k ≤ (gap + 1) * (gap + 1) := by
  have hstep := ladderRung_gap_exact k hk
  have hgap : ladderRung (k + 1) - ladderRung k = k / 2 := by omega
  dsimp only
  refine ⟨hgap, ?_, ?_⟩
  · rw [hgap]
    unfold ladderRung
    have hnot : ¬ (k ≤ 5) := by omega
    simp only [hnot, ↓reduceIte]
    rcases even_or_odd_nat (k - 1) with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hk2 : k = 2 * n + 1 := by omega
      rw [hn, highRung_even]
      have hdiv : k / 2 = n := by omega
      rw [hdiv]
      have : 4 * n * n = 4 * (n * n) := by rw [Nat.mul_assoc]
      omega
    · have hk2 : k = 2 * n + 2 := by omega
      rw [hn, highRung_odd]
      have hdiv : k / 2 = n + 1 := by omega
      rw [hdiv]
      have h1 : 4 * (n + 1) * (n + 1) = 4 * (n * n) + 8 * n + 4 := by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have h2' : 4 * (n * (n + 1)) = 4 * (n * n) + 4 * n := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      omega
  · rw [hgap]
    unfold ladderRung
    have hnot : ¬ (k ≤ 5) := by omega
    simp only [hnot, ↓reduceIte]
    rcases even_or_odd_nat (k - 1) with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hk2 : k = 2 * n + 1 := by omega
      rw [hn, highRung_even]
      have hdiv : k / 2 = n := by omega
      rw [hdiv]
      exact mul_le_mul_self (Nat.le_succ n)
    · have hk2 : k = 2 * n + 2 := by omega
      rw [hn, highRung_odd]
      have hdiv : k / 2 = n + 1 := by omega
      rw [hdiv]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **Theorem 6 (Exact Adjacent-Rung Characterization of `leanSpec` Finalization Gap)**:
For two justifiable slots `s = fin + ladderRung i` and `t = fin + ladderRung j` with `i < j`,
there is NO justifiable slot after `fin` strictly between `s` and `t` if and only if
`j = i + 1` (adjacent rungs on the ladder). Skipping even a single rung (`i + 1 < j`)
produces an explicit intermediate justifiable slot `fin + ladderRung (i + 1)` that forces
`state_transition.py` to refuse finalization. -/
theorem finalization_gap_iff_adjacent_rungs (fin i j : Nat) (hij : i < j) :
    (∀ x : Nat, fin + ladderRung i < x → x < fin + ladderRung j → ¬ IsJustifiableAfter x fin) ↔
      j = i + 1 := by
  constructor
  · intro hno
    by_cases heq : j = i + 1
    · exact heq
    · exfalso
      have hlt : i + 1 < j := by omega
      have hr1 : ladderRung i < ladderRung (i + 1) := ladderRung_strictMono_succ i
      have hr2 : ladderRung (i + 1) < ladderRung j := ladderRung_strictMono hlt
      have hjust : IsJustifiableAfter (fin + ladderRung (i + 1)) fin := by
        refine ⟨Nat.le_add_right fin _, ?_⟩
        have hsub : fin + ladderRung (i + 1) - fin = ladderRung (i + 1) := by omega
        rw [hsub]
        exact ladderRung_justifiable (i + 1)
      exact hno (fin + ladderRung (i + 1)) (by omega) (by omega) hjust
  · rintro rfl x hx1 hx2 ⟨_, hjd⟩
    have hd1 : ladderRung i < x - fin := by omega
    have hd2 : x - fin < ladderRung (i + 1) := by omega
    exact no_justifiable_between_rungs i (x - fin) hd1 hd2 hjd

end EFConsensus
