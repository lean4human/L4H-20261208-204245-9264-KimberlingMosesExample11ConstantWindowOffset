import Mathlib.Order.Monotone.Basic

/-- A zero-indexed complementary solution of the offset equation. -/
structure KimberlingMosesWindowSolution (c : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ j, 0 < b j
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  b_zero : b 0 = 1
  equation : ∀ n, a n = b (2 * n) + b (4 * n) + c

/-- Constancy of the signed difference in (11) on the inclusive printed window. -/
def kimberlingMosesConstantWindow (a aNext : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, n ≤ 5000 → (aNext n : ℤ) - (a n : ℤ) = (aNext 0 : ℤ) - (a 0 : ℤ)

/-- Kimberling–Moses, §4 pp. 9–10, the question following Example 11. -/
def wishpool_target_prop : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    ((∃ a b aNext bNext : ℕ → ℕ,
      KimberlingMosesWindowSolution c a b ∧
      KimberlingMosesWindowSolution (c + 1) aNext bNext ∧
      kimberlingMosesConstantWindow a aNext) ↔ c = 2)
