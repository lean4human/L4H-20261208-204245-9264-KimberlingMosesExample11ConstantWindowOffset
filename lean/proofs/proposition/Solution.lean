import Target

open scoped Classical

-- Test the next integer against the A-values available from the current B-prefix.
private def windowB (c : ℕ) (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | j + 1 =>
    let x := windowB c j + 1
    if ∃ i : Fin (j / 4 + 1),
      windowB c (2 * i.val) + windowB c (4 * i.val) + c = x
    then x + 1
    else x
termination_by j
decreasing_by all_goals omega

private def windowA (c n : ℕ) : ℕ :=
  windowB c (2 * n) + windowB c (4 * n) + c

private theorem windowB_mono (c : ℕ) : StrictMono (windowB c) := by
  apply strictMono_nat_of_lt_succ
  intro j
  conv_rhs => rw [windowB]
  split <;> omega

private theorem windowB_pos (c j : ℕ) : 0 < windowB c j := by
  have h := (windowB_mono c).monotone (Nat.zero_le j)
  rw [windowB] at h
  omega

private theorem windowA_gap (c : ℕ) {i k : ℕ} (hik : i < k) :
    windowA c i + 2 ≤ windowA c k := by
  have h₂ := windowB_mono c (show 2 * i < 2 * k by omega)
  have h₄ := windowB_mono c (show 4 * i < 4 * k by omega)
  unfold windowA
  omega

-- An A-value equal to B(j)+1 uses only previously computed B-values.
private theorem windowB_step (c j : ℕ) :
    windowB c (j + 1) =
      if ∃ i : ℕ, windowA c i = windowB c j + 1
      then windowB c j + 2 else windowB c j + 1 := by
  classical
  have he :
      (∃ i : Fin (j / 4 + 1),
        windowB c (2 * i.val) + windowB c (4 * i.val) + c = windowB c j + 1) ↔
      (∃ i : ℕ, windowA c i = windowB c j + 1) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, hi⟩
    · rintro ⟨i, hi⟩
      have hp := windowB_pos c (2 * i)
      have hj : 4 * i ≤ j := by
        apply Nat.le_of_not_gt
        intro h
        have := windowB_mono c h
        unfold windowA at hi
        omega
      exact ⟨⟨i, by omega⟩, hi⟩
  conv_lhs => rw [windowB]
  by_cases h : ∃ i : ℕ, windowA c i = windowB c j + 1
  · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hi => h (he.mp hi))]

private theorem windowB_disjoint (c i j : ℕ) : windowA c i ≠ windowB c j := by
  cases j with
  | zero =>
    have h₂ := windowB_pos c (2 * i)
    have h₄ := windowB_pos c (4 * i)
    rw [windowB]
    unfold windowA
    omega
  | succ j =>
    rw [windowB_step]
    split
    · rename_i ha
      rcases ha with ⟨k, hk⟩
      intro hi
      rcases lt_trichotomy i k with h | rfl | h
      · have := windowA_gap c h
        omega
      · omega
      · have := windowA_gap c h
        omega
    · rename_i ha
      intro hi
      exact ha ⟨i, hi⟩

private theorem windowB_covers (c j x : ℕ) (hx : 0 < x) (hle : x ≤ windowB c j) :
    (∃ i, windowA c i = x) ∨ (∃ i, windowB c i = x) := by
  induction j with
  | zero =>
    rw [windowB] at hle
    exact Or.inr ⟨0, by rw [windowB]; omega⟩
  | succ j ih =>
    by_cases h : x ≤ windowB c j
    · exact ih h
    · by_cases he : x = windowB c (j + 1)
      · exact Or.inr ⟨j + 1, he.symm⟩
      · rw [windowB_step] at hle he
        split at hle
        · rename_i ha
          simp only [ite_eq_left ha] at he
          rcases ha with ⟨i, hi⟩
          exact Or.inl ⟨i, by omega⟩
        · rename_i ha
          simp only [ite_eq_right ha] at he
          omega

private theorem windowSolution (c : ℕ) :
    KimberlingMosesWindowSolution c (windowA c) (windowB c) := by
  refine ⟨fun _ _ h => by have := windowA_gap c h; omega, windowB_mono c,
    fun n => by unfold windowA; have := windowB_pos c (2 * n); omega,
    windowB_pos c, windowB_disjoint c, ?_, by rw [windowB], fun _ => rfl⟩
  intro x hx
  have h : x ≤ windowB c x := by
    clear hx
    induction x with
    | zero => exact Nat.zero_le _
    | succ x ih =>
      exact (Nat.succ_le_succ ih).trans
        (Nat.succ_le_of_lt (windowB_mono c (Nat.lt_succ_self x)))
  exact windowB_covers c x x hx h

private theorem windowB_initial (c j : ℕ) (hj : j ≤ c) :
    windowB c j = j + 1 := by
  induction j with
  | zero => rw [windowB]
  | succ j ih =>
    rw [windowB_step, ite_eq_right]
    · rw [ih (by omega)]
    · rintro ⟨i, hi⟩
      have h₂ := windowB_pos c (2 * i)
      have h₄ := windowB_pos c (4 * i)
      rw [ih (by omega)] at hi
      unfold windowA at hi
      omega

private theorem windowA_initial (c n : ℕ) (hn : 4 * n ≤ c) :
    windowA c n = 6 * n + c + 2 := by
  unfold windowA
  rw [windowB_initial c (2 * n) (by omega), windowB_initial c (4 * n) hn]
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hne : (20000 : ℕ) ≠ 2 := by omega
  apply hne
  apply (h 20000 (by omega)).mp
  refine ⟨windowA 20000, windowB 20000, windowA 20001, windowB 20001,
    windowSolution 20000, windowSolution 20001, ?_⟩
  intro n hn
  rw [windowA_initial 20001 n (by omega), windowA_initial 20000 n (by omega),
    windowA_initial 20001 0 (by omega), windowA_initial 20000 0 (by omega)]
  omega
