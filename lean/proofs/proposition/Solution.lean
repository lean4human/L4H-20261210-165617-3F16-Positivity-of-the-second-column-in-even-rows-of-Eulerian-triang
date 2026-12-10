import Target

private theorem firstColumn (r : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    stepEulerT (-r) n 1 = 1 := by
  cases n with
  | zero => omega
  | succ n => simp [stepEulerT]

private theorem secondColumnStep (r : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    stepEulerT (-r) (n + 1) 2 =
      1 - r * ((n : ℝ) - 1) + (1 - r) * stepEulerT (-r) n 2 := by
  rw [stepEulerT]
  simp only [show ¬ (2 < 1 ∨ n + 1 < 2) by omega, ite_false,
    show ¬ (2 = 1 ∨ 2 = n + 1) by omega, Nat.reduceSubDiff,
    firstColumn r n (by omega), Nat.cast_add, Nat.cast_one]
  norm_num
  ring

private theorem secondColumnPair (r : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    stepEulerT (-r) (n + 2) 2 - 1 =
      (r - 1) ^ 2 * (stepEulerT (-r) n 2 - 1) +
      r * (r - 2) * ((n : ℝ) - 2) + 2 * (r * (r - 3) + 1) := by
  change stepEulerT (-r) ((n + 1) + 1) 2 - 1 = _
  rw [secondColumnStep r (n + 1) (by omega), secondColumnStep r n hn]
  push_cast
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr n hn he
  have bound (m : ℕ) : 1 ≤ stepEulerT (-r) (2 + 2 * m) 2 := by
    induction m with
    | zero => norm_num [stepEulerT]
    | succ m ih =>
      rw [show 2 + 2 * (m + 1) = (2 + 2 * m) + 2 by omega]
      have h := secondColumnPair r (2 + 2 * m) (by omega)
      have hm : (2 : ℝ) ≤ ((2 + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 + 2 * m)
      have hterms : 0 ≤ (r - 1) ^ 2 * (stepEulerT (-r) (2 + 2 * m) 2 - 1) +
          r * (r - 2) * (((2 + 2 * m : ℕ) : ℝ) - 2) + 2 * (r * (r - 3) + 1) := by
        have ha : 0 ≤ (r - 1) ^ 2 * (stepEulerT (-r) (2 + 2 * m) 2 - 1) :=
          mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ih)
        have hb : 0 ≤ r * (r - 2) * (((2 + 2 * m : ℕ) : ℝ) - 2) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hm)
        have hc : 0 ≤ r * (r - 3) := mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
  obtain ⟨m, rfl⟩ := he
  have hh := bound (m - 1)
  rw [show 2 + 2 * (m - 1) = m + m by omega] at hh
  linarith
