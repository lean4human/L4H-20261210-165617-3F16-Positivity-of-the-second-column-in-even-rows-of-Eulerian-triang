import Mathlib

-- Step-m Eulerian triangle T_m(n,k), note.tex eqs. (boundary),(recurrence):
-- T_m(n,1)=T_m(n,n)=1 (n ≥ 1) and, for 1<k<n,
-- T_m(n,k) = (m(n-k)+1) T_m(n-1,k-1) + (m(k-1)+1) T_m(n-1,k).
-- Values outside the triangle 1 ≤ k ≤ n are set to 0 and never used inside it.
def stepEulerT {R : Type*} [CommRing R] (m : R) : ℕ → ℕ → R
  | 0, _ => 0
  | n + 1, k =>
    if k < 1 ∨ n + 1 < k then 0
    else if k = 1 ∨ k = n + 1 then 1
    else (m * (((n + 1 : ℕ) : R) - (k : R)) + 1) * stepEulerT m n (k - 1)
      + (m * ((k : R) - 1) + 1) * stepEulerT m n k

-- Lemma 2 (lem:second): second column positive in even rows for r ≥ 3.
def wishpool_target_prop : Prop :=
  ∀ r : ℝ, 3 ≤ r → ∀ n : ℕ, 2 ≤ n → Even n → 0 < stepEulerT (-r) n 2
