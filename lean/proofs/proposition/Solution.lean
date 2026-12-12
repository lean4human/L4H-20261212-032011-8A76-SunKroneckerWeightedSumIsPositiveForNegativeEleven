import Target
import Checked

open SunNegEleven Finset

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hv := h (3349673 : ℝ) (by norm_num)
  rw [show ⌊(3349673 : ℝ)⌋₊ = 3349673 by exact Nat.floor_natCast 3349673] at hv
  change 0 < ∑ n ∈ Icc 1 3349673,
    (-1 : ℤ) ^ (n + ArithmeticFunction.cardFactors n) * character n at hv
  rw [witness checked] at hv
  exact (lt_irrefl _ hv)
