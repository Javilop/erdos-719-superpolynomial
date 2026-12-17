import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace SuperSauer

/-- Selection cancels the scale at every contact count. -/
theorem normalize (s mult x q : ℝ) (h : s * mult = q) (b : ℕ) :
    s ^ b * (2 * s / x * mult ^ b) = 2 * s / x * q ^ b := by
  rw [← h, mul_pow]
  ring

/-- The four contributions to the first conditional moment.
The inputs have already been multiplied by the probability p. -/
theorem conditional_sum {z b e h p : ℝ}
    (hz : 8 * z ≤ p) (hb : 8 * b ≤ p) (he : 8 * e ≤ p) (hh : 16 * h ≤ p) :
    16 * (z + b + e + h) ≤ 7 * p := by
  linarith

/-- Summing the deletion and repair estimates. -/
theorem rounding {k m Z P W high : ℝ}
    (hZ : 14 * m ≤ Z) (hP : P ≤ m) (hW : W ≤ m) (hh : high ≤ m) :
    k * m + P - Z + (m + Z / 2) + W + high ≤ (k - 3) * m := by
  linarith

end SuperSauer
