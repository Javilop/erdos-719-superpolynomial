import Arithmetic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace SuperSauer

structure Regime (r t : ℕ) (q L : ℝ) : Prop where
  two : 2 ≤ t
  rank : (1024*t)^(t+1) ≤ r+1
  scale : L = 1024*t
  rate : q = 16/((r:ℝ)+1)

variable {r t : ℕ} {q L x a s : ℝ}

namespace Regime
theorem tpos (g : Regime r t q L) : 0 < (t:ℝ) := by
  have := g.two
  exact_mod_cast (show 0 < t by omega)
theorem bigL (g : Regime r t q L) : 2048 ≤ L := by
  have h : (2:ℝ) ≤ t := by exact_mod_cast g.two
  rw [g.scale]; linarith
theorem rankR (g : Regime r t q L) : L^(t+1) ≤ (r:ℝ)+1 := by
  rw [g.scale]; exact_mod_cast g.rank
theorem big (g : Regime r t q L) : 4096*(t:ℝ) ≤ (r:ℝ)+1 := by
  have h := g.bigL
  have hsq : L^2 ≤ (r:ℝ)+1 := le_trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ L) (show 2 ≤ t+1 by have := g.two; omega)) g.rankR
  have l := g.scale
  nlinarith
theorem qpos (g : Regime r t q L) : 0 < q := by rw [g.rate]; positivity
theorem qle (g : Regime r t q L) : q ≤ 1 := by
  have h : (2:ℝ) ≤ t := by exact_mod_cast g.two
  rw [g.rate,div_le_iff₀ (by positivity)]
  linarith [g.big]
theorem constsmall (g : Regime r t q L) : 32/L^2 ≤ 1 := by
  have := g.bigL
  rw [div_le_iff₀ (by nlinarith : 0 < L^2)]; nlinarith
theorem tiny (g : Regime r t q L) :
    16 * (((t:ℝ)*t*4) * (32/L^2)) ≤ 1 := by
  have ht := g.tpos
  rw [g.scale]
  field_simp
  norm_num

end Regime

def coin (x s L a : ℝ) (b : ℕ) := (2*s/x)*(L*a)^b

structure Scale (q L x a s : ℝ) (t : ℕ) : Prop where
  large : 1 ≤ x
  one : 1 ≤ a
  ok : a^(t-1) ≤ x
  eq : s = q / (L*a)

namespace Scale
variable (g : Regime r t q L) (h : Scale q L x a s t)
include h in
theorem apos : 0 < a := lt_of_lt_of_le zero_lt_one h.one
include h in
theorem xpos : 0 < x := lt_of_lt_of_le zero_lt_one h.large
include g h in
theorem spos : 0 < s := by
  have hl : 0 < L := by linarith [g.bigL]
  rw [h.eq]
  exact div_pos g.qpos (mul_pos hl h.apos)
include g h in
theorem sle : s ≤ 1 := by
  have l := g.bigL
  have a1 := h.one
  rw [h.eq,div_le_iff₀ (by nlinarith : 0 < L*a)]
  nlinarith [g.qle]
include g h in
theorem norm : s * (L*a) = q := by
  have hl : 0 < L := by linarith [g.bigL]
  rw [h.eq,div_mul_cancel₀ _ (mul_pos hl h.apos).ne']
include g h in
theorem coin_cap {b : ℕ} (hb : b ≤ t) :
    coin x s L a b ≤ 32/L^2 := by
  have hl : 1 ≤ L := by linarith [g.bigL]
  have hx := h.xpos
  have ha := h.apos
  have hs := h.spos g
  have hq := g.qpos
  have lab : 1 ≤ L*a := one_le_mul_of_one_le_of_one_le hl h.one
  have e : (L*a)^t = (L*a)^(t-1) * (L*a) := by
    rw [← pow_succ, Nat.sub_add_cancel (by have := g.two; omega)]
  calc
    _ ≤ 2*s/x * (L*a)^t := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lab hb) (by positivity)
    _ = (2*q*L^(t-1))*(a^(t-1)/x) := by
      rw [e,mul_pow,← h.norm g]; ring
    _ ≤ 2*q*L^(t-1) := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ hx).mpr (by simpa using h.ok))
    _ ≤ _ := by
      have hl0 : 0 < L := by linarith
      have eq : L^(t-1) * L^2 = L^(t+1) := by
        rw [← pow_add,show t-1+2=t+1 by have := g.two; omega]
      rw [g.rate]
      field_simp
      nlinarith [g.rankR]

include g h in
theorem coin_pos (b : ℕ) : 0 < coin x s L a b := by
  have hl : 0 < L := by linarith [g.bigL]
  have hx := h.xpos
  have ha := h.apos
  have hs := h.spos g
  unfold coin
  positivity

include g h in
theorem noC : 8 * (((r:ℝ)+1) * ((2*s/x) * (x*L*a/256))) = 1 := by
  have hl : 0 < L := by linarith [g.bigL]
  have hx := h.xpos
  have ha := h.apos
  rw [h.eq,g.rate]
  field_simp
  ring

include g h in
theorem oneBase : 8 * ((t:ℝ) * ((2/x) * (x/(16*t)))) = 1 := by
  have hx := h.xpos
  have ht := g.tpos
  field_simp
  ring

include g h in
theorem oneExt : 8 * (((t:ℝ)*(r+1)) * ((2/x)*q^2)) ≤ 1 := by
  have hx := h.xpos
  have b := g.big
  rw [g.rate]
  field_simp
  nlinarith [h.large]

end Scale
end SuperSauer
