import Rates
import Charges
import Sampling

/- Joint selection probabilities. No conditioning on null events is required. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

structure Light (r t : ℕ) (M B : Family α) : Prop where
  centres : Uniform (r+1) M
  pack : Packed M
  size : Uniform (r+1) B
  outside : ∀ X ∈ B, X ∉ M
  low : ∀ X ∈ B, 2 ≤ (contacts M X).card
  high : ∀ X ∈ B, (contacts M X).card ≤ t

structure Cheap (r t : ℕ) (q L x a : ℝ) (M B : Family α) : Prop where
  reserve : ∀ A ∈ base r M, degree M B q A ≤ x/(16*t)
  buy : ∀ A : Finset α, A.card = r → A ∉ base r M → degree M B q A ≤ x*L*a/256

def prob (M : Family α) (x s L a : ℝ) (U : Finset α) :=
  coin x s L a (contacts M U).card

def cond (M : Family α) (x s L a : ℝ) (T U : Finset α) :=
  s ^ (contacts M U \ contacts M T).card * prob M x s L a U

def adj (B : Family α) (T : Finset α) : Family α := by
  classical
  exact (B.erase T).filter (fun X => Touch T X)

theorem mem_adj : U ∈ adj B T ↔ U ∈ B ∧ U ≠ T ∧ Touch T U := by
  classical
  simp only [adj,mem_filter,mem_erase]
  tauto

namespace Scale
variable (g : Regime r t q L) (h : Scale q L x a s t)
include g h

theorem cond_nonneg (M : Family α) (T X : Finset α) :
    0 ≤ cond M x s L a T X :=
  mul_nonneg (pow_nonneg (h.spos g).le _) (h.coin_pos g _).le

theorem cond_many (M : Family α) (T X : Finset α) (ht : (contacts M X).card ≤ t) :
    cond M x s L a T X ≤ 32/L^2 :=
  (mul_le_of_le_one_left (h.coin_pos g _).le
    (pow_le_one₀ (h.spos g).le (h.sle g))).trans (h.coin_cap g ht)

theorem cond_formula (M : Family α) (T X : Finset α) :
    cond M x s L a T X * s ^ (common M T X).card = 2*s/x * wt M q X := by
  rw [cond,prob,coin,wt, mul_right_comm, ← pow_add,common,inter_comm,
    card_sdiff_add_card_inter, normalize _ _ _ q (h.norm g)]

theorem cond_zero (hz : (common M T U).card = 0) :
    cond M x s L a T U = 2*s/x * wt M q U := by
  simpa only [hz,pow_zero,mul_one] using h.cond_formula g M T U

theorem cond_one (hz : (common M T U).card = 1) :
    cond M x s L a T U = 2/x * wt M q U := by
  apply mul_right_cancel₀ (h.spos g).ne'
  have e := h.cond_formula g M T U
  rw [hz,pow_one] at e
  rw [e];ring

theorem total_coins (M B : Family α) (hx : weight M B q = x * M.card) :
    (∑ b ∈ B, s^(contacts M b).card * prob M x s L a b) = 2 * (s * M.card) := by
  have e (b : Finset α) : s^(contacts M b).card * prob M x s L a b = 2*s/x * wt M q b :=
    normalize s (L*a) x q (h.norm g) _
  simp_rw [e, ← mul_sum]
  change 2*s/x * weight M B q = _
  rw [hx,← mul_assoc,div_mul_cancel₀ _ h.xpos.ne',mul_assoc]

end Scale
end SuperSauer
