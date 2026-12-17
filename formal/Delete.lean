import Restore
import Dyadic

/- Expected costs after independently deleting unreserved faces. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

variable {R P Y H : Family α}

theorem mean_missed (g : Regime r t q L) (hf : Uniform (r+1) M) (pack : Packed M)
    (hb : Uniform (r+1) B) (out : ∀ X ∈ B, X ∉ M) (S : Family α) :
    (∑ Z ∈ S.powerset, mass (fun _ => q) S Z * ((missed r M B Z).card:ℝ)) ≤
      weight M B q := by
  let w := mass (fun _ => q) S
  calc
    _ = ∑ Z ∈ S.powerset, ∑ X ∈ B, w Z *
        (if basePart r M X ⊆ Z then 1 else 0) := by
      refine sum_congr rfl fun Z _ => ?_
      rw [← mul_sum,sum_boole]; rfl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro X hx
      by_cases sub : basePart r M X ⊆ S
      · change (∑ Z ∈ S.powerset, mass (fun _ => q) S Z * _) ≤ _
        rw [cylinder_const _ sub,basePart_size hf pack (hb X hx) (out X hx)]
        exact le_rfl
      have no : ∀ Z ∈ S.powerset, ¬ basePart r M X ⊆ Z :=
        fun Z hZ hg => sub (hg.trans (mem_powerset.mp hZ))
      rw [sum_eq_zero (fun Z hZ => by rw [if_neg (no Z hZ),mul_zero])]
      exact wt_nonneg _ g.qpos.le _

theorem Regime.high_loss (g : Regime r t q L)
    (dense : (F.card:ℝ) ≤ (((r:ℝ)+1)/16)^(t+1) * M.card)
    (sub : H ⊆ F) (big : ∀ X ∈ H, t < (contacts M X).card) :
    weight M H q ≤ M.card := by
  have hn := g.qpos
  have e : (((r:ℝ)+1)/16) * q = 1 := by rw [g.rate];field_simp
  calc
    _ ≤ (F.card:ℝ) * q^(t+1) := trivial_sum H (wt M q) _ (by positivity)
      (fun X hx => pow_le_pow_of_le_one hn.le g.qle (big X hx)) (card_le_card sub)
    _ ≤ ((((r:ℝ)+1)/16)^(t+1) * M.card) * q^(t+1) :=
      mul_le_mul_of_nonneg_right dense (by positivity)
    _ = _ := by rw [mul_right_comm, ← mul_pow,e,one_pow,one_mul]

theorem Regime.deletions (g : Regime r t q L)
    (hf : Uniform (r+1) M) (hp : Packed M) (sub : R ⊆ base r M)
    (rb : 8 * R.card ≤ (r+1)*M.card) :
    14 * (M.card:ℝ) ≤ q * ((base r M \ R).card:ℝ) := by
  have e : (base r M \ R).card + R.card = (r+1)*M.card :=
    (card_sdiff_add_card_eq_card sub).trans (base_size hf hp)
  have f : 7*((r+1)*M.card) ≤ 8*(base r M \ R).card := by omega
  have l : 7*(((r:ℝ)+1)*M.card) ≤ 8*((base r M \ R).card:ℝ) := by exact_mod_cast f
  rw [g.rate]
  field_simp
  linarith

theorem min_le_mean {β : Type*} (I : Finset β) (w cost : β → ℝ)
    (hn : I.Nonempty) (hw : ∀ i ∈ I, 0 ≤ w i) (tot : ∑ i ∈ I, w i = 1) :
    ∃ i ∈ I, cost i ≤ ∑ j ∈ I, w j * cost j := by
  obtain ⟨i,hi,lo⟩ := exists_min_image I cost hn
  refine ⟨i,hi,?_⟩
  calc
    _ = (∑ j ∈ I, w j) * cost i := by rw [tot,one_mul]
    _ = ∑ j ∈ I, w j * cost i := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (lo j hj) (hw j hj)

theorem deletion_choice (g : Regime r t q L)
    (hf : Uniform (r+1) M) (hp : Packed M) (sub : R ⊆ base r M)
    (rb : 8 * R.card ≤ (r+1)*M.card) (pb : P.card ≤ M.card)
    (hy : Uniform (r+1) Y) (oy : ∀ X ∈ Y, X ∉ M) (wy : weight M Y q ≤ M.card)
    (hh : Uniform (r+1) H) (oh : ∀ X ∈ H, X ∉ M) (wh : weight M H q ≤ M.card) :
    ∃ Z ⊆ base r M \ R,
      ((r:ℝ)+1)*M.card + P.card - Z.card + ((M.card:ℝ) + (Z.card:ℝ)/2) +
        (missed r M Y Z).card + (missed r M H Z).card ≤ ((r:ℝ)+1-3)*M.card := by
  let S := base r M \ R
  let w := mass (fun _ => q) S
  let f (Z : Family α) := ((missed r M Y Z).card:ℝ)
  let v (Z : Family α) := ((missed r M H Z).card:ℝ)
  let cost (Z : Family α) := f Z + v Z - (Z.card:ℝ)/2
  have w0 : ∀ Z ∈ S.powerset, 0 ≤ w Z := fun Z hZ =>
    mass_pos (p:=fun _ => q) (fun _ _ => ⟨g.qpos.le,g.qle⟩) (mem_powerset.mp hZ)
  obtain ⟨Z,hZ,hc⟩ := min_le_mean S.powerset w cost ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    w0 (total_mass _ _)
  have ey : (∑ Z ∈ S.powerset, w Z * f Z) ≤ M.card :=
    (mean_missed g hf hp hy oy S).trans wy
  have eh : (∑ Z ∈ S.powerset, w Z * v Z) ≤ M.card :=
    (mean_missed g hf hp hh oh S).trans wh
  have z : 14 * (M.card:ℝ) ≤ ∑ Z ∈ S.powerset, w Z * (Z.card:ℝ) :=
    (g.deletions hf hp sub rb).trans (mean_card q S).symm.le
  have goal := rounding (k:=(r:ℝ)+1) z (show (P.card:ℝ) ≤ M.card by exact_mod_cast pb) ey eh
  refine ⟨Z,mem_powerset.mp hZ,?_⟩
  change _ + f Z + v Z ≤ _
  have divsum (a : Family α → ℝ) :
      (∑ T ∈ S.powerset, a T / 2) = (∑ T ∈ S.powerset, a T) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  simp only [cost,mul_sub,mul_add,← mul_div_assoc,sum_sub_distrib,
    sum_add_distrib,divsum] at hc
  linarith only [hc,goal]

end SuperSauer
