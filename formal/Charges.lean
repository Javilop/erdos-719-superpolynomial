import Bounds
import Arithmetic

/- Weighted incidence estimates with fixed sets B,T. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

def wt (M : Family α) (q : ℝ) (X : Finset α) := q ^ (contacts M X).card
def weight (M B : Family α) (q : ℝ) := ∑ X ∈ B, wt M q X
def through (B : Family α) (A : Finset α) := B.filter (fun X => A ⊆ X)
def degree (M B : Family α) (q : ℝ) (A : Finset α) := weight M (through B A) q

theorem wt_nonneg (M : Family α) {q : ℝ} (hq : 0 ≤ q) (X : Finset α) :
    0 ≤ wt M q X := pow_nonneg hq _

theorem share_external (hu : Uniform (r+1) M) (hT : T.card = r+1) (hX : U.card = r+1)
    (ht : Touch T U) (hz : (common M T U).card = 0) :
    ∃ A ∈ T.powersetCard r \ base r M, A ⊆ U := by
  obtain ⟨A,ha,s,s'⟩ := ht.common hT
  refine ⟨A,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨s,ha⟩,?_⟩,s'⟩
  intro h
  obtain ⟨C,hc,hc',_⟩ := mem_base.mp h
  have hc0 := hu C hc
  have e : C ∈ common M T U := mem_inter.mpr
    ⟨in_contact.mpr ⟨hc,touching_face (hc0.trans hT.symm) (by omega) hc' s⟩,
      in_contact.mpr ⟨hc,touching_face (hc0.trans hX.symm) (by omega) hc' s'⟩⟩
  have := card_pos.mpr (show (common M T U).Nonempty from ⟨_,e⟩)
  omega

theorem sum_faces {X I : Family α} {q d e : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (he : 0 ≤ e)
    (f : Finset α → ℝ) (f0 : ∀ b ∈ X, 0 ≤ f b) (hX : X ⊆ B)
    (cov : ∀ b ∈ X, ∃ A ∈ I, A ⊆ b) (bound : ∀ A ∈ I, degree M B q A ≤ d)
    (hf : ∀ b ∈ X, f b ≤ e * wt M q b) {n : ℕ} (size : I.card ≤ n) :
    (∑ b ∈ X, f b) ≤ n * (e*d) := by
  refine le_trans (sum_via X I (fun A b => A ⊆ b) f (e*d) f0 cov ?_)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (mul_nonneg he hd))
  intro A hA
  calc
    _ ≤ ∑ b ∈ through X A, e * wt M q b :=
      sum_le_sum (fun b hb => hf b (mem_filter.mp hb).1)
    _ = e * weight M (through X A) q := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ he
      refine le_trans ?_ (bound A hA)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hX)
        (fun b _ _ => wt_nonneg _ hq _)

theorem split_sum {β : Type*} (X : Finset β) (P : β → Prop) [DecidablePred P]
    (f : β → ℝ) :
    (∑ b ∈ X, f b) = (∑ b ∈ X.filter P, f b) + ∑ b ∈ X.filter (fun b => ¬ P b), f b :=
  (sum_filter_add_sum_filter_not X P f).symm

end SuperSauer
