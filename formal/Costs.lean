import Moments

/- The four contributions to the first conditional moment of Lemma 3. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

namespace Light
variable (hB : Light r t M B) (g : Regime r t q L) (h : Scale q L x a s t)
    (ht : T ∈ B) (cheap : Cheap r t q L x a M B) {X : Family α}

include hB g h ht cheap in
theorem zero_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, (common M T b).card = 0) :
    8 * (∑ b ∈ X, cond M x s L a T b) ≤ 1 := by
  have hx := h.xpos
  have ha := h.apos
  have hs := h.spos g
  have hl : 0 < L := by linarith [g.bigL]
  have sub (b) (hb : b ∈ X) := mem_adj.mp (hX hb)
  have size := card_le_card (sdiff_subset (s:=T.powersetCard r) (t:=base r M))
  rw [face_count (hB.size T ht)] at size
  have hi := sum_faces g.qpos.le (d:=x*L*a/256) (e:=2*s/x) (by positivity)
    (by positivity) (cond M x s L a T) (fun b _ => h.cond_nonneg g M T b)
    (show X ⊆ B from fun b hb => (sub b hb).1)
    (fun b hb => share_external hB.centres (hB.size T ht) (hB.size b (sub b hb).1)
      (sub b hb).2.2 (hz b hb))
    (fun A hA => cheap.buy A (mem_powersetCard.mp (mem_sdiff.mp hA).1).2 (mem_sdiff.mp hA).2)
    (fun b hb => (h.cond_zero g (hz b hb)).le) size
  rw [Nat.cast_add,Nat.cast_one] at hi
  linarith only [hi,h.noC g]

include hB g h ht cheap in
theorem base_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, (common M T b).card = 1)
    (hit : ∀ b ∈ X, Pays (basePart r M T) b) :
    8 * (∑ b ∈ X, cond M x s L a T b) ≤ 1 := by
  have hx := h.xpos
  have ht0 := g.tpos
  have size := (basePart_size hB.centres hB.pack (hB.size _ ht) (hB.outside T ht)).le.trans
    (hB.high T ht)
  have hi := sum_faces g.qpos.le (d:=x/(16*t)) (e:=2/x) (by positivity)
    (by positivity) (cond M x s L a T) (fun b _ => h.cond_nonneg g M T b)
    (show X ⊆ B from fun _ hb => (mem_adj.mp (hX hb)).1)
    hit (fun A hA => cheap.reserve A (mem_basePart.mp hA).2.2)
    (fun b hb => (h.cond_one g (hz b hb)).le) size
  linarith only [hi,h.oneBase g]

include hB g h ht in
theorem ext_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, (common M T b).card = 1)
    (hit : ∀ b ∈ X, ¬ Pays (basePart r M T) b) :
    8 * (∑ b ∈ X, cond M x s L a T b) ≤ 1 := by
  have hx := h.xpos
  have sub (b) (hb : b ∈ X) := mem_adj.mp (hX hb)
  have size : X.card ≤ t*(r+1) := external_bound hB.centres
    (fun b hb => hB.size b (sub b hb).1) (hB.size T ht) (hB.high T ht)
    (fun b hb => ⟨(sub b hb).2.1,card_pos.mp (by rw [hz b hb]; decide),(sub b hb).2.2,
      fun A hA hAb => hit b hb ⟨A,hA,hAb⟩⟩)
  have hi := trivial_sum X (cond M x s L a T) ((2/x)*q^2) (by positivity)
    (fun b hb => (h.cond_one g (hz b hb)).le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one g.qpos.le g.qle (hB.low b (sub b hb).1)) (by positivity))) size
  push_cast at hi
  linarith only [hi,h.oneExt g]

include hB g h ht in
theorem high_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, 2 ≤ (common M T b).card) :
    16 * (∑ b ∈ X, cond M x s L a T b) ≤ 1 := by
  have sub (b) (hb : b ∈ X) := (mem_adj.mp (hX hb)).1
  have size := many_common_bound hB.centres hB.pack (fun b hb => hB.size b (sub b hb))
    (hB.high T ht) hz
  have hi := trivial_sum X (cond M x s L a T) (32/L^2) (by positivity)
    (fun b hb => h.cond_many g M T b (hB.high b (sub b hb))) size
  push_cast at hi
  linarith only [hi,g.tiny]

include hB g h ht cheap in
theorem all_cost :
    16 * (∑ b ∈ adj B T, cond M x s L a T b) ≤ 7 := by
  classical
  let f := cond M x s L a T
  let c (b : Finset α) := (common M T b).card
  let D := adj B T
  let Z := D.filter (fun b => c b = 0)
  let Y := D.filter (fun b => ¬ c b = 0)
  let W := Y.filter (fun b => c b = 1)
  let H := Y.filter (fun b => ¬ c b = 1)
  let P := Pays (basePart r M T)
  let A := W.filter P
  let E := W.filter (fun b => ¬ P b)
  have z : (∑ b ∈ D, f b) = (∑ b ∈ Z, f b) + (∑ b ∈ A, f b) +
      (∑ b ∈ E, f b) + ∑ b ∈ H, f b := by
    rw [split_sum D (fun b => c b = 0),split_sum Y (fun b => c b = 1),split_sum W P]
    simp only [add_assoc]
    rfl
  change 16 * (∑ b ∈ D, f b) ≤ 7
  rw [z]
  have hw : W ⊆ D := (filter_subset _ Y).trans (filter_subset _ D)
  refine conditional_sum
    (hB.zero_cost g h ht cheap (filter_subset _ D) (fun b hb => (mem_filter.mp hb).2))
    (hB.base_cost g h ht cheap ((filter_subset _ W).trans hw)
      (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2) (fun b hb => (mem_filter.mp hb).2))
    (hB.ext_cost g h ht ((filter_subset _ W).trans hw)
      (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2) (fun b hb => (mem_filter.mp hb).2))
    (hB.high_cost g h ht ((filter_subset _ Y).trans (filter_subset _ D)) ?_) |>.trans (by norm_num)
  intro b hb
  obtain ⟨hy,h1⟩ := mem_filter.mp hb
  have h0 := (mem_filter.mp hy).2
  change 2 ≤ c b
  omega

end Light
end SuperSauer
