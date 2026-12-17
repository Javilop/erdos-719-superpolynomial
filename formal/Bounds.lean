import LocalCounts
import Coins

/- Counting by a cover, with repetitions allowed. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

variable {ι β : Type*}

theorem count_via (X : Finset β) (I : Finset ι) (G : ι → β → Prop) [∀ i, DecidablePred (G i)]
    (a : ℕ) (cover : ∀ b ∈ X, ∃ i ∈ I, G i b)
    (bound : ∀ i ∈ I, (X.filter (G i)).card ≤ a) : X.card ≤ I.card * a := by
  classical
  have sub : X ⊆ I.biUnion fun i => X.filter (G i) := by
    intro b hb
    obtain ⟨i,hi,hb'⟩ := cover b hb
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hb,hb'⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum bound : (∑ i ∈ I, (X.filter (G i)).card) ≤ ∑ _ ∈ I, a)

theorem sum_via (X : Finset β) (I : Finset ι) (G : ι → β → Prop) [∀ i, DecidablePred (G i)]
    (f : β → ℝ) (a : ℝ) (f0 : ∀ b ∈ X, 0 ≤ f b)
    (cover : ∀ b ∈ X, ∃ i ∈ I, G i b)
    (bound : ∀ i ∈ I, (∑ b ∈ X.filter (G i), f b) ≤ a) :
    (∑ b ∈ X, f b) ≤ I.card * a := by
  classical
  calc
    _ ≤ ∑ b ∈ X, ∑ i ∈ I, if G i b then f b else 0 := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨i,hi,hb'⟩ := cover b hb
      exact le_trans (le_of_eq (if_pos hb').symm) (single_le_sum
        (f:=fun i => if G i b then f b else (0:ℝ))
        (fun j _ => by split; exact f0 b hb;exact le_rfl) hi)
    _ = ∑ i ∈ I, ∑ b ∈ X.filter (G i), f b := by rw [sum_comm];simp_rw [sum_filter]
    _ ≤ ∑ _ ∈ I, a := sum_le_sum bound
    _ = _ := by simp

theorem trivial_sum (X : Finset β) (f : β → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ b ∈ X, f b ≤ a) {n : ℕ} (hn : X.card ≤ n) :
    (∑ b ∈ X, f b) ≤ n * a := by
  calc
    _ ≤ ∑ _ ∈ X, a := sum_le_sum hf
    _ = X.card * a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha

def common (M : Family α) (T X : Finset α) := contacts M T ∩ contacts M X

theorem many_common_bound (hf : Uniform (r+1) M) (hp : Packed M)
    (hb : Uniform (r+1) B) (ht : (contacts M T).card ≤ t)
    (many : ∀ X ∈ B, 2 ≤ (common M T X).card) : B.card ≤ t*t*4 := by
  classical
  let I := contacts M T
  have e : (I ×ˢ I).card ≤ t*t := by rw [card_product]; exact Nat.mul_le_mul ht ht
  apply le_trans _ (Nat.mul_le_mul_right 4 e)
  let G (z : Finset α × Finset α) (X : Finset α) :=
    z.1 ≠ z.2 ∧ Touch z.1 X ∧ Touch z.2 X
  apply count_via B (I ×ˢ I) G 4
  · intro X hX
    obtain ⟨C,hC,D,hD,ne⟩ := one_lt_card.mp (many X hX)
    obtain ⟨c,tc⟩ := mem_inter.mp hC
    obtain ⟨d,td⟩ := mem_inter.mp hD
    exact ⟨(C,D),mem_product.mpr ⟨c,d⟩,ne,(in_contact.mp tc).2,(in_contact.mp td).2⟩
  · rintro ⟨C,D⟩ hz
    obtain ⟨u,v⟩ := mem_product.mp hz
    have hc : C ∈ M := contact_sub _ _ u
    have hd : D ∈ M := contact_sub _ _ v
    by_cases ne : C = D
    · simp [G,ne]
    apply two_common (hf C hc) (hf D hd) (fun h => ne (hp C hc D hd h))
    · exact fun X hX => hb X (mem_filter.mp hX).1
    · exact fun X hX => (mem_filter.mp hX).2.2

theorem external_bound (hf : Uniform (r+1) M) (hb : Uniform (r+1) B)
    (hT : T.card = r+1) (ht : (contacts M T).card ≤ t)
    (one : ∀ X ∈ B, X ≠ T ∧ (common M T X).Nonempty ∧ Touch T X ∧
        ∀ A ∈ basePart r M T, ¬ A ⊆ X) :
    B.card ≤ t*(r+1) := by
  classical
  let I := contacts M T ×ˢ T.powersetCard r
  let G (z : Finset α × Finset α) (X : Finset α) :=
    ¬ z.2 ⊆ z.1 ∧ Touch z.1 X ∧ z.2 ⊆ X
  have h : B.card ≤ I.card * 1 := by
    apply count_via B I G 1
    · intro X hx
      obtain ⟨_,⟨C,hC⟩,tx,ext⟩ := one X hx
      obtain ⟨c,tc⟩ := mem_inter.mp hC
      obtain ⟨A,ha,s,s'⟩ := tx.common hT
      exact ⟨(C,A),mem_product.mpr ⟨c,mem_powersetCard.mpr ⟨s,ha⟩⟩,
        fun h => ext A (mem_basePart.mpr ⟨s,ha,mem_base.mpr
          ⟨C,contact_sub _ _ c,h,ha⟩⟩) s',(in_contact.mp tc).2,s'⟩
    · rintro ⟨C,A⟩ hz
      obtain ⟨u,v⟩ := mem_product.mp hz
      obtain ⟨hc,tc⟩ := in_contact.mp u
      obtain ⟨sub,ha⟩ := mem_powersetCard.mp v
      by_cases ext : A ⊆ C
      · simp [G,ext]
      exact one_external (hf _ hc) hT ha sub ext tc (fun x hx => hb x (mem_filter.mp hx).1)
        (fun x hx => ⟨(one x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2.2⟩)
  rw [mul_one,show I.card = _ from card_product _ _,face_count hT] at h
  exact h.trans (Nat.mul_le_mul_right _ ht)

end SuperSauer
