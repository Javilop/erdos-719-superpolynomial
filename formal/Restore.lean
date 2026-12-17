import Repairs

set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

theorem private_bill (maxi : MaximalSize F M) (hf : Uniform (r+1) F)
    (Z : Family α) :
    ∃ C : Family α, Uniform r C ∧ 2*C.card ≤ 2*M.card + Z.card ∧
      ∀ U ∈ M, Covers (insert U (pending F M U (base r M \ Z))) C := by
  classical
  have h (U) (hu : U ∈ M) := repair_one maxi hf hu Z
  choose! K sz cv pay using h
  let G (U : Finset α) := U.powersetCard r ∩ Z
  have hp := base_disjoint (M:=M) (fun _ hu => hf _ (maxi.1 hu)) maxi.2.1
  have dis : (M : Set (Finset α)).PairwiseDisjoint G := by
    intro U hu V hv ne
    exact (hp hu hv ne).mono inter_subset_left inter_subset_left
  have sub : M.biUnion G ⊆ Z := by
    intro A ha
    obtain ⟨U,_,hm⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp hm).2
  refine ⟨M.biUnion K,?_,?_,?_⟩
  · intro A ha
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp ha
    exact sz U hu A h
  · have eq := card_le_card sub
    rw [card_biUnion dis] at eq
    calc
      _ ≤ 2 * ∑ U ∈ M, (K U).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ U ∈ M, 2 * (K U).card := mul_sum _ _ _
      _ ≤ ∑ U ∈ M, (2 + (G U).card) := sum_le_sum pay
      _ = 2*M.card + ∑ U ∈ M, (G U).card := by rw [sum_add_distrib];simp [mul_comm]
      _ ≤ _ := Nat.add_le_add_left eq _
  · intro U hu X hx
    obtain ⟨A,ha,s⟩ := cv U hu X hx
    exact ⟨A,mem_biUnion.mpr ⟨U,hu,ha⟩,s⟩

theorem single_bill (hf : Uniform (r+1) B) :
    ∃ C : Family α, Uniform r C ∧ C.card ≤ B.card ∧ Covers B C := by
  classical
  have e : ∀ X ∈ B, ∃ E : Finset α, E.card = r ∧ E ⊆ X := by
    intro X hx
    obtain ⟨E,he,h,_⟩ := (self_touch X).common (hf X hx)
    exact ⟨E,he,h⟩
  choose! f sz cv using e
  refine ⟨B.image f,?_,card_image_le,fun X hx => ⟨f X,mem_image_of_mem f hx,cv X hx⟩⟩
  intro E he
  obtain ⟨X,hx,rfl⟩ := mem_image.mp he
  exact sz X hx

theorem union_uniform {C D : Family α} (hc : Uniform r C) (hd : Uniform r D) :
    Uniform r (C ∪ D) :=
  fun X hX => (mem_union.mp hX).elim (hc X) (hd X)

def missed (r : ℕ) (M B Z : Family α) :=
  B.filter (fun X => basePart r M X ⊆ Z)

theorem repair_extra {Z : Family α} (hf : Uniform (r+1) B) :
    ∃ C : Family α, Uniform r C ∧ C.card ≤ (missed r M B Z).card ∧
      Covers B ((base r M \ Z) ∪ C) := by
  obtain ⟨C,hc,size,cv⟩ := single_bill (B:=missed r M B Z)
    (fun X hx => hf X (mem_filter.mp hx).1)
  refine ⟨C,hc,size,?_⟩
  intro X hx
  by_cases h : basePart r M X ⊆ Z
  · obtain ⟨A,ha,s⟩ := cv X (mem_filter.mpr ⟨hx,h⟩)
    exact ⟨A,mem_union_right _ ha,s⟩
  obtain ⟨A,ha,hn⟩ := not_subset.mp h
  obtain ⟨s,_,b⟩ := mem_basePart.mp ha
  exact ⟨A,mem_union_left _ (mem_sdiff.mpr ⟨b,hn⟩),s⟩

end SuperSauer
