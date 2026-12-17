import Faces

/- The two small incidence bounds used to control shared contacts. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

theorem difference_bound {X Y Z : Finset α} (hy : Touch X Y) (hz : Touch Y Z) :
    (X \ Z).card ≤ 2 := by
  have sub : X \ Z ⊆ X \ Y ∪ (Y \ Z) := by
    intro x h
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h
    by_cases h : x ∈ Y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hy.1 hz.1))

theorem miss_diff (hc : C.card = D.card) (hne : ¬Touch C D) (hd : Touch D T) :
    ∃ x ∈ C \ D, x ∉ T := by
  by_contra! h
  have sub : C \ D ⊆ T \ D := fun x hx => mem_sdiff.mpr ⟨h x hx,(mem_sdiff.mp hx).2⟩
  have hh := (card_le_card sub).trans hd.2
  exact hne ⟨hh,by rw [← card_sdiff_comm hc]; exact hh⟩

theorem two_common (hC : C.card = r+1) (hD : D.card = r+1)
    (hne : ¬Touch C D) (hB : Uniform (r+1) B)
    (hb : ∀ T ∈ B, Touch C T ∧ Touch D T) : B.card ≤ 4 := by
  by_cases z : B = ∅
  · simp [z]
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr z
  have hc := (hb _ ht).1
  have hd := (hb _ ht).2
  have lc := difference_bound hc hd.symm
  have ld := difference_bound hd hc.symm
  let src := (C \ D) ×ˢ (D \ C)
  let f (z : α × α) := C.erase z.1 ∪ D.erase z.2
  have sub : B ⊆ src.image f := by
    intro X hx
    obtain ⟨c,d⟩ := hb _ hx
    obtain ⟨x,hx',nx⟩ := miss_diff (hC.trans hD.symm) hne d
    obtain ⟨y,hy',ny⟩ := miss_diff (hD.trans hC.symm) (fun h => hne h.symm) c
    refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx',hy'⟩,?_⟩
    have xc := (mem_sdiff.mp hx').1
    have yd := (mem_sdiff.mp hy').1
    have cx := c.side xc nx
    have dy := d.side yd ny
    have cs : (C.erase x).card = r := by rw [card_erase_of_mem xc,hC,Nat.add_sub_cancel]
    have ds : (D.erase y).card = r := by rw [card_erase_of_mem yd,hD,Nat.add_sub_cancel]
    have q : ¬ D.erase y ⊆ C.erase x :=
      fun h => hne (touching_face (hC.trans hD.symm) (by omega)
        (h.trans (erase_subset _ _)) (erase_subset _ _))
    apply eq_of_subset_of_card_le (union_subset cx dy)
    have lt : (C.erase x).card < (C.erase x ∪ D.erase y).card :=
      card_lt_card ⟨subset_union_left,fun h => q (subset_union_right.trans h)⟩
    rw [hB _ hx]; omega
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [show src.card = (C \ D).card * (D \ C).card from card_product _ _]
  exact Nat.mul_le_mul lc ld

theorem ext_repr (_hc : C.card = r+1) (ht : T.card = r+1)
    (ha : A.card = r) (sub : A ⊆ T) (ext : ¬ A ⊆ C) (h : Touch C T) :
    T ∈ (C \ A).image (fun x => insert x A) := by
  obtain ⟨u,hu,nu⟩ := not_subset.mp ext
  have hn : ¬ T ⊆ A := fun s => by have := card_le_card s; omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp hn
  have xc : x ∈ C := h.symm.keep (sub hu) nu hx (fun e => nx (e ▸ hu))
  refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨xc,nx⟩,eq_of_subset_of_card_le
    (insert_subset hx sub) ?_⟩
  rw [card_insert_of_notMem nx,ha,ht]

theorem one_external (hc : C.card = r+1) (ht : T.card = r+1)
    (ha : A.card = r) (sub : A ⊆ T) (ext : ¬ A ⊆ C) (h : Touch C T)
    (hB : Uniform (r+1) B) (hb : ∀ X ∈ B, X ≠ T ∧ Touch C X ∧ A ⊆ X) :
    B.card ≤ 1 := by
  let src := (C \ A).image (fun x => insert x A)
  have st : T ∈ src := ext_repr hc ht ha sub ext h
  have s : B ⊆ src.erase T := by
    intro X hx
    obtain ⟨ne,ct,ax⟩ := hb X hx
    exact mem_erase.mpr ⟨ne,ext_repr hc (hB X hx) ha ax ext ct⟩
  have hd : (T \ A).card = 1 := by rw [card_sdiff_of_subset sub,ht,ha]; omega
  have z : C \ A ⊆ C \ T ∪ (T \ A) := by
    intro x hx
    by_cases h : x ∈ T
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have n : src.card ≤ 2 := card_image_le.trans
    ((card_le_card z).trans ((card_union_le _ _).trans (by have := h.1; omega)))
  apply (card_le_card s).trans
  rw [card_erase_of_mem st]; omega

end SuperSauer
