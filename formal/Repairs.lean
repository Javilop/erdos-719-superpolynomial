import Faces

/- Pairing private neighbours to repair deleted faces. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

theorem pair_cover (hB : Uniform (r+1) B)
    (ht : ∀ X ∈ B, ∀ Y ∈ B, Touch X Y) :
    ∃ K : Family α, Uniform r K ∧ Covers B K ∧ 2*K.card ≤ B.card + 1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : X.card ≤ 1
    · by_cases emp : X = ∅
      · exact ⟨∅,by simp [Uniform],by simp [Covers,emp],by simp⟩
      obtain ⟨U,hu⟩ := nonempty_iff_ne_empty.mpr emp
      obtain ⟨A,ha,s,_⟩ := (self_touch U).common (hB U hu)
      refine ⟨{A},by simpa [Uniform] using ha,?_,?_⟩
      · intro V hv
        rw [card_le_one.mp small V hv U hu]
        exact ⟨A,by simp,s⟩
      · have := card_pos.mpr (show X.Nonempty from ⟨U,hu⟩)
        rw [card_singleton]; omega
    obtain ⟨U,hu,V,hv,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
    obtain ⟨A,ha,s,u⟩ := (ht U hu V hv).common (hB U hu)
    let Y := (X.erase U).erase V
    have vy := mem_erase.mpr ⟨Ne.symm ne,hv⟩
    have sy : Y ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
    have lt : Y ⊂ X := ⟨sy,fun h => notMem_erase V (X.erase U) (h hv)⟩
    obtain ⟨K,hK,cv,sz⟩ := ih Y lt (fun _ hx => hB _ (sy hx))
      (fun _ hx _ hy => ht _ (sy hx) _ (sy hy))
    refine ⟨insert A K,?_,?_,?_⟩
    · intro E he
      rcases mem_insert.mp he with h|h
      · rwa [h]
      · exact hK E h
    · intro E he
      by_cases h : E = U
      · exact ⟨A,mem_insert_self _ _,h.symm ▸ s⟩
      by_cases h' : E = V
      · exact ⟨A,mem_insert_self _ _,h'.symm ▸ u⟩
      obtain ⟨F,hF,sub⟩ := cv E (mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,he⟩⟩)
      exact ⟨F,mem_insert_of_mem hF,sub⟩
    · have hsize : Y.card = X.card-1-1 := by
        rw [show Y = _ from rfl,card_erase_of_mem vy,card_erase_of_mem hu]
      have := card_insert_le A K
      omega

def pending (F M : Family α) (U : Finset α) (K : Family α) : Family α := by
  classical
  exact F.filter fun X => Private M F U X ∧ ¬Pays K X

theorem mem_pending {K : Family α} :
    T ∈ pending F M U K ↔ Private M F U T ∧ ¬Pays K T := by
  classical
  exact mem_filter.trans (and_iff_right_of_imp fun h => h.1.mem)

theorem private_count (maxi : MaximalSize F M) (hf : Uniform (r+1) F)
    (hu : U ∈ M) (large : 2 ≤ (marks M F U).card) (Z : Family α) :
    (pending F M U (base r M \ Z)).card ≤ (U.powersetCard r ∩ Z).card := by
  have hc := hf U (maxi.1 hu)
  apply card_le_card_of_injOn (fun X => U ∩ X)
  · intro X hx
    obtain ⟨p,hp⟩ := mem_pending.mp hx
    have sz := own_face hc (hf X p.mem) (fun h => p.out (h ▸ hu)) p.hit
    refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,sz⟩,?_⟩
    by_contra hn
    exact hp ⟨U ∩ X,mem_sdiff.mpr ⟨mem_base.mpr ⟨U,hu,inter_subset_left,sz⟩,hn⟩,
      inter_subset_right⟩
  · intro X hx Y hy he
    have p := (mem_pending.mp hx).1
    have p' := (mem_pending.mp hy).1
    obtain ⟨x,hxU,nx⟩ := vanish (hc.trans (hf X p.mem).symm) (fun h => p.out (h ▸ hu))
    apply p.unique maxi hu p' hf large hxU nx
    intro hy
    change U ∩ X = U ∩ Y at he
    have hy' := mem_inter.mpr ⟨hxU,hy⟩
    rw [← he] at hy'
    exact nx (mem_inter.mp hy').2

theorem repair_one (maxi : MaximalSize F M) (hf : Uniform (r+1) F)
    (hu : U ∈ M) (Z : Family α) :
    ∃ C : Family α, Uniform r C ∧ Covers (insert U (pending F M U (base r M \ Z))) C ∧
      2*C.card ≤ 2 + (U.powersetCard r ∩ Z).card := by
  let X := pending F M U (base r M \ Z)
  have hc := hf U (maxi.1 hu)
  by_cases large : 2 ≤ (marks M F U).card
  · have size : Uniform (r+1) (insert U X) := by
      intro A ha
      rcases mem_insert.mp ha with h|h
      · rwa [h]
      · exact hf A (mem_pending.mp h).1.mem
    have close : ∀ A ∈ insert U X, ∀ B ∈ insert U X, Touch A B := by
      intro A ha B hb
      rcases mem_insert.mp ha with a|a <;> rcases mem_insert.mp hb with b|b
      · rw [a,b];exact self_touch _
      · rw [a];exact (mem_pending.mp b).1.hit
      · rw [b];exact (mem_pending.mp a).1.hit.symm
      · exact (mem_pending.mp a).1.meet maxi hu (mem_pending.mp b).1
    obtain ⟨C,c,cv,sz⟩ := pair_cover size close
    have d : X.card ≤ (U.powersetCard r ∩ Z).card := private_count maxi hf hu large Z
    exact ⟨C,c,cv,by have := card_insert_le U X;omega⟩
  have small : (marks M F U).card ≤ 1 := by omega
  have key : ∃ x ∈ U, ∀ y ∈ marks M F U, y = x := by
    by_cases em : (marks M F U).Nonempty
    · obtain ⟨x,hx⟩ := em
      exact ⟨x,mark_sub hx,fun y hy => card_le_one.mp small y hy x hx⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨x,hx,fun y hy => (em ⟨y,hy⟩).elim⟩
  obtain ⟨x,hx,unique⟩ := key
  refine ⟨{U.erase x},?_,?_,by rw [card_singleton];omega⟩
  · simp [Uniform,card_erase_of_mem hx,hc]
  · intro A ha
    refine ⟨U.erase x,by simp,?_⟩
    rcases mem_insert.mp ha with h|h
    · rw [h];exact erase_subset _ _
    have p := (mem_pending.mp h).1
    obtain ⟨y,hy,ny⟩ := vanish (hc.trans (hf A p.mem).symm) (fun h => p.out (h ▸ hu))
    rw [← unique y (marked.mpr ⟨hy,A,p,ny⟩)]
    exact p.hit.side hy ny

end SuperSauer
