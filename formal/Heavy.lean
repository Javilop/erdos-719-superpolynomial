import Costs

/- The packing exchange and Lemma 3. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

theorem replace_bound {S I : Family α} (maximal : MaximalSize F M) (hS : S ⊆ M)
    (hI : I ⊆ F) (hp : Packed I) (hn : ∀ X ∈ I, contacts M X ⊆ S) :
    I.card ≤ S.card := by
  have clear (X) (hx : X ∈ I) (U) (hu : U ∈ M \ S) : ¬Touch U X :=
    fun ht => (mem_sdiff.mp hu).2 (hn X hx (in_contact.mpr ⟨(mem_sdiff.mp hu).1,ht⟩))
  have dis : Disjoint (M \ S) I := disjoint_left.mpr
    (fun {_} hu hx => clear _ hx _ hu (self_touch _))
  have pack : Packed (M \ S ∪ I) := by
    intro X hx Y hy ht
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact maximal.2.1 X (mem_sdiff.mp a).1 Y (mem_sdiff.mp b).1 ht
    · exact (clear Y b X a ht).elim
    · exact (clear X a Y b ht.symm).elim
    · exact hp X a Y b ht
  have le := maximal.2.2 _ (union_subset (sdiff_subset.trans maximal.1) hI) pack
  rw [card_union_of_disjoint dis] at le
  have := card_sdiff_add_card_eq_card hS
  omega

theorem Light.heavy (hB : Light r t M B) (g : Regime r t q L)
    (h : Scale q L x a s t) (maximal : MaximalSize F M) (hm : 0 < M.card) (hF : B ⊆ F)
    (hx : weight M B q = x * M.card) :
    (∃ A ∈ base r M, x/(16*t) < degree M B q A) ∨
    (∃ A : Finset α, A.card = r ∧ A ∉ base r M ∧ x*L*a/256 < degree M B q A) := by
  classical
  by_contra! hbad
  have cheap : Cheap r t q L x a M B := ⟨hbad.1,hbad.2⟩
  have cb : ∀ b ∈ B, prob M x s L a b ∈ Set.Icc (0:ℝ) 1 :=
    fun b hb => ⟨(h.coin_pos g _).le,(h.coin_cap g (hB.high b hb)).trans g.constsmall⟩
  obtain ⟨S,hS,I,hI,big,nbr,ind⟩ := extract_set M B (contacts M) (adj B)
    s (prob M x s L a) hB.outside (fun b _ => contact_sub _ _)
    (fun b _ => filter_subset _ _) hm (h.spos g) (h.sle g) cb (h.total_coins g M B hx)
    (fun b hb => hB.all_cost g h hb cheap)
  apply (not_lt_of_ge (replace_bound maximal hS (hI.trans hF) _ nbr)) big
  intro X hx Y hy ht
  by_contra ne
  exact ind X hx Y hy (mem_adj.mpr ⟨hI hy,Ne.symm ne,ht⟩)

end SuperSauer
