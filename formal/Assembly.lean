import Restore
import Peel

/- Deterministic reconstruction of the face cover from one outcome. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

variable {R P Y H Z : Family α}

theorem assemble (maxi : MaximalSize F M) (hf : Uniform (r+1) F)
    (pe : Peel r M B Y R P) (hB : B ⊆ F) (hH : H ⊆ F)
    (spread : overlap F M ⊆ B ∪ H) (hZ : Z ⊆ base r M \ R)
    (cost : ((r:ℝ)+1)*M.card + P.card - Z.card + ((M.card:ℝ) + (Z.card:ℝ)/2) +
        (missed r M Y Z).card + (missed r M H Z).card ≤ ((r:ℝ)+1-3)*M.card) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card + 3*M.card ≤ (r+1)*M.card := by
  classical
  let K := base r M \ Z
  have sm : Uniform (r+1) M := fun _ h => hf _ (maxi.1 h)
  have sk : Uniform r K := fun _ h => (mem_powersetCard.mp
    (mem_biUnion.mp (mem_sdiff.mp h).1).choose_spec.2).2
  obtain ⟨C,c,cc,cv⟩ := private_bill maxi hf Z
  obtain ⟨D,d,dc,dv⟩ := repair_extra (Z:=Z) (M:=M) (B:=Y)
    (fun X h => hf X (hB (pe.sub h)))
  obtain ⟨E,e,ec,ev⟩ := repair_extra (Z:=Z) (M:=M) (B:=H)
    (fun X h => hf X (hH h))
  let J := K ∪ P ∪ C ∪ D ∪ E
  have jk : K ⊆ J := fun _ h => mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ h)))
  have jp : P ⊆ J := fun _ h => mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_right _ h)))
  have jc : C ⊆ J := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_right _ h))
  have jd : D ⊆ J := fun _ h => mem_union_left _ (mem_union_right _ h)
  have je : E ⊆ J := subset_union_right
  have jr : R ⊆ J := fun _ h => jk (mem_sdiff.mpr
    ⟨pe.reserve h,fun hz => (mem_sdiff.mp (hZ hz)).2 h⟩)
  refine ⟨J,union_uniform (union_uniform (union_uniform (union_uniform sk pe.paid) c) d) e,?_,?_⟩
  · intro X hX
    change Pays J X
    by_cases h : X ∈ M
    · exact Pays.mono (cv X h X (mem_insert_self _ _)) jc
    by_cases pr : ∃ U ∈ M, Private M F U X
    · obtain ⟨U,hu,hp⟩ := pr
      by_cases good : Pays K X
      · exact good.mono jk
      exact Pays.mono (cv U hu X (mem_insert_of_mem (mem_pending.mpr ⟨hp,good⟩))) jc
    have ov : X ∈ overlap F M := mem_overlap.mpr
      ⟨hX,h,fun U hu hp => pr ⟨U,hu,hp⟩⟩
    rcases mem_union.mp (spread ov) with b|b
    · by_cases hv : X ∈ Y
      · exact Pays.mono (dv X hv) (union_subset jk jd)
      exact (pe.hit X b hv).mono (union_subset jr jp)
    · exact Pays.mono (ev X b) (union_subset jk je)
  · have u : J.card ≤ K.card + P.card + C.card + D.card + E.card := by
      have u₁ := card_union_le K P
      have u₂ := card_union_le (K ∪ P) C
      have u₃ := card_union_le (K ∪ P ∪ C) D
      have u₄ := card_union_le (K ∪ P ∪ C ∪ D) E
      unfold J;omega
    have k : K.card + Z.card = (r+1)*M.card :=
      (card_sdiff_add_card_eq_card (hZ.trans sdiff_subset)).trans (base_size sm maxi.2.1)
    have bound : 2*P.card + 2*(missed r M Y Z).card + 2*(missed r M H Z).card +
        8*M.card ≤ Z.card := by
      have b : 2*(P.card:ℝ) + 2*(missed r M Y Z).card + 2*(missed r M H Z).card +
          8*M.card ≤ Z.card := by linarith only [cost]
      exact_mod_cast b
    omega
end SuperSauer
