import Contacts
import Mathlib.Data.Finset.Prod

set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

def base (r : ℕ) (M : Family α) := M.biUnion (fun U => U.powersetCard r)
def basePart (r : ℕ) (M : Family α) (T : Finset α) :=
  T.powersetCard r ∩ base r M

theorem mem_base : A ∈ base r M ↔ ∃ U ∈ M, A ⊆ U ∧ A.card = r := by
  simp only [base,mem_biUnion,mem_powersetCard]

omit [DecidableEq α] in
theorem face_count (h : U.card = r+1) : (U.powersetCard r).card = r+1 := by
  rw [card_powersetCard,h, Nat.choose_succ_self_right]

theorem distinct_faces (hU : U.card = r+1) (hV : V.card = r+1) (hne : U ≠ V)
    (hu : A ⊆ U) (hv : A ⊆ V) (ha : A.card = r) : A = U ∩ V := by
  have hn : (U ∩ V).card < U.card := by
    by_contra! h
    have e := eq_of_subset_of_card_le inter_subset_left h
    exact hne (eq_of_subset_of_card_le (e ▸ inter_subset_right) (by omega))
  exact eq_of_subset_of_card_le (subset_inter hu hv) (by omega)

theorem own_face (hU : U.card = r+1) (hV : V.card = r+1) (hne : U ≠ V)
    (ht : Touch U V) : (U ∩ V).card = r := by
  obtain ⟨A,ha,hu,hv⟩ := ht.common hU
  rw [← distinct_faces hU hV hne hu hv ha,ha]

theorem base_disjoint (hf : Uniform (r+1) M) (hp : Packed M) :
    (M : Set (Finset α)).PairwiseDisjoint (fun U => U.powersetCard r) := by
  intro U hu V hv ne
  refine disjoint_left.mpr fun A hU hV => ?_
  have h := mem_powersetCard.mp hU
  have g := mem_powersetCard.mp hV
  exact ne (hp U hu V hv (touching_face ((hf U hu).trans (hf V hv).symm)
    (by rw [hf U hu,h.2]) h.1 g.1))

theorem base_size (hf : Uniform (r+1) M) (hp : Packed M) :
    (base r M).card = (r+1)*M.card := by
  rw [base,card_biUnion (base_disjoint hf hp)]
  rw [sum_congr rfl (fun U hu => face_count (hf U hu))]
  simp [mul_comm]

theorem contact_sub (M : Family α) (T : Finset α) : contacts M T ⊆ M :=
  fun _ h => (in_contact.mp h).1

theorem mem_basePart : A ∈ basePart r M T ↔ A ⊆ T ∧ A.card = r ∧ A ∈ base r M := by
  simp [basePart,and_assoc]

theorem basePart_size (hf : Uniform (r+1) M) (hp : Packed M) (ht : T.card = r+1)
    (hn : T ∉ M) : (basePart r M T).card = (contacts M T).card := by
  have aux (U : Finset α) (hu : U ∈ contacts M T) : (U ∩ T).card = r := by
    obtain ⟨hm,hc⟩ := in_contact.mp hu
    exact own_face (hf U hm) ht (fun h => hn (h ▸ hm)) hc
  have e : basePart r M T = (contacts M T).image (fun U => U ∩ T) := by
    ext A
    constructor
    · intro h
      obtain ⟨hT,ha,hA⟩ := mem_basePart.mp h
      obtain ⟨U,hu,hU,_⟩ := mem_base.mp hA
      have c := hf U hu
      exact mem_image.mpr ⟨U,in_contact.mpr ⟨hu,touching_face (c.trans ht.symm)
        (by omega) hU hT⟩, (distinct_faces c ht (fun h => hn (h ▸ hu)) hU hT ha).symm⟩
    · intro h
      obtain ⟨U,hu,rfl⟩ := mem_image.mp h
      exact mem_basePart.mpr ⟨inter_subset_right,aux U hu,
        mem_base.mpr ⟨U,contact_sub _ _ hu,inter_subset_left,aux U hu⟩⟩
  rw [e]
  apply card_image_of_injOn
  intro U hu V hv he
  have mu : U ∈ M := contact_sub _ _ hu
  have mv : V ∈ M := contact_sub _ _ hv
  apply hp _ mu _ mv
  apply touching_face ((hf _ mu).trans (hf _ mv).symm)
    (show (U ∩ T).card + 1 = U.card by rw [aux _ hu,hf _ mu]) inter_subset_left
  change U ∩ T = V ∩ T at he
  rw [he]; exact inter_subset_left

end SuperSauer
