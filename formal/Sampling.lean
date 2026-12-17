import Experiment

set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α]

/-- A two-stage random experiment stated as a deterministic extraction lemma.
The column b needs all of N b, plus its own private coin. -/
theorem extract_set (M B : Finset α) (N D : α → Finset α) (s : ℝ) (p : α → ℝ)
    (out : ∀ b ∈ B, b ∉ M) (sub : ∀ b ∈ B, N b ⊆ M)
    (hd : ∀ b ∈ B, D b ⊆ B.erase b)
    (hm : 0 < M.card) (hs : 0 < s) (hs' : s ≤ 1) (hp : ∀ b ∈ B, p b ∈ Set.Icc (0:ℝ) 1)
    (normal : (∑ b ∈ B, s ^ (N b).card * p b) = 2 * (s * M.card))
    (bounds : ∀ b ∈ B, 16 * (∑ c ∈ D b, s ^ (N c \ N b).card * p c) ≤ 7) :
    ∃ S ⊆ M, ∃ A ⊆ B, S.card < A.card ∧ (∀ b ∈ A, N b ⊆ S) ∧
        ∀ b ∈ A, ∀ c ∈ A, c ∉ D b := by
  let R := (M ∪ B).powerset
  let w := mass (coins M s p) (M ∪ B)
  let H := selected B N
  have hw : ∀ T ∈ R, 0 ≤ w T := by
    refine fun T h => mass_pos ?_ (mem_powerset.mp h)
    intro i hi
    by_cases h : i ∈ M
    · simpa only [coins, if_pos h] using (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.le,hs'⟩)
    · rw [coins, if_neg h]
      exact hp i ((mem_union.mp hi).resolve_left h)
  have hc : ∀ T, H T ⊆ B := fun T => filter_subset _ _
  have E : (∑ T ∈ R, w T * ((H T).card : ℝ)) = 2 * (s * M.card) := by
    rw [← normal]
    calc
      _ = ∑ T ∈ R, ∑ b ∈ B, w T * (if b ∈ H T then 1 else 0) := by
        refine sum_congr rfl fun T _ => ?_
        rw [← mul_sum, sum_boole, show B.filter (· ∈ H T) = H T by
          ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => hc T h)]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl (fun b hb => mean_hit s p out sub hb)
  have J (b : α) (hb : b ∈ B) :
      16 * (∑ T ∈ R, w T * (if b ∈ H T then ((H T ∩ D b).card : ℝ) else 0)) ≤
      7 * (∑ T ∈ R, w T * (if b ∈ H T then (1:ℝ) else 0)) := by
    let P (c : α) (T : Finset α) : ℝ := if b ∈ H T ∧ c ∈ H T then 1 else 0
    have rev (T : Finset α) :
        (if b ∈ H T then ((H T ∩ D b).card : ℝ) else 0) = ∑ c ∈ D b, P c T := by
      by_cases h : b ∈ H T
      · simp only [P,h,true_and,if_true,sum_boole]
        rw [show (D b).filter (· ∈ H T) = H T ∩ D b by ext; simp [and_comm]]
      · simp [P,h]
    have gt : (∑ T ∈ R, w T * (if b ∈ H T then ((H T ∩ D b).card : ℝ) else 0)) =
        (s ^ (N b).card * p b) * ∑ c ∈ D b, s ^ (N c \ N b).card * p c := by
      simp_rw [rev, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨ne,mem⟩ := mem_erase.mp (hd b hb hc)
      exact mean_pair s p out sub hb mem (Ne.symm ne)
    have single : (∑ T ∈ R, w T * (if b ∈ H T then (1:ℝ) else 0)) =
        s ^ (N b).card * p b := mean_hit s p out sub hb
    rw [gt,single,mul_left_comm,mul_comm (7:ℝ)]
    exact mul_le_mul_of_nonneg_left (bounds b hb)
      (mul_nonneg (pow_nonneg hs.le _) (hp b hb).1)
  have ep : (∑ T ∈ R, w T * ((M ∩ T).card : ℝ)) = s * M.card := mean_centres B M s p
  obtain ⟨T,_,ht⟩ := isolation R B w (fun T => ((M ∩ T).card : ℝ)) H D hw (fun T _ => hc T)
    (E.trans (congrArg (2 * ·) ep.symm)) (ep.symm ▸ (by positivity : 0 < s * (M.card : ℝ))) J
  refine ⟨M ∩ T, inter_subset_left, (H T).filter (fun b => H T ∩ D b = ∅), (filter_subset _ (H T)).trans (hc T), ?_, ?_, ?_⟩
  · exact_mod_cast ht
  · intro b hb
    have h := mem_filter.mp (mem_filter.mp hb).1
    exact subset_inter (sub b h.1) (insert_subset_iff.mp h.2).2
  · intro b hb c hc hc'
    have h := mem_inter.mpr ⟨(mem_filter.mp hc).1,hc'⟩
    rw [(mem_filter.mp hb).2] at h
    exact notMem_empty _ h

end SuperSauer
