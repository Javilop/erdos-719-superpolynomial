import Coins

/- Lemma 3. Use a single product space for the centre and bridge coins. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α]

def coins (M : Finset α) (s : ℝ) (p : α → ℝ) (i : α) : ℝ :=
  if i ∈ M then s else p i

def selected (B : Finset α) (N : α → Finset α) (T : Finset α) :=
  B.filter (fun b => insert b (N b) ⊆ T)

variable {M B : Finset α} {s : ℝ} {p : α → ℝ} {N : α → Finset α}

theorem coins_const (s : ℝ) (p : α → ℝ) {U : Finset α} (hu : U ⊆ M) :
    (∏ i ∈ U, coins M s p i) = s ^ U.card := by
  rw [prod_congr rfl (g:=fun _ => s) (fun i hi => by simp [coins, hu hi]), prod_const]

theorem mean_centres (B M : Finset α) (s : ℝ) (p : α → ℝ) :
    (∑ T ∈ (M ∪ B).powerset, mass (coins M s p) (M ∪ B) T * ((M ∩ T).card : ℝ)) =
      s * M.card := by
  let w := mass (coins M s p) (M ∪ B)
  calc
    _ = ∑ T ∈ (M ∪ B).powerset, ∑ i ∈ M,
        w T * (if ({i} : Finset α) ⊆ T then 1 else 0) := by
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, sum_boole]
      have h : M.filter (fun i => ({i} : Finset α) ⊆ T) = M ∩ T := by ext; simp
      rw [h]
    _ = ∑ _ ∈ M, s := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [cylinder _ (singleton_subset_iff.mpr (mem_union_left B hi))]
      simp [coins,hi]
    _ = _ := by simp [mul_comm]

theorem mean_hit (s : ℝ) (p : α → ℝ) (out : ∀ b ∈ B, b ∉ M)
    (sub : ∀ b ∈ B, N b ⊆ M) {b : α} (hb : b ∈ B) :
    (∑ T ∈ (M ∪ B).powerset, mass (coins M s p) (M ∪ B) T *
      (if b ∈ selected B N T then 1 else 0)) = s ^ (N b).card * p b := by
  have hn := out b hb
  have ht := sub b hb
  have hx : insert b (N b) ⊆ M ∪ B :=
    insert_subset (mem_union_right _ hb) (ht.trans subset_union_left)
  simpa only [selected,mem_filter,hb,true_and,prod_insert
    (show b ∉ N b from fun h => hn (ht h)),coins_const s p ht,
    show coins M s p b = p b by simp [coins,hn],mul_comm] using
      cylinder (coins M s p) hx

theorem mean_pair (s : ℝ) (p : α → ℝ) (out : ∀ b ∈ B, b ∉ M)
    (sub : ∀ b ∈ B, N b ⊆ M) {b c : α} (hb : b ∈ B) (hc : c ∈ B) (ne : b ≠ c) :
    (∑ T ∈ (M ∪ B).powerset, mass (coins M s p) (M ∪ B) T *
      (if b ∈ selected B N T ∧ c ∈ selected B N T then 1 else 0)) =
      (s ^ (N b).card * p b) * (s ^ (N c \ N b).card * p c) := by
  have hn := out b hb
  have hn' := out c hc
  have hu := union_subset (sub b hb) (sub c hc)
  let A := insert b (insert c (N b ∪ N c))
  have hk : A ⊆ M ∪ B :=
    insert_subset (mem_union_right _ hb) (insert_subset (mem_union_right _ hc)
      (hu.trans subset_union_left))
  have he (T : Finset α) : (b ∈ selected B N T ∧ c ∈ selected B N T) ↔ A ⊆ T := by
    simp only [selected, mem_filter,hb,hc,true_and,A,insert_subset_iff,union_subset_iff]
    tauto
  have hbn : b ∉ insert c (N b ∪ N c) := by
    simp only [mem_insert, ne, false_or]
    exact fun h => hn (hu h)
  have hcn : c ∉ N b ∪ N c := fun h => hn' (hu h)
  simp_rw [he]
  rw [cylinder _ hk,prod_insert hbn,prod_insert hcn,coins_const s p hu,
    show coins M s p b = p b by simp [coins,hn],
    show coins M s p c = p c by simp [coins,hn']]
  have eq : (N b ∪ N c).card = (N b).card + (N c \ N b).card := by
    have hcui := card_union_add_card_inter (N b) (N c)
    have := card_sdiff_add_card_inter (N c) (N b)
    rw [inter_comm (N c)] at this
    omega
  rw [eq,pow_add]
  ring

end SuperSauer
