import Selection
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- A finite product space and exact upper-cylinder probabilities.
This construction works for unequal probabilities including 0 and 1. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def mass (p : α → ℝ) (s t : Finset α) :=
  (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)

theorem mass_pos {p : α → ℝ} {s t : Finset α}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (ht : t ⊆ s) :
    0 ≤ mass p s t :=
  mul_nonneg (prod_nonneg fun i hi => (hp i (ht hi)).1)
    (prod_nonneg fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2)

theorem cylinder (p : α → ℝ) {s u : Finset α} (hu : u ⊆ s) :
    (∑ t ∈ s.powerset, mass p s t * (if u ⊆ t then 1 else 0)) = ∏ i ∈ u, p i := by
  let g (i : α) := if i ∈ u then (0:ℝ) else 1 - p i
  calc
    _ = ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, g i := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h : u ⊆ t
      · rw [if_pos h, mul_one]
        exact congrArg ((∏ i ∈ t, p i) * ·) (prod_congr rfl fun i hi =>
          (if_neg (fun hiu => (mem_sdiff.mp hi).2 (h hiu)) : g i = 1 - p i).symm)
      · obtain ⟨i,hi,hit⟩ := not_subset.mp h
        rw [if_neg h, mul_zero, prod_eq_zero (mem_sdiff.mpr ⟨hu hi,hit⟩)
          (show g i = 0 by simp [g,hi]), mul_zero]
    _ = ∏ i ∈ s, (p i + g i) := (prod_add p g s).symm
    _ = ∏ i ∈ s, if i ∈ u then p i else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ u <;> simp [g,h]
    _ = _ := by
      rw [← prod_filter, show s.filter (· ∈ u) = u by
        ext i; exact mem_filter.trans (and_iff_right_of_imp fun hi => hu hi)]

theorem total_mass (p : α → ℝ) (s : Finset α) :
    (∑ t ∈ s.powerset, mass p s t) = 1 := by
  simpa using cylinder p (empty_subset s)

theorem cylinder_const (p : ℝ) {s u : Finset α} (hu : u ⊆ s) :
    (∑ t ∈ s.powerset, mass (fun _ => p) s t * (if u ⊆ t then 1 else 0)) =
      p ^ u.card := by
  rw [cylinder _ hu, prod_const]

theorem mean_card (p : ℝ) (s : Finset α) :
    (∑ t ∈ s.powerset, mass (fun _ => p) s t * (t.card : ℝ)) = p * s.card := by
  calc
    _ = ∑ t ∈ s.powerset, ∑ i ∈ s, mass (fun _ => p) s t *
        (if ({i} : Finset α) ⊆ t then 1 else 0) := by
      refine sum_congr rfl fun t ht => ?_
      rw [← mul_sum, sum_boole]
      congr 3
      ext i
      simpa only [mem_filter,singleton_subset_iff] using
        (and_iff_right_of_imp (fun h => (mem_powerset.mp ht) h) : i ∈ s ∧ i ∈ t ↔ i ∈ t).symm
    _ = _ := by
      rw [sum_comm]
      rw [sum_congr rfl (fun i hi => cylinder_const p (singleton_subset_iff.mpr hi))]
      simp [mul_comm]

end SuperSauer
