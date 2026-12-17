import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- The last step of Lemma 3. All sums are over finite sets. A row is one
outcome. Its mass is its probability. A column is one candidate bridge.
The joint selection bounds are expressed without conditional division. -/
set_option autoImplicit false
open Finset
namespace SuperSauer

theorem isolation {O B : Type*} [DecidableEq B] (rows : Finset O) (cols : Finset B)
    (mass : O → ℝ) (size : O → ℝ) (hit : O → Finset B) (nb : B → Finset B)
    (hm : ∀ o ∈ rows, 0 ≤ mass o)
    (sub : ∀ o ∈ rows, hit o ⊆ cols)
    (balance : (∑ o ∈ rows, mass o * ((hit o).card : ℝ)) = 2 * ∑ o ∈ rows, mass o * size o)
    (pos : 0 < ∑ o ∈ rows, mass o * size o)
    (joint : ∀ b ∈ cols, 16 * (∑ o ∈ rows, mass o *
        (if b ∈ hit o then (((hit o ∩ nb b).card : ℝ)) else 0)) ≤
        7 * (∑ o ∈ rows, mass o * (if b ∈ hit o then (1:ℝ) else 0))) :
    ∃ o ∈ rows, size o < (((hit o).filter (fun b => hit o ∩ nb b = ∅)).card : ℝ) := by
  classical
  by_contra denial
  have hb : ∀ o ∈ rows, (((hit o).filter (fun b => hit o ∩ nb b = ∅)).card : ℝ) ≤ size o :=
    fun o h => le_of_not_gt fun t => denial ⟨o,h,t⟩
  let c (o : O) (b : B) : ℝ := if b ∈ hit o then ((hit o ∩ nb b).card : ℝ) else 0
  let a (o : O) (b : B) : ℝ := if b ∈ hit o then 1 else 0
  have rowA (o : O) (ho : o ∈ rows) : (∑ b ∈ cols, a o b) = ((hit o).card : ℝ) := by
    simp only [a, ← sum_filter]
    rw [show cols.filter (fun b => b ∈ hit o) = hit o by
          ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => sub o ho h)]
    simp
  have rowC (o : O) (ho : o ∈ rows) :
      ((hit o).card : ℝ) ≤ size o + ∑ b ∈ cols, c o b := by
    have le : (∑ b ∈ hit o, (1:ℝ)) ≤
        ∑ b ∈ hit o, ((if hit o ∩ nb b = ∅ then (1:ℝ) else 0) + c o b) := by
      apply sum_le_sum
      intro b h
      simp only [c,if_pos h]
      by_cases he : hit o ∩ nb b = ∅
      · simp [he]
      · rw [if_neg he,zero_add]
        exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    have hc : ∑ b ∈ cols, c o b = ∑ b ∈ hit o, c o b :=
      (sum_subset (sub o ho) (fun b _ h => by simp [c,h])).symm
    rw [sum_add_distrib, ← sum_filter] at le
    simp at le
    rw [hc]
    exact le.trans (add_le_add_left (hb o ho) _)
  have glob : 16 * (∑ b ∈ cols, ∑ o ∈ rows, mass o * c o b) ≤
      7 * (∑ b ∈ cols, ∑ o ∈ rows, mass o * a o b) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum joint
  rw [sum_comm (s:=cols) (t:=rows), sum_comm (s:=cols) (t:=rows)] at glob
  simp only [← mul_sum] at glob
  have ga := sum_congr (s₁:=rows) (s₂:=rows) rfl (fun o ho =>
    congrArg (fun z => mass o * z) (rowA o ho))
  rw [ga,balance] at glob
  have g : (∑ o ∈ rows, mass o * ((hit o).card : ℝ)) ≤
      ∑ o ∈ rows, (mass o * size o + mass o * ∑ b ∈ cols, c o b) := by
    refine sum_le_sum fun o ho => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (rowC o ho) (hm o ho)
  rw [sum_add_distrib,balance] at g
  linarith

end SuperSauer
