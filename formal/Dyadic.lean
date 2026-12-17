import Levels
import Peel

/- Lemma 4, including both budgets. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

theorem weight_nonneg (M B : Family α) (hq : 0 ≤ q) :
    0 ≤ weight M B q := sum_nonneg fun _ _ => wt_nonneg _ hq _

theorem weight_le (M B : Family α) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    weight M B q ≤ B.card := by
  calc
    _ ≤ ∑ _ ∈ B, (1:ℝ) := sum_le_sum (fun _ _ => pow_le_one₀ hq h1)
    _ = _ := by simp

theorem level_bill (g : Regime r t q L) {j : ℕ} (maxi : MaximalSize F M)
    (hm : 0 < M.card) (hB : Light r t M B) (hF : B ⊆ F)
    (high : weight M B q < 2^(j+1) * M.card) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧ weight M Y q < 2^j * M.card ∧
      (R.card:ℝ) ≤ 32*t*M.card ∧
      (P.card:ℝ) ≤ 512*M.card/L * (1/stepScale t j) := by
  have h2 : (0:ℝ) < 2^j := by positivity
  have ht := g.tpos
  have hl : 0 < L := by linarith [g.bigL]
  have ha := stepScale_one t j
  have ha0 : 0 < stepScale t j := by linarith only [ha]
  obtain ⟨Y,R,P,pe,sm,e⟩ := reduce_level g maxi hm (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n:=j)) ha (stepScale_bound _ _) hB hF
  have hn := weight_nonneg M Y g.qpos.le
  have hr : 0 ≤ (R.card:ℝ) * (2^j/(16*t)) := by positivity
  have hp : 0 ≤ (P.card:ℝ) * (2^j*L*stepScale t j/256) := by positivity
  rw [pow_succ] at high
  refine ⟨Y,R,P,pe,sm,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^j/(16*t) by positivity)
    have z : 32*(t:ℝ)*M.card * (2^j/(16*t)) = 2^j*2*M.card := by field_simp; norm_num
    rw [z]
    linarith only [e,hn,hp,high]
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^j*L*stepScale t j/256 by positivity)
    have z : 512*(M.card:ℝ)/L * (1/stepScale t j) * (2^j*L*stepScale t j/256) =
        2^j*2*M.card := by field_simp; ring
    rw [z]
    linarith only [e,hn,hr,high]

theorem dyadic (g : Regime r t q L) (maxi : MaximalSize F M) (hm : 0 < M.card)
    (j : ℕ) (hB : Light r t M B) (hF : B ⊆ F) (high : weight M B q < 2^j * M.card) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧ weight M Y q < M.card ∧
      (R.card:ℝ) ≤ j*(32*t*M.card) ∧
      (P.card:ℝ) ≤ 512*M.card/L * (tail t 0 - tail t j) := by
  induction j generalizing B with
  | zero =>
    exact ⟨B,∅,∅,Peel.nil _ _ _,by simpa using high,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨Y,R,P,h1,hy,r1,p1⟩ := level_bill g maxi hm hB hF high
    obtain ⟨Z,R',P',h2,hz,r2,p2⟩ := ih (hB.sub h1.sub) (h1.sub.trans hF) hy
    refine ⟨Z,_,_,h1.merge h2,hz,?_,?_⟩
    · have h : ((R ∪ R').card:ℝ) ≤ (R.card:ℝ)+R'.card := by exact_mod_cast card_union_le _ _
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [h,r1,r2]
    · have h : ((P ∪ P').card:ℝ) ≤ (P.card:ℝ)+P'.card := by exact_mod_cast card_union_le _ _
      rw [tail_step g.two j] at p2
      linarith only [h,p1,p2]

theorem reduce_all (g : Regime r t q L) (maxi : MaximalSize F M) (hm : 0 < M.card)
    (hB : Light r t M B) (hF : B ⊆ F)
    (dense : (F.card:ℝ) ≤ (((r:ℝ)+1)/16)^(t+1) * M.card) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧ weight M Y q < M.card ∧
      8 * R.card ≤ (r+1)*M.card ∧ P.card ≤ M.card := by
  have hm' : (0:ℝ) < M.card := by exact_mod_cast hm
  have big : weight M B q < 2^(levels r t) * M.card := by
    calc
      _ ≤ (B.card:ℝ) := weight_le M B g.qpos.le g.qle
      _ ≤ (F.card:ℝ) := by exact_mod_cast card_le_card hF
      _ ≤ _ := dense
      _ < ((r:ℝ)+1)^(t+1) * M.card :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith : ((r:ℝ)+1)/16 < (r:ℝ)+1)
          (by positivity) (by omega)) hm'
      _ ≤ _ := mul_le_mul_of_nonneg_right (levels_large _ _) hm'.le
  obtain ⟨Y,R,P,pe,sm,rb,pb⟩ := dyadic g maxi hm _ hB hF big
  refine ⟨Y,R,P,pe,sm,?_,?_⟩
  · have h : (levels r t:ℝ) * 256 * t ≤ r+1 := by exact_mod_cast g.levels_bound
    have hh : 8*(R.card:ℝ) ≤ ((r:ℝ)+1)*M.card := by
      linarith only [rb,mul_le_mul_of_nonneg_right h hm'.le]
    exact_mod_cast hh
  · have hl : 0 < L := by linarith [g.bigL]
    have hn : ((t-1:ℕ):ℝ) ≤ (t:ℝ) := by exact_mod_cast Nat.sub_le t 1
    have tl : tail t 0 - tail t (levels r t) ≤ 2*t := by
      rw [tail_zero]
      linarith only [hn,tail_nonneg g.two (levels r t)]
    have cost := pb.trans (mul_le_mul_of_nonneg_left tl (by positivity))
    have ht := g.tpos
    rw [g.scale] at cost
    have e : 512*(M.card:ℝ)/(1024*t)*(2*t) = M.card := by field_simp;norm_num
    exact_mod_cast cost.trans e.le

end SuperSauer
