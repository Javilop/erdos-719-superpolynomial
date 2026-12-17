import Superpolynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- A direct choice of the degree parameter. This proves even the endpoint
coefficient c = 1 for sufficiently large ranks. All logarithms are natural. -/
set_option autoImplicit false
open Finset Filter Real
noncomputable section
namespace SuperSauer

private theorem log_square (x : ℝ) (hx : 0 < x) (h : 100 ≤ log x) :
    (log x)^2 ≤ x := by
  let y := log x
  have a : y ≤ exp (y/2) := by
    have d : exp (y/2) = exp (y/4) * exp (y/4) := by rw [← exp_add];congr 1;ring
    have hi : 100 ≤ y := h
    have e : y/4 + 1 ≤ exp (y/4) := add_one_le_exp _
    rw [d]
    nlinarith
  have e : y^2 ≤ exp (y/2)^2 := pow_le_pow_left₀ (by change 0 ≤ log x;linarith) a 2
  rw [sq (exp (y/2)),← exp_add, show y/2+y/2=y by ring] at e
  simpa only [y,exp_log hx] using e

theorem log_choice (r : ℕ) (hr : 1 < (r:ℝ))
    (hy : 100 + 1024*exp 2 ≤ log (log r)) :
    ∃ t : ℕ, 2 ≤ t ∧ (1024*t)^(t+1) ≤ r+1 ∧
      exp ((log r)^2 / log (log r)) ≤ (((r:ℝ)+1)/16)^(t+1) := by
  let x := log r
  let y := log x
  have hy0 : 100 + 1024*exp 2 ≤ y := hy
  have hy1 : 100 ≤ y := by linarith [exp_pos 2]
  have dy : 0 < y-1 := by linarith
  have hy2 : 0 < y := by linarith
  have hx : 0 < x := log_pos hr
  have yx : y^2 ≤ x := log_square x hx hy1
  let t := ⌊x/(y-1)⌋₊
  have ht : 2 ≤ t := Nat.le_floor ((le_div_iff₀ dy).mpr (by push_cast; nlinarith))
  have ta : (t:ℝ)*(y-1) ≤ x := (le_div_iff₀ dy).mp (Nat.floor_le (by positivity))
  have tb : x/(y-1) ≤ (t:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have tc : ((t:ℝ)+1)*(y-2) ≤ x := by
    have hs : y-2 ≤ x/(y-1) := (le_div_iff₀ dy).mpr (by nlinarith)
    have hq : (t:ℝ)+1 ≤ x/(y-1) + 1 := add_le_add_left (Nat.floor_le (by positivity)) _
    calc
      _ ≤ (x/(y-1) + 1)*(y-2) := mul_le_mul_of_nonneg_right hq (by linarith)
      _ = (x/(y-1))*(y-1) - x/(y-1) + (y-2) := by ring
      _ ≤ _ := by rw [div_mul_cancel₀ _ dy.ne']; linarith
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ex : exp y = x := exp_log hx
  have cap : log (1024*(t:ℝ)) ≤ y-2 := by
    rw [log_le_iff_le_exp (by positivity),exp_sub,ex,le_div_iff₀ (exp_pos _)]
    nlinarith
  refine ⟨t,ht,?_,?_⟩
  · have h : (1024*(t:ℝ))^(t+1) ≤ r := by
      rw [← log_le_log_iff (by positivity) (by linarith),log_pow]
      push_cast
      exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans tc
    exact Nat.le_succ_of_le (by exact_mod_cast h)
  · have l16 : log 16 ≤ 16 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
    have r0 : 0 < (r:ℝ) := by linarith
    have hl : x-16 ≤ log (((r:ℝ)+1)/16) := by
      rw [log_div (by positivity) (by norm_num)]
      exact sub_le_sub (log_le_log r0 (by linarith)) l16
    have pos : 0 ≤ x - 16 := by nlinarith
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    push_cast
    calc
      x^2/y ≤ x/(y-1) * (x-16) := by
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul tb hl pos (by positivity)

/-- The logarithmic range, with coefficient one, uniformly in n and H. -/
theorem erdos_719_log :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ n : ℕ, (n:ℝ) ≤ exp ((log r)^2 / log (log r)) →
    ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  have tend : Tendsto (fun r : ℕ => log (log r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (tend.eventually (eventually_ge_atTop (100+1024*exp 2)))
  refine ⟨max 2 n₀,?_⟩
  intro r hr n hn
  have h := le_trans (le_max_left _ _) hr
  obtain ⟨t,ht,hk,cap⟩ := log_choice r (by exact_mod_cast (show 1 < r by omega))
    (h₀ r (le_trans (le_max_right _ _) hr))
  apply erdos_719_explicit t ht r hk n
  have hle := hn.trans cap
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at hle
  exact_mod_cast hle

/-- The version with every coefficient from the abstract. -/
theorem erdos_719_coefficients :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ c : ℝ, c ≤ 1 →
    ∀ n : ℕ, (n:ℝ) ≤ exp (c * (log r)^2 / log (log r)) →
    ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  obtain ⟨r₀,hr₀⟩ := erdos_719_log
  have tend : Tendsto (fun r : ℕ => log (log r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (tend.eventually (eventually_ge_atTop 0))
  refine ⟨max r₀ n₀,?_⟩
  intro r hr c hc n hn
  apply hr₀ r ((le_max_left _ _).trans hr) n
  exact hn.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) hc) (h₀ r ((le_max_right _ _).trans hr))))

/-- An elementary witness suffices for any fixed polynomial degree. -/
theorem erdos_719_powers (d : ℕ) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ n : ℕ, n ≤ r^d →
    ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  let t := d+2
  refine ⟨(1024*t)^(t+1),?_⟩
  intro r hr n hn
  apply erdos_719_explicit t (by unfold t;omega) r (by omega) n
  have a : 16^(t+1) ≤ r+1 :=
    (Nat.pow_le_pow_left (by unfold t;omega : 16 ≤ 1024*t) _).trans (by omega)
  calc
    _ ≤ (r+1)*(r+1)^d :=
      Nat.mul_le_mul a (hn.trans (Nat.pow_le_pow_left (by omega) _))
    _ = (r+1)^(d+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold t;omega)

end SuperSauer
