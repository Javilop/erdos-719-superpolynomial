import Assembly
import Delete
import Decomposition

/- Explicit density and order theorems of the paper. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

/-- The nonempty case of Theorem 1. -/
theorem density_aux {q L : ℝ} (g : Regime r t q L)
    (hf : Uniform (r+1) F) (maxi : MaximalSize F M) (hm : 0 < M.card)
    (dense : (F.card:ℝ) ≤ (((r:ℝ)+1)/16)^(t+1) * M.card) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card + 3*M.card ≤ (r+1)*M.card := by
  let B := (overlap F M).filter (fun X => (contacts M X).card ≤ t)
  let H := (overlap F M).filter (fun X => t < (contacts M X).card)
  have incl (X) (hx : X ∈ B) := mem_overlap.mp (mem_filter.mp hx).1
  have incl' (X) (hx : X ∈ H) := mem_overlap.mp (mem_filter.mp hx).1
  have sub : B ⊆ F := fun _ h => (incl _ h).1
  have sub' : H ⊆ F := fun _ h => (incl' _ h).1
  have both : overlap F M ⊆ B ∪ H := by
    intro X hx
    rcases le_or_gt (contacts M X).card t with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have small : Light r t M B :=
    ⟨fun X hx => hf X (maxi.1 hx),maxi.2.1,fun X hx => hf X (sub hx),
     fun X hx => (incl X hx).2.1,
     fun X hx => long_contact maxi (sub hx) (incl X hx).2.1 (incl X hx).2.2,
     fun _ hx => (mem_filter.mp hx).2⟩
  obtain ⟨Y,R,P,pe,sm,rb,pb⟩ := reduce_all g maxi hm small sub dense
  have hi := g.high_loss dense sub' (fun _ hx => (mem_filter.mp hx).2)
  have ly := small.sub pe.sub
  obtain ⟨Z,hZ,pay⟩ := deletion_choice g small.centres small.pack pe.reserve rb pb
    ly.size ly.outside sm.le (fun _ hx => hf _ (sub' hx)) (fun X hx => (incl' X hx).2.1) hi
  exact assemble maxi hf pe sub sub' both hZ pay

/-- Theorem 1 with k = r+1. All divisions have been cleared. The ground
set may be of arbitrary size, including infinite size for a finite family. -/
theorem face_cover (ht : 2 ≤ t) (hk : (1024*t)^(t+1) ≤ r+1)
    (hf : Uniform (r+1) F) (maxi : MaximalSize F M)
    (hd : 16^(t+1)*F.card ≤ (r+1)^(t+1)*M.card) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card + 3*M.card ≤ (r+1)*M.card := by
  by_cases hm : 0 < M.card
  · have g : Regime r t (16/((r:ℝ)+1)) (1024*t) := ⟨ht,hk,rfl,rfl⟩
    apply density_aux g hf maxi hm
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hd
  have emp : F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨U,hu,_⟩ := maxi.hit hx
    exact hm (card_pos.mpr ⟨U,hu⟩)
  subst F
  exact ⟨∅,by simp [Uniform],by simp [Covers],by rw [card_empty];simp [show M.card = 0 by omega]⟩

theorem order_cover {n : ℕ} {F M : Family (Fin n)} (ht : 2 ≤ t)
    (hk : (1024*t)^(t+1) ≤ r+1) (hn : 16^(t+1)*n ≤ (r+1)^(t+1))
    (hf : Uniform (r+1) F) (hm : MaximalSize F M) : Desired F M r := by
  by_cases h : n = 0
  · have he : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      have h' := card_le_univ A
      rw [hf _ ha,Fintype.card_fin] at h'
      omega
    subst F
    exact ⟨∅,by simp [Uniform],by simp [Covers],by simp⟩
  let : NeZero n := ⟨h⟩
  have den : 16^(t+1)*F.card ≤ (r+1)^(t+1)*M.card := by
    apply (Nat.mul_le_mul_left _ (residue_bound hf hm)).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨C,c,cv,b⟩ := face_cover ht hk hf hm den
  rw [Nat.add_mul,one_mul] at b
  exact ⟨C,c,cv,by omega⟩

/-- Corollary 2, using the Formal Conjectures definitions. -/
theorem erdos_719_explicit :
    ∀ t : ℕ, 2 ≤ t → ∀ r : ℕ, (1024*t)^(t+1) ≤ r+1 →
    ∀ n : ℕ, 16^(t+1)*n ≤ (r+1)^(t+1) →
    ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro t ht r hr n hn H h
  exact erdos_719_of_cover h (fun _ _ hf hm => order_cover ht hr hn hf hm)

end SuperSauer
