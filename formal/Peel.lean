import Heavy

/- Reduction within a single level. Each step is charged to the weight
it removes. Reserved faces and purchased faces have separate prices. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

variable {R P Y Z R' P' : Family α}

structure Peel (r : ℕ) (M B Y R P : Family α) : Prop where
  sub : Y ⊆ B
  reserve : R ⊆ base r M
  paid : Uniform r P
  hit : ∀ X ∈ B, X ∉ Y → Pays (R ∪ P) X

theorem Peel.nil (r : ℕ) (M B : Family α) : Peel r M B B ∅ ∅ :=
  ⟨Subset.rfl,empty_subset _,by simp [Uniform],fun X h h' => (h' h).elim⟩

theorem Peel.merge (p : Peel r M B Y R P) (p' : Peel r M Y Z R' P') :
    Peel r M B Z (R ∪ R') (P ∪ P') := by
  refine ⟨p'.sub.trans p.sub,union_subset p.reserve p'.reserve,?_,?_⟩
  · intro X h
    exact (mem_union.mp h).elim (p.paid X) (p'.paid X)
  intro X hx hn
  by_cases hy : X ∈ Y
  · apply (p'.hit X hy hn).mono
    exact union_subset_union subset_union_right subset_union_right
  · apply (p.hit X hx hy).mono
    exact union_subset_union subset_union_left subset_union_left

theorem Light.sub (h : Light r t M B) (hY : Y ⊆ B) : Light r t M Y :=
  ⟨h.centres,h.pack,fun X hx => h.size X (hY hx), fun X hx => h.outside X (hY hx),
    fun X hx => h.low X (hY hx),fun X hx => h.high X (hY hx)⟩

theorem Light.choose_face (hB : Light r t M B) (g : Regime r t q L)
    (maxi : MaximalSize F M) (hm : 0 < M.card) (hF : B ⊆ F)
    {d : ℝ} (hd : 1 ≤ d) (ha : 1 ≤ a) (ha' : a^(t-1) ≤ d)
    (hx : d * M.card ≤ weight M B q) :
    ∃ Y R P : Family α, Y ⊂ B ∧ Peel r M B Y R P ∧
      R.card * (d/(16*t)) + P.card * (d*L*a/256) + weight M Y q ≤ weight M B q := by
  have hm' : (0:ℝ) < M.card := by exact_mod_cast hm
  let x := weight M B q / M.card
  have hdx : d ≤ x := (le_div_iff₀ hm').mpr hx
  have he : weight M B q = x * M.card := (div_mul_cancel₀ _ hm'.ne').symm
  have h : Scale q L x a (q/(L*a)) t := ⟨hd.trans hdx,ha,ha'.trans hdx,rfl⟩
  have hl : 0 < L := by linarith [g.bigL]
  have ht := g.tpos
  have h0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have sub (A : Finset α) : through B A ⊆ B := filter_subset _ _
  have lt (A : Finset α) (hz : 0 < degree M B q A) : B \ through B A ⊂ B := by
    refine sdiff_ssubset (sub A) (nonempty_iff_ne_empty.mpr ?_)
    intro e
    simp [degree,weight,e] at hz
  have loss (A : Finset α) : weight M (B \ through B A) q + degree M B q A =
      weight M B q := sum_sdiff (sub A)
  have covers (A X : Finset α) (hx : X ∈ B) (hn : X ∉ B \ through B A) : A ⊆ X :=
    (mem_filter.mp (by_contra fun hh => hn (mem_sdiff.mpr ⟨hx,hh⟩) : X ∈ through B A)).2
  rcases hB.heavy g h maxi hm hF he with ⟨A,hA,hdeg⟩|⟨A,ha0,_,hdeg⟩
  · have legal : d/(16*t) ≤ degree M B q A :=
      (div_le_div_of_nonneg_right hdx (by positivity)).trans hdeg.le
    refine ⟨_,{A},∅,lt A (lt_of_lt_of_le (by positivity) legal),
      ⟨sdiff_subset,singleton_subset_iff.mpr hA,by simp [Uniform],
       fun X hX hn => ⟨A,by simp,covers A X hX hn⟩⟩,?_⟩
    simp only [card_singleton,Nat.cast_one,one_mul,card_empty,Nat.cast_zero,zero_mul,add_zero]
    linarith only [loss A,legal]
  · have legal : d*L*a/256 ≤ degree M B q A := by
      apply le_trans _ hdeg.le
      gcongr
    refine ⟨_,∅,{A},lt A (lt_of_lt_of_le (by positivity) legal),
      ⟨sdiff_subset,empty_subset _,by simpa [Uniform] using ha0,
       fun X hX hn => ⟨A,by simp,covers A X hX hn⟩⟩,?_⟩
    simp only [card_singleton,Nat.cast_one,one_mul,card_empty,Nat.cast_zero,zero_mul,zero_add]
    linarith only [loss A,legal]

theorem union_price (X Y : Family α) {d : ℝ} (hd : 0 ≤ d) :
    ((X ∪ Y).card:ℝ) * d ≤ (X.card:ℝ) * d + (Y.card:ℝ)*d := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le X Y) hd

theorem reduce_level (g : Regime r t q L) (maxi : MaximalSize F M)
    (hm : 0 < M.card) {d : ℝ} (hd : 1 ≤ d) (ha : 1 ≤ a) (ha' : a^(t-1) ≤ d)
    (hB : Light r t M B) (hF : B ⊆ F) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧ weight M Y q < d * M.card ∧
      R.card * (d/(16*t)) + P.card * (d*L*a/256) + weight M Y q ≤ weight M B q := by
  have hl : 0 < L := by linarith [g.bigL]
  have ht := g.tpos
  have da : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have dd : 0 < d := lt_of_lt_of_le zero_lt_one hd
  induction B using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : weight M X q < d * M.card
    · exact ⟨X,∅,∅,Peel.nil _ _ _,small,by simp⟩
    obtain ⟨Y,R,P,lt,one,h1⟩ := hB.choose_face g maxi hm hF hd ha ha' (le_of_not_gt small)
    obtain ⟨Z,R',P',two,hz,h2⟩ := ih Y lt (hB.sub one.sub) (one.sub.trans hF)
    refine ⟨Z,_,_,one.merge two,hz,?_⟩
    linarith only [h1,h2,union_price R R' (d:=d/(16*t)) (by positivity),
      union_price P P' (d:=d*L*a/256) (by positivity)]

end SuperSauer
