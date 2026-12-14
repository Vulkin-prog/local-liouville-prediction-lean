module

public import LocalPrediction.BasisData
public import LocalPrediction.Seed

/-! # Threshold growth in k-2 rounds -/
open Finset
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e s t N : ℝ}
    {G : Finset ι} {w : Word ι}

theorem heavy_mono (p : Word ι → ℝ) (h : s ≤ t) : heavy p t ⊆ heavy p s := by
  intro x hx
  exact (mem_heavy ..).mpr (h.trans ((mem_heavy ..).mp hx))

theorem heavy_marginal (hp : ∀ x, 0 ≤ p x) (h : w ∈ project (heavy p t) G) :
    t ≤ marginal p G w := by
  obtain ⟨x,hx,he⟩ := out_project h
  have hh : t ≤ if keep G x = w then p x else 0 := by
    rw [ite_eq_left he]
    exact (mem_heavy ..).mp hx
  apply hh.trans
  apply single_le_sum _ (mem_univ x)
  intro z _
  split <;> simp [hp]

theorem in_dirs {J : Type} {S : Finset J} {B : Finset (Word J)} {x : Word J} {j : J}
    (hj : j ∈ S) (hx : turn j x ∈ B) : j ∈ dirs S B x := mem_filter.mpr ⟨hj,hx⟩

theorem light_neighbours (ht : 0 ≤ t) (h : ¬(dirs G (project (heavy p t) G) w).Nonempty) :
    adjacent p G w ≤ 2 ^ Fintype.card ι * t := by
  refine cost_small _ fun x => ?_
  split
  · next he =>
    obtain ⟨i,hi,hx⟩ := he
    apply le_of_not_ge
    intro hm
    apply h
    refine ⟨i,in_dirs hi ?_⟩
    rw [← hx]
    exact in_project ((mem_heavy ..).mpr hm) G
  exact ht

theorem next_neighbour (hp : ∀ x, 0 ≤ p x) (hw : w ∈ project (heavy p t) G)
    (hs : 0 ≤ s) (hN : 0 ≤ N)
    (hd : defect p G w N < t - N * (2 ^ Fintype.card ι * s)) :
    (dirs G (project (heavy p s) G) w).Nonempty := by
  by_contra hn
  exact hd.not_ge ((sub_le_sub (heavy_marginal hp hw)
    (mul_le_mul_of_nonneg_left (light_neighbours hs hn) hN)).trans (le_max_left _ _))

/-- If the heavy set stalls, the graph lemma applies. -/
theorem grow (hp : ∀ x, 0 ≤ p x) (hk : 2 ≤ Fintype.card ι) (hs : 0 ≤ s) (hst : s ≤ t)
    (hN : 0 ≤ N) (hsq : squares (heavy p t))
    (hd : ∀ G : Finset ι, 2 ≤ G.card → ∀ w ∈ project (heavy p t) G,
      defect p G w N < t - N * (2 ^ Fintype.card ι * s)) :
    min (2 * Fintype.card ι) ((heavy p t).card + 1) ≤ (heavy p s).card := by
  have hu := heavy_mono p hst
  by_cases he : heavy p t = heavy p s
  · apply (min_le_left _ _).trans
    have hr : rich (heavy p s) univ := by
      constructor
      · intro G _ hg
        rw [← he]
        exact hsq _ hg
      intro G _ hg x hx
      rw [← he] at hx
      exact next_neighbour hp hx hs hN (hd G hg x hx)
    simpa using graph hr (by simpa using hk)
  exact (min_le_right _ _).trans (card_lt_card (ssubset_of_subset_of_ne hu he))

/-- The quantitative core of Theorem 1.2 with a prediction seed.
Only k-2 layers of neighbour tests are needed. -/
theorem coexist (hp : ∀ x, 0 ≤ p x) (hf : fair p) (hu : unpredictable p e)
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 ≤ τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hd : ∀ l < Fintype.card ι - 2, ∀ G : Finset ι, 2 ≤ G.card →
      ∀ w ∈ project (heavy p (τ l)) G,
      defect p G w (n l) < τ l - n l * (2 ^ Fintype.card ι * τ (l+1))) :
    2 * Fintype.card ι ≤ (heavy p (τ (Fintype.card ι - 2))).card := by
  suffices hh : ∀ m ≤ Fintype.card ι - 2,
      Fintype.card ι + 2 + m ≤ (heavy p (τ m)).card by
    have := hh _ (le_refl _)
    omega
  intro m hm'
  induction m with
  | zero => exact initial_words hu hf (ht 0) he hk
  | succ m ih =>
    have he' : 2 * (2 ^ Fintype.card ι * τ m) ≤ e := by
      apply le_trans _ he
      gcongr
      exact hm (Nat.zero_le _)
    have h := grow hp hk (ht _) (hm (Nat.le_succ m)) (hn m)
      (squares_seed hu hf (ht m) he') (hd m hm')
    specialize ih (by omega)
    exact le_trans (le_min (by omega) (by omega)) h

end
end LocalPrediction
end
