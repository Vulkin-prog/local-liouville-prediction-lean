module

public import LocalPrediction.BasisData
public import LocalPrediction.Cube

/-! # Ties in a discrete lower envelope and the rectangle lemma -/
open Finset
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {ι α : Type} {k D L : ℕ} {d : ι → ℕ} {g : ι → ℕ → α} {w : ι → α}

/-- A chain of ordered pairs of active slopes consumes an extra site. -/
theorem too_many_ties [Fintype ι] (lo hi : ℕ → ι) (d : ι → ℕ)
    (hk : k = Fintype.card ι) (hp : 0 < k)
    (h1 : ∀ t < k, d (lo t) < d (hi t))
    (h2 : ∀ s t, s < t → t < k → d (hi s) ≤ d (lo t)) : False := by
  let S := (range k).image lo
  have hc : S.card = k := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro s hs t ht he
    have a := mem_range.mp hs
    have b := mem_range.mp ht
    rcases lt_trichotomy s t with e|e|e
    · exact False.elim ((ne_of_lt ((h1 s a).trans_le (h2 s t e b))) (congrArg d he))
    · exact e
    · exact False.elim ((ne_of_lt ((h1 t b).trans_le (h2 t s e a))) (congrArg d he.symm))
  have hn : hi (k-1) ∉ S := by
    intro hm
    obtain ⟨s,hs,eq⟩ := mem_image.mp hm
    have a := mem_range.mp hs
    have hlt : d (lo s) < d (hi (k-1)) := by
      by_cases e : s = k-1
      · rw [e]
        exact h1 _ (by omega)
      exact ((h1 s a).trans_le (h2 s (k-1) (by omega) (by omega))).trans (h1 _ (by omega))
    exact (ne_of_lt hlt) (congrArg d eq)
  have := card_le_univ (insert (hi (k-1)) S)
  rw [card_insert_of_notMem hn,hc,← hk] at this
  omega

theorem before_rectangle (hd : ∀ i, d i ≤ D)
    (hr : ∀ i, ∀ t < k, ∀ u < D, g i (d i * t + u) = w i)
    (i : ι) {t : ℕ} (ht : t < k) {a : ℕ} (ha : a < d i * t + D) : g i a = w i := by
  induction t with
  | zero => simpa using hr i 0 ht a (by simpa using ha)
  | succ t ih =>
    by_cases h : a < d i * t + D
    · exact ih (by omega) h
    have he := hd i
    have hm : d i * (t+1) ≤ a := by rw [Nat.mul_succ]; omega
    convert hr i (t+1) ht (a-d i * (t+1)) (by omega) using 2
    exact (Nat.add_sub_of_le hm).symm

/-- Lemma 3.1. The alphabet may be arbitrary, and no last slope need equal D. -/
theorem rectangle [Fintype ι] (i₀ : ι) (hk : k = Fintype.card ι)
    (hd : ∀ i, d i ≤ D) (hin : Function.Injective d) (h0 : d i₀ = 0)
    (hr : ∀ i, ∀ t < k, ∀ u < D, g i (d i * t + u) = w i)
    (hn : ∀ t < k, ∀ u < L, ¬ singleChange d g w t u) :
    ∀ u < L, g i₀ u = w i₀ := by
  intro u hu
  by_contra e
  have hp : 0 < k := hk ▸ Fintype.card_pos_iff.mpr ⟨i₀⟩
  let dep (t a : ℕ) := ∃ j, g j (d j * t + a) ≠ w j
  have ex (t : ℕ) : ∃ a, dep t a := ⟨u,i₀,by simpa [h0] using e⟩
  let m (t : ℕ) := Nat.find (ex t)
  let active (t : ℕ) (j : ι) := g j (d j * t + m t) ≠ w j
  have hm (t : ℕ) : m t < L :=
    lt_of_le_of_lt (Nat.find_min' (ex t) (show dep t u from ⟨i₀,by simpa [h0] using e⟩)) hu
  have tie (t : ℕ) (ht : t < k) :
      ∃ i j, active t i ∧ active t j ∧ d i < d j := by
    obtain ⟨i,hi⟩ := Nat.find_spec (ex t)
    have htie : ∃ j, active t j ∧ j ≠ i := by
      by_contra! h
      exact hn t ht _ (hm t) ⟨i,hi,h⟩
    obtain ⟨j,hj,hji⟩ := htie
    rcases lt_or_gt_of_ne (hin.ne hji) with hl|hl
    · exact ⟨j,i,hj,hi,hl⟩
    exact ⟨i,j,hi,hj,hl⟩
  have bound (t : ℕ) (ht : t < k) (s : ℕ) (i : ι) (hi : active s i) :
      d i * t + m t ≤ d i * s + m s := by
    have he : d i * t ≤ d i * s + m s := by
      by_contra! hh
      exact hi (before_rectangle hd hr i ht (by omega))
    have hb : dep t (d i * s + m s - d i * t) :=
      ⟨i,by rw [Nat.add_sub_of_le he]; exact hi⟩
    have hx : m t ≤ d i * s + m s - d i * t := Nat.find_min' (ex t) hb
    omega
  choose lo hi hh using (show ∀ t : ℕ, ∃ i j,
      t < k → active t i ∧ active t j ∧ d i < d j from by
    intro t
    by_cases h : t < k
    · obtain ⟨i,j,hh⟩ := tie t h
      exact ⟨i,j,fun _ => hh⟩
    exact ⟨i₀,i₀,fun ht => (h ht).elim⟩)
  apply too_many_ties lo hi d hk hp (fun t ht => (hh t ht).2.2)
  intro s t hst ht
  have hs := hst.trans ht
  have a := bound t ht s (hi s) (hh s hs).2.1
  have b := bound s hs t (lo t) (hh t ht).1
  by_contra! hx
  nlinarith

end
end LocalPrediction
end
