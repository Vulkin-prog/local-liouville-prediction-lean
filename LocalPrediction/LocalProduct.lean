module

public import LocalPrediction.BasisData
public import LocalPrediction.Descendants

/-! # Block signs and the five-sixths bound -/
open Finset Filter
open scoped Topology
noncomputable section
namespace LocalPrediction
public section

variable {u v : ℕ}

theorem policy_signs (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) : signs (policy u v b C) := by
  intro n _
  unfold policy orient
  split <;> simp

theorem grouped_score (u v : ℕ) (b : ℕ → ℕ) (D C : ℕ → ℝ) :
    score u v (policy u v b D) C =
      ∑ j ∈ (Ico u v).image b, orient (cell u v b D j) * cell u v b C j := by
  unfold score harm
  rw [← sum_fiberwise_of_maps_to (g:=b) (t:=(Ico u v).image b)
    (fun n hn => mem_image_of_mem b hn)]
  refine sum_congr rfl fun j _ => ?_
  unfold cell
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [policy,cell,(mem_filter.mp hn).2,mul_div_assoc]

theorem own_score (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) :
    score u v (policy u v b C) C = localSum u v b C := by
  rw [grouped_score]
  refine sum_congr rfl fun j _ => ?_
  unfold orient
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  · next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

theorem other_score (u v : ℕ) (b : ℕ → ℕ) (D C : ℕ → ℝ) :
    score u v (policy u v b D) C ≤ localSum u v b C := by
  rw [grouped_score]
  refine sum_le_sum fun j _ => ?_
  unfold orient
  split
  · rw [one_mul]; exact le_abs_self _
  rw [neg_one_mul]; exact neg_le_abs _

theorem cut_bound (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) :
    boundary u v (policy u v b C) ≤ cutCost u v b := by
  unfold boundary cutCost harm
  apply sum_le_sum
  intro n _
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp only
  split
  · next h => simp [policy,h]
  apply (abs_sub _ _).trans
  have h (k : ℕ) : |policy u v b C k| = 1 := by
    unfold policy orient
    split <;> simp
  rw [h,h]
  norm_num

/-- A partition-free finite form. Even non-interval blocks are allowed,
with the price of their cuts explicitly recorded. -/
theorem local_quartic (b : ℕ → ℕ) (hu : 0 < u) (hv : u ≤ v) :
    3 * localSum u v b (quartic liouville) ≤ localSum u v b (pair liouville) +
      2 * volume u v + cutCost u v b + 4 + 2 / u := by
  have hh := liouville_bound (policy_signs u v b (quartic liouville)) hu hv
  rw [own_score] at hh
  linarith [cut_bound u v b (quartic liouville),
    other_score u v b (quartic liouville) (pair liouville)]

/-- Proposition 6.1 for Liouville, given the upper two-site estimate and
vanishing normalised cut cost. The conclusion is in eventual upper-bound form. -/
theorem five_sixths (u v : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, u i ≤ v i)
    (hH : Tendsto (fun i => volume (u i) (v i)) atTop atTop)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      cutCost (u i) (v i) (b i) ≤ ε * volume (u i) (v i))
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      localSum (u i) (v i) (b i) (pair liouville) ≤ (1/2+ε) * volume (u i) (v i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      localSum (u i) (v i) (b i) (quartic liouville) ≤ (5/6+ε) * volume (u i) (v i) := by
  intro ε he
  filter_upwards [hc ε he,hp ε he,hH.eventually (eventually_ge_atTop (6/ε))] with i h1 h2 h3
  have hh : 6 ≤ volume (u i) (v i) * ε := (div_le_iff₀ he).mp h3
  have hl : (1:ℝ) ≤ u i := by exact_mod_cast hu i
  have hx : (2:ℝ) / u i ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [local_quartic (b i) (hu i) (hv i)]

end
end LocalPrediction
end
