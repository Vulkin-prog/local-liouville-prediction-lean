module

public import LocalPrediction.BasisData
public import LocalPrediction.Isotropy
public import LocalPrediction.Rectangle

/-! # A sharp one-sided test for a prescribed constant run -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {L : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem count_matches (b : Bool) (x : Fin L → Bool) :
    (∑ i, aligned b x i) = 1 + (2 * ((univ.filter fun i => x i = b).card:ℝ) - L) := by
  rw [Fintype.sum_option]
  have he (i : Fin L) : aligned b x (some i) = 2 * (if x i = b then 1 else 0) - 1 := by
    by_cases h : x i = b <;> norm_num [aligned,h]
  simp only [he,sum_sub_distrib,← mul_sum,sum_boole]
  simp [aligned]

theorem test_floor (b : Bool) (x : Fin L → Bool) :
    bonus L ≤ (∑ i, aligned b x i)^2 := by
  unfold bonus
  split
  · next h =>
    rw [count_matches]
    let m := (univ.filter fun i => x i = b).card
    change 1 ≤ (1 + (2 * (m:ℝ) - L))^2
    have hc := Nat.even_iff.mp h
    rcases (show 2*m+2 ≤ L ∨ L ≤ 2*m by omega) with hl|hl
    · have h' : (2:ℝ) * m + 2 ≤ L := by exact_mod_cast hl
      nlinarith
    · have h' : (L:ℝ) ≤ 2 * m := by exact_mod_cast hl
      nlinarith
  exact sq_nonneg _

theorem cost_pos (L : ℕ) : 0 < runCost L := by
  unfold runCost bonus
  split <;> positivity

theorem base_pos (hl : 0 < L) : 0 < (L:ℝ) + 1 - bonus L := by
  unfold bonus
  split <;> linarith [(show (0:ℝ) < L by positivity)]

theorem test_nonneg (hl : 0 < L) (b : Bool) (x : Fin L → Bool) : 0 ≤ runTest b x :=
  div_nonneg (div_nonneg (sub_nonneg.mpr (test_floor ..)) (base_pos hl).le) (cost_pos _).le

theorem test_fires (hl : 0 < L) {b : Bool} {x : Fin L → Bool} (hx : ∀ i, x i = b) :
    runTest b x = 1 := by
  rw [runTest,div_eq_iff (cost_pos _).ne',div_eq_iff (base_pos hl).ne',count_matches]
  simp [hx,runCost]
  unfold bonus
  split <;> ring

/-- The expected cost is 1/(L+1) for odd L and 1/(L+2) for positive even L. -/
theorem test_mean [IsProbabilityMeasure μ] {b : Bool} {x : Ω → Fin L → Bool}
    (hl : 0 < L) (ho : iso μ (fun ω => aligned b (x ω))) :
    Integrable (fun ω => runTest b (x ω)) μ ∧
    (∫ ω, runTest b (x ω) ∂μ) = 1 / runCost L := by
  have hh := square_test ho (fun _ => 1)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at hh
  unfold runTest
  refine ⟨((hh.1.sub (integrable_const _)).div_const _).div_const _,?_⟩
  rw [integral_div,integral_div,integral_sub hh.1 (integrable_const _),hh.2]
  simp [div_self (base_pos hl).ne']

/-- Proposition 3.2 after the finite rectangle theorem and the convex transfer.
The tested event is one prescribed sign. Distinct runs need not be independent. -/
theorem neighbour_bound [IsProbabilityMeasure μ] {J : Type} [Fintype J] (b : Bool)
    (x : J → Ω → Fin L → Bool) (Z : Ω → ℝ) (α : ℝ) (ha : 0 ≤ α) (hi : Integrable Z μ)
    (hz : ∀ ω, Z ω ≤ 1) (hl : 0 < L)
    (hr : ∀ ω, α ≤ Z ω → ∃ j, ∀ i, x j ω i = b)
    (ho : ∀ j, iso μ (fun ω => aligned b (x j ω))) :
    (∫ ω, Z ω ∂μ) ≤ α + (Fintype.card J : ℝ) / runCost L := by
  have hh (j : J) := test_mean hl (ho j)
  have he : Integrable (fun ω => ∑ j, runTest b (x j ω)) μ :=
    integrable_finsetSum _ fun j _ => (hh j).1
  have ht : (fun ω => Z ω) ≤ (fun _ => α) + (fun ω => ∑ j, runTest b (x j ω)) := by
    intro ω
    simp only [Pi.add_apply]
    have hn (j : J) (_ : j ∈ univ) := test_nonneg hl b (x j ω)
    by_cases h : α ≤ Z ω
    · obtain ⟨j,hj⟩ := hr ω h
      have hh := single_le_sum hn (mem_univ j)
      rw [test_fires hl hj] at hh
      linarith [hz ω]
    exact (le_of_not_ge h).trans (le_add_of_nonneg_right (sum_nonneg hn))
  have hu := integral_mono hi ((integrable_const α).add he) ht
  simp only [Pi.add_apply] at hu
  rw [integral_add (integrable_const α) he,integral_finsetSum _ (fun j _ => (hh j).1)] at hu
  simpa [(hh _).2,div_eq_mul_inv] using hu

end
end LocalPrediction
end
