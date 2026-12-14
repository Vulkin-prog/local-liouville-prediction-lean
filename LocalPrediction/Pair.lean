module

public import LocalPrediction.BasisData
public import LocalPrediction.Isotropy

/-! # Two-site prediction through positive-part tests -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : Ω → ℝ} {a b d u : ℝ}

/-- The two equal risks and the least mass of a balanced two-site law. -/
theorem balanced_pair (hn : a+b+d+u=1) (h0 : a+b=1/2) (h1 : a+d=1/2) :
    let r := a-b-d+u
    a = (1+r)/4 ∧ d = (1-r)/4 ∧ u = a ∧ b = d ∧
    min a d + min b u = risk r ∧ min a b + min d u = risk r ∧
    min (min a b) (min d u) = risk r / 2 := by
  dsimp only [risk]
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (by linarith),min_eq_left h,min_eq_left (show a ≤ d by linarith),
        min_eq_right (show u ≤ b by linarith),min_eq_right (show u ≤ d by linarith),
        min_eq_left (show a ≤ u by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  rw [abs_of_nonneg (by linarith),min_eq_right h,min_eq_right (show d ≤ a by linarith),
      min_eq_left (show b ≤ u by linarith),min_eq_left (show d ≤ u by linarith),
      min_eq_left (show b ≤ d by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- The event comparison from rearrangement implies the required call inequality.
The proof also works beyond the unit interval. -/
theorem call_bound (hc : Measurable c) (hi : Integrable c μ)
    (hr : ∀ E, MeasurableSet E → (∫ ω in E, c ω ∂μ) ≤ μ.real E - (μ.real E)^2) (b : ℝ) :
    Integrable (fun ω => call (c ω) b) μ ∧ (∫ ω, call (c ω) b ∂μ) ≤ (1-b)^2 / 4 := by
  let E := {ω | b < c ω}
  have hm : MeasurableSet E := measurableSet_lt measurable_const hc
  have he : (fun ω => call (c ω) b) = E.indicator (fun ω => c ω - b) := by
    funext ω
    by_cases h : b < c ω
    · simp [E,h,call,max_eq_left (sub_nonneg.mpr h.le)]
    simp [E,h,call,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  rw [he]
  refine ⟨(hi.sub (integrable_const b)).indicator hm,?_⟩
  rw [integral_indicator hm,integral_sub hi.integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul]
  nlinarith [hr E hm,sq_nonneg (2 * μ.real E - (1-b))]

theorem symmetric_call (x : ℝ) (hb : 0 ≤ b) :
    max (|x|-b) 0 = call x b + call (-x) b := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,call,max_eq_right (show x-b ≤ 0 by linarith),zero_add]; rfl
  rw [abs_of_nonneg h,call,call,max_eq_right (show -x-b ≤ 0 by linarith),add_zero]

omit [IsProbabilityMeasure μ] in
theorem folded_calls (h : calls μ c) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Integrable (fun ω => max (|c ω|-b) 0) μ ∧
    (∫ ω, max (|c ω|-b) 0 ∂μ) ≤ (1-b)^2 / 2 := by
  obtain ⟨⟨hi,hp⟩,⟨hj,hn⟩⟩ := h b hb hb'
  simp_rw [symmetric_call _ hb]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj]
  linarith

/-- Theorem 1.3, mean bound for any law obeying the two call comparisons. -/
theorem mean_risk (h : calls μ c) : 1/4 ≤ ∫ ω, risk (c ω) ∂μ := by
  have hh := folded_calls h (b:=0) le_rfl (by norm_num)
  simp only [sub_zero,max_eq_left (abs_nonneg (_:ℝ))] at hh
  unfold risk
  rw [integral_div,integral_sub (integrable_const _) hh.1,integral_const]
  simp only [probReal_univ,one_smul]
  linarith [hh.2]

/-- Theorem 1.3, including equality at the threshold. Only the two calls
at the single strike 1-4t enter this estimate. -/
theorem small_error (h : calls μ c) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hm : MeasurableSet {ω | risk (c ω) ≤ t}) :
    μ.real {ω | risk (c ω) ≤ t} ≤ 4*t := by
  let E := {ω | risk (c ω) ≤ t}
  have hh := folded_calls h (b:=1-4*t) (by linarith) (by linarith)
  have he : E.indicator (fun _ => 2*t) ≤ fun ω => max (|c ω|-(1-4*t)) 0 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have h' : (1 - |c ω|) / 2 ≤ t := hω
      exact le_max_of_le_left (by linarith)
    rw [Set.indicator_of_notMem hω]
    exact le_max_right _ _
  have hx := (integral_mono ((integrable_const _).indicator hm) hh.1 he).trans hh.2
  rw [integral_indicator_const _ hm,smul_eq_mul] at hx
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*t by positivity)
  nlinarith

end
end LocalPrediction
end
