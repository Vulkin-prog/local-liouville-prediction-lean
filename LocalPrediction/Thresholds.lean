module

public import LocalPrediction.BasisData
public import LocalPrediction.Conditional
public import LocalPrediction.Growth
public import LocalPrediction.Pair

/-! # The finite probability bounds for prescribed sites and words -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Word ι → ℝ} {e : ℝ}

/-- If there are too few heavy words, some normalised test fires. -/
theorem penalty_large (hp : ∀ x, 0 ≤ p x) (hf : fair p) (hu : unpredictable p e)
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 < τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hs : ∀ l, n l * (2 ^ Fintype.card ι * τ (l+1)) ≤ τ l / 2)
    (hbad : (heavy p (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι) :
    1 ≤ penalty p τ n := by
  by_contra! h
  apply hbad.not_ge
  refine coexist hp hf hu hk τ n (fun l => (ht l).le) hm hn he ?_
  intro l hl G hg x hx
  have hm' : (G,x) ∈ tests ι := by
    obtain ⟨y,_,rfl⟩ := out_project hx
    refine mem_filter.mpr ⟨mem_univ _,hg,?_⟩
    exact keep_keep (Subset.refl _) y
  have hnn (k : ℕ) (z : Finset ι × Word ι) : 0 ≤ wordTest p τ n k z := by
    have := ht k
    unfold wordTest defect
    positivity
  have hle : wordTest p τ n l (G,x) ≤ penalty p τ n :=
    (single_le_sum (fun z _ => hnn l z) hm').trans
      (single_le_sum (f:=fun k => ∑ z ∈ tests ι, wordTest p τ n k z)
        (fun k _ => sum_nonneg (fun z _ => hnn k z)) (mem_range.mpr hl))
  have hh := (div_lt_iff₀ (ht l)).mp (hle.trans_lt h)
  norm_num at hh
  linarith [hs l]

omit [IsProbabilityMeasure μ] in
/-- Probability contribution of the projection tests, for arbitrary dependence. -/
theorem penalty_mean (p : Ω → Word ι → ℝ) (τ n : ℕ → ℝ) (η : ℝ)
    (hi : ∀ l, ∀ z ∈ tests ι, Integrable (fun ω => wordTest (p ω) τ n l z) μ)
    (hb : ∀ l < Fintype.card ι - 2, ∀ z ∈ tests ι,
      (∫ ω, wordTest (p ω) τ n l z ∂μ) ≤ η) :
    (∫ ω, penalty (p ω) τ n ∂μ) ≤
      ((Fintype.card ι - 2 : ℕ):ℝ) * ((tests ι).card * η) := by
  unfold penalty
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (hi l))]
  apply le_trans _ (le_of_eq (show (∑ _l ∈ range (Fintype.card ι - 2),
    ∑ _z ∈ tests ι, η) = _ by simp))
  refine sum_le_sum fun l hl => ?_
  rw [integral_finsetSum _ (hi l)]
  exact sum_le_sum (hb _ (mem_range.mp hl))

/-- The probability conclusion for the prescribed-site test on a limiting law. -/
theorem prescribed_site (N : ℕ) (hN : 0 < N) (α : ℝ) (d : ι → Ω → ℝ)
    (hi : ∀ i, Integrable (fun ω => predictorTest N (d i ω)) μ)
    (he : ∀ i, (∫ ω, predictorTest N (d i ω) ∂μ) ≤ 2*α)
    (hm : MeasurableSet {ω | ∃ i, d i ω ≤ 1/(2*N)}) :
    μ.real {ω | ∃ i, d i ω ≤ 1/(2*N)} ≤ 4 * Fintype.card ι * α := by
  let E := {ω | ∃ i, d i ω ≤ 1/(2*N)}
  have h : E.indicator (fun _ => (1:ℝ)) ≤ fun ω => 2 * ∑ i, predictorTest N (d i ω) := by
    intro ω
    have hn (i : ι) (_ : i ∈ univ) : 0 ≤ predictorTest N (d i ω) := le_max_right _ _
    dsimp only
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      obtain ⟨i,hi⟩ := hw
      have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 2*N)).mp hi
      have hx := (le_max_left (1-(N:ℝ)*d i ω) 0).trans (single_le_sum hn (mem_univ i))
      linarith
    rw [Set.indicator_of_notMem hw]
    exact mul_nonneg (by norm_num) (sum_nonneg hn)
  have hh := integral_mono ((integrable_const _).indicator hm)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul 2) h
  rw [integral_indicator_const _ hm,integral_const_mul,
      integral_finsetSum _ (fun i _ => hi i),smul_eq_mul,mul_one] at hh
  have hx := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hx
  linarith


/-- The probability statement for prescribed words, with a seed failure
probability and a separate cost for each remaining layer. -/
theorem prescribed_word (p : Ω → Word ι → ℝ)
    (hp : ∀ᵐ ω ∂μ, ∀ x, 0 ≤ p ω x) (hf : ∀ᵐ ω ∂μ, fair (p ω))
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 < τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hs : ∀ l, n l * (2 ^ Fintype.card ι * τ (l+1)) ≤ τ l / 2)
    (η : ℝ)
    (hi : ∀ l, ∀ z ∈ tests ι, Integrable (fun ω => wordTest (p ω) τ n l z) μ)
    (hb : ∀ l < Fintype.card ι - 2, ∀ z ∈ tests ι,
      (∫ ω, wordTest (p ω) τ n l z ∂μ) ≤ η)
    (hU : MeasurableSet {ω | ¬ unpredictable (p ω) e})
    (hB : MeasurableSet {ω | (heavy (p ω) (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι}) :
    μ.real {ω | (heavy (p ω) (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι} ≤
      μ.real {ω | ¬ unpredictable (p ω) e} + ((Fintype.card ι - 2 : ℕ):ℝ) * ((tests ι).card * η) := by
  let U := {ω | ¬ unpredictable (p ω) e}
  let B := {ω | (heavy (p ω) (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι}
  have hu := (integrable_const (μ:=μ) (1:ℝ)).indicator hU
  have hc : Integrable (fun ω => penalty (p ω) τ n) μ :=
    integrable_finsetSum _ (fun l _ => integrable_finsetSum _ (hi l))
  have h : B.indicator (fun _ => (1:ℝ)) ≤ᵐ[μ]
      U.indicator (fun _ => (1:ℝ)) + (fun ω => penalty (p ω) τ n) := by
    filter_upwards [hp,hf] with ω hp' hf'
    have hpos : 0 ≤ penalty (p ω) τ n := by
      refine sum_nonneg fun l _ => sum_nonneg fun z _ => ?_
      have := ht l
      unfold wordTest defect
      positivity
    simp only [Pi.add_apply,Set.indicator]
    split_ifs with h1 h2 h3
    · linarith
    · have h' : unpredictable (p ω) e := not_not.mp h2
      simpa using penalty_large hp' hf' h' hk τ n ht hm hn he hs h1
    · linarith
    · linarith
  have hh := integral_mono_ae ((integrable_const _).indicator hB) (hu.add hc) h
  simp only [Pi.add_apply] at hh
  rw [integral_add hu hc,integral_indicator_const _ hU,integral_indicator_const _ hB,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
  exact hh.trans (add_le_add_right (penalty_mean p τ n η hi hb) _)

end
end LocalPrediction
end
