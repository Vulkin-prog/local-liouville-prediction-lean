module

public import LocalPrediction.BasisData
public import LocalPrediction.Spectrum

/-! # Quadratic tests for an arbitrary law on sign arrays -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}

/-- The whole second-moment calculation needs just products of pairs. -/
theorem square_test [Fintype ι] {X : Ω → ι → ℝ} (h : iso μ X) (c : ι → ℝ) :
    Integrable (fun ω => (∑ i, c i * X ω i)^2) μ ∧
    (∫ ω, (∑ i, c i * X ω i)^2 ∂μ) = ∑ i, (c i)^2 := by
  let f (i j : ι) (ω : Ω) := (c i * c j) * (X ω i * X ω j)
  have hi (i j : ι) : Integrable (f i j) μ := (h i j).1.const_mul _
  have he (ω : Ω) : (∑ i, c i * X ω i)^2 = ∑ i, ∑ j, f i j ω := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp [f]
    ring
  have hz (i : ι) : Integrable (fun ω => ∑ j, f i j ω) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hz i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hz i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp [f, integral_const_mul, (h _ _).2, mul_ite, sq]

theorem column_length (s T : ℕ) (a : ℕ → Bool) :
    inner ℝ (column s T a) (column s T a) = T := by
  have he (x : Bool) : sign x ^ 2 = 1 := by cases x <;> norm_num [sign]
  rw [PiLp.inner_apply]
  simp [column,he]

theorem energy_ge (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    (y : EuclideanSpace ℝ (Fin T)) : 0 ≤ energy V y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_eq (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    {y : EuclideanSpace ℝ (Fin T)} (hy : y ∈ V) : energy V y = inner ℝ y y := by
  let z : V := ⟨y,hy⟩
  let b := stdOrthonormalBasis ℝ V
  have he := b.sum_inner_mul_inner z z
  apply Eq.trans _ ((congrArg id he).trans (Submodule.coe_inner V z z))
  refine sum_congr rfl fun i _ => ?_
  change (inner ℝ (b i : EuclideanSpace ℝ (Fin T)) (z : EuclideanSpace ℝ (Fin T)))^2 = _
  rw [← Submodule.coe_inner V,real_inner_comm z, sq]

theorem energy_mean (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    (Y : Ω → EuclideanSpace ℝ (Fin T)) (h : iso μ (fun ω => (Y ω).ofLp)) :
    Integrable (fun ω => energy V (Y ω)) μ ∧
    (∫ ω, energy V (Y ω) ∂μ) = Module.finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ V
  let u (i : Fin (Module.finrank ℝ V)) := (b i : EuclideanSpace ℝ (Fin T))
  have hs (i : Fin (Module.finrank ℝ V)) :
      Integrable (fun ω => (inner ℝ (u i) (Y ω))^2) μ ∧
      (∫ ω, (inner ℝ (u i) (Y ω))^2 ∂μ) = 1 := by
    have hh : inner ℝ (u i) (u i) = 1 := by
      change inner ℝ (b i : EuclideanSpace ℝ (Fin T)) (b i : EuclideanSpace ℝ (Fin T)) = _
      rw [← Submodule.coe_inner V,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
    simp only [PiLp.inner_apply,Real.inner_apply] at hh ⊢
    exact ⟨(square_test h (u i).ofLp).1, (square_test h (u i).ofLp).2.trans (by simpa [sq] using hh)⟩
  unfold energy
  refine ⟨integrable_finsetSum _ (fun i _ => (hs i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hs i).1)]
  trans ∑ _i : Fin (Module.finrank ℝ V), (1:ℝ)
  · exact sum_congr rfl fun i _ => (hs i).2
  simp

/-- Improved bound for the mean proportion of exact grid points.
There is no independence hypothesis and no finite-support restriction on μ. -/
theorem prediction_bound [IsProbabilityMeasure μ] {a : Ω → ℕ → Bool} {P W N : ℕ}
    (Z : Ω → ℝ) (α : ℝ) (ha : 0 ≤ α) (hi : Integrable Z μ) (hz : ∀ ω, Z ω ≤ 1)
    (ht : 0 < T) (hp : 2^W ≤ P) (hn : P - 1 + T ≤ N)
    (hm : ∀ ω, α ≤ Z ω → memory (a ω) W N)
    (ho : iso μ (fun ω => (column (P-1) T (a ω)).ofLp)) :
    (∫ ω, Z ω ∂μ) ≤ α + (budget P : ℝ) / T := by
  let V := LinearMap.range (synthesis P T)
  let Y (ω : Ω) := column (P-1) T (a ω)
  have he := energy_mean V Y ho
  have hT : (0:ℝ) < T := by positivity
  have hu : (fun ω => Z ω) ≤ (fun ω => α + energy V (Y ω) / T) := by
    intro ω
    dsimp only
    by_cases h : α ≤ Z ω
    · obtain ⟨p,hp',hr⟩ := periodic_tail (hm ω h) hp hn
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hp'
      have hy : Y ω ∈ V := periodic_range hr (by omega) h2
      rw [energy_eq V hy]
      dsimp only [Y]
      rw [column_length,div_self hT.ne']
      linarith [hz ω]
    exact (le_of_not_ge h).trans (le_add_of_nonneg_right (div_nonneg (energy_ge ..) hT.le))
  have hx := integral_mono hi ((integrable_const α).add (he.1.div_const T)) hu
  simp only [Pi.add_apply] at hx
  rw [integral_add (integrable_const α) (he.1.div_const T),integral_const,
      integral_div,he.2] at hx
  simp only [probReal_univ,one_smul] at hx
  exact hx.trans (add_le_add_right (div_le_div_of_nonneg_right
    (by exact_mod_cast period_rank P T) hT.le) α)

end
end LocalPrediction
end
