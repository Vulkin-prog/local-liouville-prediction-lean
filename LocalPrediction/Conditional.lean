module

public import LocalPrediction.Isotropy
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Conditional union tests and balance -/
open Finset MeasureTheory Filter
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Single conditional test shared by the rectangle and exact prediction arguments. -/
theorem conditional_test {J : Type} [Fintype J] (m : MeasurableSpace Ω)
    (F Z : Ω → ℝ) (D : J → Ω → ℝ) (d : Ω → ℝ)
    (hf : Integrable F μ) (hz : Integrable Z μ) (hd : ∀ i, Integrable (D i) μ)
    (hn : ∀ ω, 0 ≤ Z ω) (ht : ∀ ω, F ω ≤ Z ω + ∑ i, D i ω)
    (he : ∀ i, μ[D i | m] =ᵐ[μ] d) :
    ∀ᵐ ω ∂μ, max (μ[F | m] ω - (Fintype.card J : ℝ) * d ω) 0 ≤ μ[Z | m] ω := by
  have hs : Integrable (∑ i, D i) μ := integrable_finsetSum' _ fun i _ => hd i
  have hh : F ≤ᵐ[μ] Z + ∑ i, D i := ae_of_all μ fun ω => by
    simpa [sum_apply] using ht ω
  filter_upwards [condExp_mono (m:=m) hf (hz.add hs) hh,condExp_add hz hs m,
    condExp_finsetSum (s:=univ) (f:=D) (fun i _ => hd i) m,ae_all_iff.mpr he,
    condExp_nonneg (m:=m) (show 0 ≤ᵐ[μ] Z from ae_of_all μ hn)] with ω h1 h2 h3 h4 h5
  apply max_le _ h5
  change μ[F | m] ω ≤ μ[Z + ∑ i, D i | m] ω at h1
  rw [h2,Pi.add_apply,h3] at h1
  simp only [Finset.sum_apply] at h1
  have he' : (∑ i, μ[D i | m] ω) = ∑ _i : J, d ω := sum_congr rfl fun i _ => h4 i
  rw [he',sum_const,card_univ,nsmul_eq_mul] at h1
  linarith

/-- Lemma 4.1 on one grid point, conditional on the invariant information.
A countable class of tables suffices. No measurable tie-breaking rule is needed. -/
theorem exact_test [IsProbabilityMeasure μ] {I J : Type} [Countable I] [Fintype J]
    (hm : m ≤ m₀) (Z : Ω → ℝ) (D : I → J → Ω → ℝ) (d : I → Ω → ℝ) (e : Ω → ℝ)
    (hz : Integrable Z μ) (hd : ∀ i j, Integrable (D i j) μ) (hn : ∀ ω, 0 ≤ Z ω)
    (ht : ∀ i ω, 1 ≤ Z ω + ∑ j, D i j ω)
    (he : ∀ i j, μ[D i j | m] =ᵐ[μ] d i)
    (ho : ∀ᵐ ω ∂μ, ∃ i, d i ω = e ω) :
    (∫ ω, max (1 - (Fintype.card J : ℝ) * e ω) 0 ∂μ) ≤ ∫ ω, Z ω ∂μ := by
  have hh (i : I) := conditional_test m (fun _ => 1) Z (D i) (d i)
    (integrable_const _) hz (hd i) hn (ht i) (he i)
  rw [← integral_condExp (f:=Z) hm]
  apply integral_mono_of_nonneg (ae_of_all μ fun _ => le_max_right _ _) integrable_condExp
  filter_upwards [ae_all_iff.mpr hh,ho] with ω h hx
  obtain ⟨i,hi⟩ := hx
  specialize h i
  rw [condExp_const hm,hi] at h
  exact h

theorem conditional_abs [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ ω, |μ[f | m] ω| ∂μ) ≤ ∫ ω, |f ω| ∂μ := by
  have hh : (fun ω => |μ[f | m] ω|) ≤ᵐ[μ] μ[fun ω => |f ω| | m] := by
    filter_upwards [condExp_mono (m:=m) hf hf.abs (ae_of_all μ fun ω => le_abs_self _),
      condExp_mono (m:=m) hf.neg hf.abs (ae_of_all μ fun ω => neg_le_abs _),
      condExp_neg (μ:=μ) f m] with ω h1 h2 h3
    rw [h3] at h2
    exact abs_le'.mpr ⟨h1,h2⟩
  exact (integral_mono_ae integrable_condExp.abs integrable_condExp hh).trans_eq (integral_condExp hm)

/-- Conditional mean vanishes from pairwise orthogonality and equal conditional
means at each time. This gives the array part of Corollary 2.2. -/
theorem balance [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (X : ℕ → Ω → ℝ) (C : Ω → ℝ) (hi : ∀ i, Integrable (X i) μ)
    (ho : iso μ (fun ω i => X i ω)) (he : ∀ i, μ[X i | m] =ᵐ[μ] C) :
    C =ᵐ[μ] 0 := by
  have hC : Integrable C μ := integrable_condExp.congr (he 0)
  let L := ∫ ω, |C ω| ∂μ
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have bound (H : ℕ) (t : ℝ) (ht : 0 < t) : 2*t*(H*L) ≤ H + t^2 := by
    let Y (i : Fin H) := X i.val
    let S := ∑ i, Y i
    have hS : Integrable S μ := integrable_finsetSum' _ fun i _ => hi i.val
    have hE : μ[S | m] =ᵐ[μ] fun ω => (H:ℝ) * C ω := by
      filter_upwards [condExp_finsetSum (s:=univ) (f:=Y) (fun i _ => hi i.val) m,
        ae_all_iff.mpr he] with ω h1 h2
      unfold S
      rw [h1]
      simp [Finset.sum_apply,Y,h2]
    have h1 := conditional_abs hm hS
    have h2 : (∫ ω, |μ[S | m] ω| ∂μ) = H*L := by
      rw [integral_congr_ae (show (fun ω => |μ[S | m] ω|) =ᵐ[μ] (fun ω => |(H:ℝ)*C ω|) from
        hE.fun_comp (fun a => |a|))]
      simp [abs_mul,integral_const_mul,L]
    rw [h2] at h1
    have hY : iso μ (fun ω i => Y i ω) := by
      intro i j
      by_cases hj : i = j <;> simpa [Y,hj,Fin.val_inj] using ho i.val j.val
    have hs := square_test hY (fun _ => 1)
    have hh : Integrable (fun ω => (S ω)^2) μ ∧ (∫ ω, (S ω)^2 ∂μ) = H := by
      simpa [S,sum_apply] using hs
    apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*t by positivity)).trans
    rw [← integral_const_mul]
    have hu : (fun ω => 2*t*|S ω|) ≤ (fun ω => (S ω)^2) + (fun _ => t^2) := by
      intro ω
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (t - |S ω|),sq_abs (S ω)]
    have hk := integral_mono (hS.abs.const_mul (2*t)) (hh.1.add (integrable_const _)) hu
    simp only [Pi.add_apply] at hk
    rw [integral_add hh.1 (integrable_const _),hh.2] at hk
    simpa using hk
  have hzero : L = 0 := by
    by_contra ne
    have hp : 0 < L := lt_of_le_of_ne hL (Ne.symm ne)
    obtain ⟨H,hH⟩ := exists_nat_gt ((1/L)^2)
    have hb := bound H (1/L) (by positivity)
    rw [show 2*(1/L)*(H*L)=2*H by field_simp] at hb
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ => abs_nonneg _) hC.abs).mp hzero
  filter_upwards [hz] with ω hx
  exact abs_eq_zero.mp hx

end
end LocalPrediction
end
