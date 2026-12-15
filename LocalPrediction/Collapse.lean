module

public import LocalPrediction.BasisData
public import LocalPrediction.BlockLaws

/-! # Concentration of the entire local law at independent fair signs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}

theorem unit_entry (a : ℕ → Word ι) (w : Word ι) (n : ℕ) : |hit a w n-flat w| ≤ 1 := by
  have hl : 0≤flat w := by unfold flat; positivity
  have hu : flat w ≤ 1 := by
    rw [← flat_sum (ι:=ι)]
    exact single_le_sum (f:=fun x => flat x) (fun x _ => by unfold flat;positivity) (mem_univ w)
  unfold hit
  split <;> rw [abs_le] <;> constructor <;> linarith

/-- Convergence in mean total variation, with a factor two in the definition. -/
theorem spread_limit (hb : sparseSeams U V B) (ha : balancedRows U V a) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) spread) atTop (𝓝 0) := by
  have h (w : Word ι) (_ : w∈univ) : Tendsto (fun m => localSum (U m) (V m)
      (B m) (fun n => hit a w n-flat w) / volume (U m) (V m)) atTop (𝓝 0) := by
    obtain ⟨T,hT⟩ := ha w
    exact local_vanish hb (fun n _ => unit_entry a w n) T hT
  have ht := tendsto_finsetSum univ h
  rw [sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hb.1] with m hm
  exact (spread_identity a hm.1 _ _).symm

theorem test_estimate {u v : ℕ} (a : ℕ → Word ι) (b : ℕ → ℕ)
    (hu : 0<u) (hv : 0<volume u v) (g : (Word ι → ℝ) → ℝ) (x y : ℝ)
    (h : ∀ p, |g p-g flat| ≤ x+y*spread p) :
    |sampleBlocks a u v b g - g flat| ≤ x+y*sampleBlocks a u v b spread := by
  have he : ∑ j∈(Ico u v).image b, blockMass u v b j * g flat = volume u v*g flat := by
    rw [← sum_mul,mass_sum]
  unfold sampleBlocks
  rw [div_sub' hv.ne',← he,← sum_sub_distrib,abs_div,abs_of_pos hv,
    div_le_iff₀ hv]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j∈(Ico u v).image b, blockMass u v b j * (x+y*spread (blockLaw a u v b j)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul,abs_of_pos (mass_pos hu b hj)]
      exact mul_le_mul_of_nonneg_left (h _) (mass_pos hu b hj).le
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,mass_sum]
      rw [add_mul,mul_assoc y,div_mul_cancel₀ _ hv.ne',mul_sum]
      congr 1
      · ring
      exact sum_congr rfl fun j _ => by ring

/-- Weak convergence to the point mass. The test need only be continuous
at the fair law. No subsequence or independence of the cuts is required. -/
theorem test_limit (hb : sparseSeams U V B) (ha : balancedRows U V a)
    (g : (Word ι → ℝ) → ℝ) (hg : ContinuousAt g flat) (M : ℝ) (hm : ∀ p, |g p| ≤ M) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) g) atTop (𝓝 (g flat)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hg (ε/2) (half_pos he)
  have hm' := (abs_nonneg _).trans (hm flat)
  let C := 2*M/d
  have hc : 0≤C := by unfold C; positivity
  have hx (p : Word ι → ℝ) : |g p-g flat| ≤ ε/2+C*spread p := by
    rcases lt_or_ge (spread p) d with hl|hl
    · have hy : dist p flat < d := (dist_pi_lt_iff hd).mpr fun w => by
        rw [Real.dist_eq]; exact (entry_cost p w).trans_lt hl
      have hu := h hy
      rw [Real.dist_eq] at hu
      exact hu.le.trans (le_add_of_nonneg_right (mul_nonneg hc (spread_nonneg p)))
    have hz := mul_le_mul_of_nonneg_left hl hc
    rw [show C*d=2*M by unfold C; field_simp] at hz
    linarith [abs_sub (g p) (g flat),hm p,hm flat]
  have ht := (spread_limit hb ha).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hb.1,hb.2.1.eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (half_pos he))]
    with m h₁ h₂ h₃
  rw [Real.dist_eq]
  exact (test_estimate a (B m) h₁.1 h₂ g _ _ hx).trans_lt (by linarith)

/-- The mass of blocks failing any one of the simultaneous tests tends to zero. -/
theorem failure_limit (hb : sparseSeams U V B) (ha : balancedRows U V a) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) (failure ε)) atTop (𝓝 0) := by
  have hz (p : Word ι → ℝ) (h : dist p flat < ε/(Fintype.card (Word ι):ℝ)) : failure ε p=0 := by
    have hp : 0 < (Fintype.card (Word ι):ℝ) := by positivity
    have hs : spread p < ε := by
      have hh := (dist_pi_lt_iff (by positivity : 0 < ε/(Fintype.card (Word ι):ℝ))).mp h
      apply (sum_lt_sum_of_nonempty univ_nonempty (fun w _ => by
        rw [← Real.dist_eq]; exact hh w)).trans_le
      rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
    unfold failure
    split
    · next hh =>
      rcases hh with ⟨w,hw⟩|⟨i,P,hp',hw⟩
      · exact False.elim (hs.not_ge (hw.trans (entry_cost p w)))
      exact False.elim (hs.not_ge (hw.trans (error_cost p i P hp')))
    rfl
  have hf := hz flat (by rw [dist_self];positivity)
  have hc : ContinuousAt (failure (ι:=ι) ε) flat := by
    apply Metric.continuousAt_iff.mpr
    intro δ hd
    exact ⟨ε/(Fintype.card (Word ι):ℝ),by positivity,fun p hp => by rw [hz p hp,hf,dist_self];exact hd⟩
  have ht := test_limit hb ha _ hc 1 (fun p => by unfold failure;split <;> simp)
  rwa [hf] at ht

end
end LocalPrediction
end
