module

public import LocalPrediction.SeparatedRows

/-! # A sparse-cut local theorem for bounded observables -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
@[expose] public section


variable {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {f : ℕ → ℝ}

theorem small_drift (hb : sparseSeams U V B) (t : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ m in atTop, (t:ℝ)*(2/(U m:ℝ)+2*seams (U m) (V m) (B m)) ≤
      ε/2*volume (U m) (V m) := by
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hb.2.1).add
    (hb.2.2.const_mul 2)
  have hh := h.const_mul (t:ℝ)
  simp only [mul_zero,add_zero] at hh
  filter_upwards [hb.1,hb.2.1.eventually_gt_atTop 0,hh.eventually (gt_mem_nhds (half_pos he))]
    with m hm h₁ h₂
  have h₃ : 2/(U m:ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hm.1)
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,div_lt_iff₀ h₁] at h₂
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) t)]

/-- Asymptotic decorrelation of a fixed bank of arbitrary size suffices,
even if a rule selects block labels after seeing every entry. -/
theorem local_vanish (hb : sparseSeams U V B) (hf : ∀ n, 0<n → |f n| ≤ 1)
    (T : ℕ → ℕ)
    (hc : ∀ i j : ℕ, i≠j → Tendsto (fun m => harm (U m) (V m)
      (fun n => f (n+T i)*f (n+T j)) / volume (U m) (V m)) atTop (𝓝 0)) :
    Tendsto (fun m => localSum (U m) (V m) (B m) f / volume (U m) (V m)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/2
  have hd : 0<δ := half_pos he
  obtain ⟨M,hm⟩ := exists_nat_gt (8/δ^2)
  have hM : 0<M := by exact_mod_cast lt_trans (by positivity : (0:ℝ)<8/δ^2) hm
  have hm' : 8 ≤ δ^2*M := ((div_lt_iff₀' (by positivity)).mp hm).le
  have hx : ∀ᶠ m in atTop, ∀ i∈range M, ∀ j∈range M, i≠j →
      harm (U m) (V m) (fun n => f (n+T i)*f (n+T j)) ≤ volume (U m) (V m)/M := by
    refine (eventually_all_finset _).mpr fun i _ =>
      (eventually_all_finset _).mpr fun j _ => ?_
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    filter_upwards [hb.2.1.eventually_gt_atTop 0,(hc i j hij).eventually (gt_mem_nhds
      (by positivity : 0<1/(M:ℝ)))] with m hv h
    intro _
    rw [div_lt_iff₀ hv,div_mul_eq_mul_div,one_mul] at h
    exact h.le
  have hu := (eventually_all_finset (range M)).mpr fun i _ => small_drift hb (T i) hd
  filter_upwards [hb.1,hb.2.1.eventually_gt_atTop 0,hx,hu] with m h hv hc' hu'
  have hh := local_bank h.1 h.2.le hM hv.le hf (B m) hc' hd hm' hu'
  have hn : 0≤localSum (U m) (V m) (B m) f := by
    unfold localSum; exact sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hn hv.le),div_lt_iff₀ hv]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hv)

/-- Ordinary indicator covariance, centred at a common target. -/
theorem centered_product {u v : ℕ} (x y : ℕ → ℝ) (p : ℝ) :
    harm u v (fun n => (x n-p)*(y n-p)) =
      harm u v (fun n => x n*y n) + (-p)*harm u v x + (-p)*harm u v y +
      p^2*volume u v := by
  rw [← harm_scale,← harm_scale,← harm_const,← harm_add,← harm_add,← harm_add]
  congr 1
  ext n
  ring

theorem centered_limit (hb : sparseSeams U V B) (x y : ℕ → ℝ) (p : ℝ)
    (hx : Tendsto (fun m => harm (U m) (V m) x / volume (U m) (V m)) atTop (𝓝 p))
    (hy : Tendsto (fun m => harm (U m) (V m) y / volume (U m) (V m)) atTop (𝓝 p))
    (hz : Tendsto (fun m => harm (U m) (V m) (fun n => x n*y n) / volume (U m) (V m))
       atTop (𝓝 (p^2))) :
    Tendsto (fun m => harm (U m) (V m) (fun n => (x n-p)*(y n-p)) / volume (U m) (V m))
      atTop (𝓝 0) := by
  have hh := ((hz.add (hx.const_mul (-p))).add (hy.const_mul (-p))).add_const (p^2)
  rw [show p^2+-p*p+-p*p+p^2=0 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [hb.2.1.eventually_gt_atTop 0] with m hm
  rw [centered_product,add_div,add_div,add_div,mul_div_cancel_right₀ _ hm.ne',
    mul_div_assoc,mul_div_assoc]

end
end LocalPrediction
end
