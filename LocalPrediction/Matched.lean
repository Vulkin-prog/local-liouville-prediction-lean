module

public import LocalPrediction.BasisData
public import LocalPrediction.AllWords

/-! # All-coordinate matching and product tests -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}

theorem strict_cost (p : Word ι → ℝ) (i : ι) : |strictMass p i-1| ≤ 2*spread p := by
  let e : Word ι ≃ Word ι := ⟨turn i, turn i,turn_turn i,turn_turn i⟩
  let d (w : Word ι) := |p w-flat w|
  have he : (∑ w, (d w+d (e w))) = 2*spread p := by
    rw [sum_add_distrib,e.sum_comp,two_mul]; rfl
  rw [strictMass,← he,← flat_sum (ι:=ι),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  change |min (p w) (p (turn i w))-flat w| ≤ |p w-flat w|+|p (turn i w)-flat w|
  rcases le_total (p w) (p (turn i w)) with h|h
  · rw [min_eq_left h];exact le_add_of_nonneg_right (abs_nonneg _)
  rw [min_eq_right h];exact le_add_of_nonneg_left (abs_nonneg _)

theorem worst_cost [Nonempty ι] (p : Word ι → ℝ) :
    |worstMass p-1| ≤ 2*spread p := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (strictMass p)
  rw [worstMass,hi]
  exact strict_cost p i

theorem worst_flat [Nonempty ι] : worstMass (flat (ι:=ι)) = 1 := by
  have h := worst_cost (flat (ι:=ι))
  simp [spread] at h
  exact sub_eq_zero.mp h

theorem bias_zero [Nonempty ι] :
    (∑ w : Word ι, flat w * ∏ j, sign (w j)) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e : Word ι ≃ Word ι := ⟨turn i,turn i,turn_turn i,turn_turn i⟩
  let d (w : Word ι) := flat w * ∏ j, sign (w j)
  have he (w : Word ι) : d (e w) = -d w := by
    change flat w * (∏ j, sign (turn i w j)) = -(flat w * ∏ j, sign (w j))
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => sign (w j)) (mem_univ i)]
    have hh : (∏ j∈univ.erase i, sign (turn i w j)) = ∏ j∈univ.erase i, sign (w j) :=
      prod_congr rfl fun j hj => by simp [turn,(mem_erase.mp hj).1]
    rw [hh]
    have hs : sign (turn i w i) = -sign (w i) := by cases h : w i <;> simp [turn,sign,h]
    rw [hs]; ring
  have hu := e.sum_comp d
  simp only [he,sum_neg_distrib] at hu
  change ∑ w,d w = 0
  linarith

theorem bias_cost [Nonempty ι] (p : Word ι → ℝ) : jointBias p ≤ spread p := by
  unfold jointBias
  rw [← sub_zero (∑ w, _),← bias_zero (ι:=ι),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun w _ => ?_
  rw [← sub_mul,abs_mul,Finset.abs_prod]
  have hx (i : ι) : |sign (w i)| = 1 := by unfold sign;split <;> simp
  simp only [hx,prod_const_one,mul_one,le_refl]

/-- All nonempty product biases vanish and the mean of the worst strict
matched fraction tends to one. The latter costs no relaxation of the context. -/
theorem matching_limits [Nonempty ι] (hb : sparseSeams U V B) (ha : balancedRows U V a) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) jointBias) atTop (𝓝 0) ∧
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) worstMass) atTop (𝓝 1) := by
  have hx := spread_limit hb ha
  have hz : jointBias (flat (ι:=ι)) = 0 := by rw [jointBias,bias_zero,abs_zero]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hb.1,hb.2.1.eventually_gt_atTop 0,hx.eventually (gt_mem_nhds he)] with m h ht hu
    have hh := test_estimate a (B m) h.1 ht jointBias 0 1 (fun p => by
      rw [hz,sub_zero,zero_add,one_mul,abs_of_nonneg (show 0≤jointBias p from abs_nonneg _)]
      exact bias_cost p)
    rw [hz,zero_add,one_mul] at hh
    rw [Real.dist_eq];exact hh.trans_lt hu
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hb.1,hb.2.1.eventually_gt_atTop 0,hx.eventually (gt_mem_nhds (half_pos he))]
    with m h ht hu
  have hh := test_estimate a (B m) h.1 ht worstMass 0 2 (fun p => by
    rw [worst_flat,zero_add];exact worst_cost p)
  rw [worst_flat,zero_add] at hh
  rw [Real.dist_eq];exact hh.trans_lt (by linarith)

end
end LocalPrediction
end
