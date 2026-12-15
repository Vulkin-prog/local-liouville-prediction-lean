module

public import LocalPrediction.BasisData
public import LocalPrediction.Drift

/-! # Sparse translates and deterministic block policies -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {u v M : ℕ} {f s : ℕ → ℝ} {T : ℕ → ℕ}

theorem bank_energy (hu : 0<u) (hM : 0<M) (hw : 0≤volume u v)
    (hf : ∀ n, 0<n → |f n| ≤ 1)
    (hc : ∀ i∈range M, ∀ j∈range M, i≠j →
      harm u v (fun n => f (n+T i)*f (n+T j)) ≤ volume u v/M) :
    harm u v (fun n => (bank M T f n)^2) ≤ 2*M*volume u v := by
  have he : harm u v (fun n => (bank M T f n)^2) =
      ∑ i∈range M, ∑ j∈range M, harm u v (fun n => f (n+T i)*f (n+T j)) := by
    simp only [bank,sq,sum_mul]
    simp only [mul_sum]
    rw [harm_rows (range M) (fun i n => ∑ j∈range M, f (n+T i)*f (n+T j))]
    refine sum_congr rfl fun i _ => ?_
    exact harm_rows (range M) (fun j n => f (n+T i)*f (n+T j)) u v
  rw [he]
  refine (sum_le_card_nsmul _ _ (2*volume u v) ?_).trans (by
    rw [card_range,nsmul_eq_mul];exact le_of_eq (by ring))
  intro i hi
  have he' : (∑ j∈range M,
      ((if j=i then volume u v else 0) + volume u v/(M:ℝ))) = 2*volume u v := by
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hi,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  rw [← he']
  refine sum_le_sum fun j hj => ?_
  split
  · next e =>
    subst j
    apply le_trans _ (le_add_of_nonneg_right (div_nonneg hw (by positivity)))
    conv_rhs => rw [← one_mul (volume u v),← harm_const]
    apply harm_mono
    intro n hn
    have ht := hu.trans_le (mem_Ico.mp hn).1
    have hh := abs_le.mp (hf (n+T i) (by omega))
    nlinarith [hh.1,hh.2]
  · next h => simpa only [zero_add] using hc i hi j hj (Ne.symm h)

theorem bank_score (hu : 0<u) (hs : signs s) (M : ℕ) (T : ℕ → ℕ)
    (f : ℕ → ℝ) (x : ℝ) :
    2*x*(∑ i∈range M, score u v s (fun n => f (n+T i))) ≤
      harm u v (fun n => (bank M T f n)^2) + x^2*volume u v := by
  have he : harm u v (fun n => s n*bank M T f n) =
      ∑ i∈range M, score u v s (fun n => f (n+T i)) := by
    simp only [bank,mul_sum]
    exact harm_rows (range M) (fun i n => s n*f (n+T i)) u v
  rw [← he,← harm_scale,← harm_const,← harm_add]
  apply harm_mono
  intro n hn
  have hx := unit_sq (hs n (hu.trans_le (mem_Ico.mp hn).1))
  have hz := sq_nonneg (bank M T f n-x*s n)
  nlinarith [congrArg (fun y : ℝ => x^2*y) hx]

/-- A one-sided correlation bound suffices. There is no independence assumption
on the choice of the labels or on the choice of the predicting rule. -/
theorem local_bank (hu : 0<u) (hv : u≤v) (hM : 0<M) (hw : 0≤volume u v)
    (hf : ∀ n, 0<n → |f n| ≤ 1) (b : ℕ → ℕ)
    (hc : ∀ i∈range M, ∀ j∈range M, i≠j →
      harm u v (fun n => f (n+T i)*f (n+T j)) ≤ volume u v/M)
    {ε : ℝ} (he : 0<ε) (hm : 8 ≤ ε^2 * M)
    (hb : ∀ i∈range M, T i*(2/(u:ℝ) + 2*seams u v b) ≤ ε/2 * volume u v) :
    localSum u v b f ≤ ε*volume u v := by
  let s := policy u v b f
  have hs : signs s := policy_signs _ _ _ _
  have hl (n : ℕ) (h : b n=b (n+1)) : s n=s (n+1) := by simp [s,policy,h]
  let x := ε/2*M
  have hx : 0<x := by unfold x;positivity
  have h₁ := bank_energy hu hM hw hf hc
  have h₂ := bank_score (v:=v) hu hs M T f x
  have hm' : 2*(M:ℝ) ≤ x^2 := by
    unfold x; linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) M)]
  have hi : ∑ i∈range M, score u v s (fun n => f (n+T i)) ≤ x*volume u v := by
    apply le_of_mul_le_mul_left _ (show 0<2*x by positivity)
    linarith [mul_le_mul_of_nonneg_right hm' hw]
  have h₃ : ∑ _i∈range M, (score u v s f - ε/2 * volume u v) ≤
      ∑ i∈range M, score u v s (fun n => f (n+T i)) := by
    refine sum_le_sum fun i hi => ?_
    linarith [score_translate hu hv hf hs b hl (T i),hb i hi]
  rw [sum_const,card_range,nsmul_eq_mul,show score u v s f = _ from own_score u v b f] at h₃
  apply le_of_mul_le_mul_left _ (show 0<(M:ℝ) by positivity)
  unfold x at hi
  linarith only [hi,h₃]

end
end LocalPrediction
end
