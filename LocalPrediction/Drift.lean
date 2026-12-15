module

public import LocalPrediction.BasisData
public import LocalPrediction.LocalProduct

/-! # One change of block label and one change of weight -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {u v : ℕ} {f s : ℕ → ℝ}

theorem harm_mono {f g : ℕ → ℝ} (h : ∀ n∈Ico u v, f n ≤ g n) :
    harm u v f ≤ harm u v g :=
  sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n hn) (by positivity)

theorem harm_add (u v : ℕ) (f g : ℕ → ℝ) :
    harm u v (fun n => f n + g n) = harm u v f + harm u v g := by
  simp [harm,add_div,sum_add_distrib]

theorem harm_scale (u v : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    harm u v (fun n => a*f n) = a * harm u v f := by
  simp [harm,mul_div_assoc,mul_sum]

theorem harm_const (u v : ℕ) (a : ℝ) : harm u v (fun _ => a) = a*volume u v := by
  simpa [volume] using harm_scale u v a (fun _ => 1)

theorem harm_rows {ι : Type} (I : Finset ι) (f : ι → ℕ → ℝ) (u v : ℕ) :
    harm u v (fun n => ∑ j∈I, f j n) = ∑ j∈I, harm u v (f j) := by
  simp only [harm,sum_div]
  rw [sum_comm]

theorem seam_nonneg (u v : ℕ) (b : ℕ → ℕ) : 0 ≤ seams u v b := by
  unfold seams harm
  refine sum_nonneg fun n _ => div_nonneg ?_ (by positivity)
  dsimp only
  split <;> norm_num

/-- Add one to the observable before telescoping. The whole harmonic
translation error is then charged to the first site. -/
theorem harm_translate (hu : 0<u) (hv : u≤v) (hf : ∀ n, 0<n → |f n| ≤ 1) :
    harm u v f ≤ harm u v (fun n => f (n+1)) + 2/u := by
  let g (i : ℕ) := (1+f i)/i
  have he : harm u v f - harm u v (fun n => f (n+1)) ≤
      -(∑ i ∈ Ico u v, (g (i+1)-g i)) := by
    rw [harm,harm,← sum_sub_distrib,← sum_neg_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' := hu.trans_le (mem_Ico.mp hi).1
    have hh := div_le_div_of_nonneg_left
      (by linarith [(abs_le.mp (hf (i+1) (by omega))).1] : 0≤1+f (i+1))
      (by positivity : 0<(i:ℝ)) (by exact_mod_cast Nat.le_succ i : (i:ℝ)≤↑(i+1:ℕ))
    unfold g
    simp only [add_div] at hh ⊢
    linarith
  rw [sum_Ico_sub g hv] at he
  have hg : g u ≤ 2/u :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hf u hu)).2]) (by positivity)
  have hg' : 0≤g v :=
    div_nonneg (by linarith [(abs_le.mp (hf v (hu.trans_le hv))).1]) (by positivity)
  linarith

theorem step_score (hu : 0<u) (hv : u≤v) (hf : ∀ n, 0<n → |f n| ≤ 1)
    (hs : signs s) (b : ℕ → ℕ) (hc : ∀ n, b n=b (n+1) → s n=s (n+1)) :
    score u v s f ≤ score u v s (fun n => f (n+1)) + (2/u + 2*seams u v b) := by
  have hh := harm_translate (f:=fun n => s n*f n) hu hv
    (fun n hn => by rw [abs_mul,hs n hn,one_mul];exact hf n hn)
  have hi : harm u v (fun n => s (n+1)*f (n+1)) ≤
      harm u v (fun n => s n*f (n+1) + 2*(if b n=b (n+1) then 0 else 1)) := by
    apply harm_mono
    intro n hn
    split
    · next e => simp [hc n e]
    have hz (m) (hm : 0<m) : |s m*f (n+1)| ≤ 1 := by
      rw [abs_mul,hs m hm,one_mul];exact hf _ (by omega)
    linarith [(abs_le.mp (hz n (hu.trans_le (mem_Ico.mp hn).1))).1,
      (abs_le.mp (hz (n+1) (by omega))).2]
  rw [harm_add,harm_scale] at hi
  unfold score seams
  linarith

theorem score_translate (hu : 0<u) (hv : u≤v) (hf : ∀ n, 0<n → |f n| ≤ 1)
    (hs : signs s) (b : ℕ → ℕ) (hc : ∀ n, b n=b (n+1) → s n=s (n+1)) (t : ℕ) :
    score u v s f ≤ score u v s (fun n => f (n+t)) + t*(2/u + 2*seams u v b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := step_score (f:=fun n => f (n+t)) hu hv
      (fun n hn => hf (n+t) (by omega)) hs b hc
    simp only [Nat.cast_succ,show ∀ n : ℕ, n+1+t=n+(t+1) from fun n => by omega] at he ⊢
    linarith

end
end LocalPrediction
end
