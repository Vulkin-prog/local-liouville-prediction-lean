module

public import LocalPrediction.BasisData
public import LocalPrediction.Harmonic

/-! # The two descendants and the finite harmonic product bound -/
open Finset
noncomputable section
namespace LocalPrediction
public section

variable {u v n : ℕ} {f s : ℕ → ℝ}

theorem actual_signs : signs liouville := by
  intro n hn
  simp [liouville,ArithmeticFunction.liouville_apply hn.ne',abs_pow]

theorem actual_double (n : ℕ) : liouville (2*n) = liouville 2 * liouville n := by
  simp [liouville,ArithmeticFunction.liouville_apply_mul]

theorem four_signs (hf : signs f) : signs (quartic f) := by
  intro n hn
  simp only [quartic,abs_mul,hf n hn,hf (n+1) (by omega),hf (3*n+1) (by omega),
    hf (3*n+2) (by omega),one_mul]

theorem unit_sq {a : ℝ} (h : |a| = 1) : a^2 = 1 := by rw [← sq_abs,h,one_pow]

/-- The dyadic identity only uses a constant sign upon doubling. -/
theorem descendants (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i) (hn : 0 < n) :
    quartic f n * quartic f (2*n) * quartic f (2*n+1) = pair f n := by
  calc
    _ = (quartic f n)^2 * ((f 2)^2)^2 * (f (2*n+1))^2 * pair f n := by
      unfold quartic pair
      rw [show 3*(2*n)+1 = 6*n+1 by omega,show 3*(2*n)+2 = 2*(3*n+1) by omega,
          show 3*(2*n+1)+1 = 2*(3*n+2) by omega,show 3*(2*n+1)+2 = 6*n+5 by omega,
          show 2*n+1+1 = 2*(n+1) by omega,hd n,hd (n+1),hd (3*n+1),hd (3*n+2)]
      ring
    _ = _ := by
      rw [unit_sq (four_signs hf n hn),unit_sq (hf 2 (by omega)),
        unit_sq (hf (2*n+1) (by omega))]
      ring

theorem signed_distance {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) :
    |x-y| = 1-x*y := by
  rcases (abs_eq (by norm_num)).mp hx with rfl|rfl <;>
    rcases (abs_eq (by norm_num)).mp hy with rfl|rfl <;> norm_num

theorem bounded_miss {C : ℕ → ℝ} (hs : signs s) (hC : signs C) :
    ∀ n, 0 < n → 0 ≤ miss s C n ∧ miss s C n ≤ 2 := by
  intro n hn
  have hh : |s n * C n| = 1 := by rw [abs_mul,hs n hn,hC n hn,one_mul]
  unfold miss
  rcases (abs_eq (by norm_num)).mp hh with h|h <;> constructor <;> linarith

theorem child_step (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i)
    (hs : signs s) (hn : 0 < n) :
    s n * quartic f n ≤ s n * pair f n +
      (miss s (quartic f) (2*n) + miss s (quartic f) (2*n+1)) +
      |s (2*n) - s (2*n+1)| := by
  have hC := four_signs hf
  have he : |s n * quartic f n - s n * pair f n| =
      |quartic f (2*n) - quartic f (2*n+1)| := by
    rw [← descendants hf hd hn,← mul_sub,abs_mul,hs n hn,one_mul,
      show quartic f n - quartic f n * quartic f (2*n) * quartic f (2*n+1) =
        quartic f n * (1 - quartic f (2*n) * quartic f (2*n+1)) by ring,
      abs_mul,hC n hn,one_mul,← signed_distance (hC (2*n) (by omega))
        (hC (2*n+1) (by omega)),abs_abs]
  have h1 := abs_sub_le (quartic f (2*n)) (s (2*n)) (quartic f (2*n+1))
  have h2 := abs_sub_le (s (2*n)) (s (2*n+1)) (quartic f (2*n+1))
  rw [abs_sub_comm (quartic f (2*n)) (s (2*n)),signed_distance (hs (2*n) (by omega)) (hC (2*n) (by omega))] at h1
  rw [signed_distance (hs (2*n+1) (by omega)) (hC _ (by omega))] at h2
  have h := le_abs_self (s n * quartic f n - s n * pair f n)
  unfold miss
  linarith

theorem miss_identity (u v : ℕ) (s C : ℕ → ℝ) :
    harm u v (miss s C) = volume u v - score u v s C := by
  simp only [volume,harm,miss,score,sub_div,sum_sub_distrib]

/-- Finite form of the first estimate in Proposition 6.1. The transfer to the
two-site estimate is explicit, including the endpoint and cut costs. -/
theorem quartic_bound (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i)
    (hs : signs s) (hu : 0 < u) (hv : u ≤ v) :
    3 * score u v s (quartic f) ≤ score u v s (pair f) +
      2 * volume u v + boundary u v s + 4 + 2 / u := by
  have h1 := child_cost hu hv _ (bounded_miss hs (four_signs hf))
  rw [miss_identity] at h1
  have h2 := sum_le_sum (s:=Ico u v) (fun n hn => div_le_div_of_nonneg_right
    (child_step hf hd hs (hu.trans_le (mem_Ico.mp hn).1)) (show (0:ℝ) ≤ n by positivity))
  simp only [add_div,sum_add_distrib] at h2
  unfold score volume boundary harm at *
  simp only [add_div,sum_add_distrib] at h1
  linarith

/-- The actual Liouville product. No limiting or block hypothesis is used. -/
theorem liouville_bound (hs : signs s) (hu : 0 < u) (hv : u ≤ v) :
    3 * score u v s (quartic liouville) ≤ score u v s (pair liouville) +
      2 * volume u v + boundary u v s + 4 + 2 / u :=
  quartic_bound actual_signs actual_double hs hu hv

/-- The unmatched mass when the visible product alone must be preserved. -/
theorem product_loss (x y : ℝ) :
    (|x+y| + |x-y|)/2 = max |x| |y| := by
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

end
end LocalPrediction
end
