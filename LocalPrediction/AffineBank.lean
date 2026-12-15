module

public import LocalPrediction.BasisData
public import LocalPrediction.Collapse

/-! # Noncolliding translates for affine lists with arbitrary signed offsets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {ι : Type} [Fintype ι] {A C : ι → ℕ} {b : ι → ℤ}
  {a : ℕ → Word ι} {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

theorem positive_translate (ha : ∀ i, 0<A i)
    (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    ∃ S : ℕ, ∃ C : ι → ℕ, (∀ i j, A i*C j=A j*C i → i=j) ∧
      ∀ n, a (n+S) = rows A C n := by
  obtain ⟨S,hS⟩ := (univ.image (fun i => (b i).natAbs)).exists_nat_subset_range
  have hx (i : ι) : 0 < (A i:ℤ)*S + b i := by
    have hi := mem_range.mp (hS (mem_image_of_mem (fun j => (b j).natAbs) (mem_univ i)))
    have he : S ≤ A i*S := Nat.le_mul_of_pos_left _ (ha i)
    zify at he
    omega
  let C (i : ι) := ((A i:ℤ)*S+b i).toNat
  have hc (i : ι) : (C i:ℤ)=(A i:ℤ)*S+b i := Int.toNat_of_nonneg (hx i).le
  refine ⟨S,C,?_,?_⟩
  · intro i j e
    zify at e
    rw [hc,hc] at e
    exact hs i j (by linarith)
  intro n
  funext i
  have hp : 0<(A i:ℤ)*((n+S:ℕ):ℤ)+b i := by
    push_cast
    linarith [hx i,show 0≤(A i:ℤ)*n by positivity]
  have he : ((A i:ℤ)*((n+S:ℕ):ℤ)+b i).toNat = A i*n+C i := by
    have h : (A i:ℤ)*((n+S:ℕ):ℤ)+b i=↑(A i*n+C i:ℕ) := by
      push_cast
      rw [hc]
      ring
    rw [h,Int.toNat_natCast]
  apply Bool.eq_iff_iff.mpr
  rw [hr _ _ hp,he,rows,decide_eq_true_eq]

/-- A single modulus separates all original roots and all translates.
Its size is independent of the number of rows to be used. -/
theorem spacing (ha : ∀ i, 0<A i) (hs : ∀ i j, A i*C j=A j*C i → i=j) :
    ∃ D : ℕ, 0<D ∧ ∀ i j t s, A i*(C j+A j*(D*s))=A j*(C i+A i*(D*t)) → i=j ∧ t=s := by
  obtain ⟨L,hL⟩ := (univ.image (fun p : ι × ι => A p.1*C p.2)).exists_nat_subset_range
  let D := L+1
  have hd : 0<D := Nat.succ_pos _
  have hu (i j : ι) : A i*C j < D := by
    apply Nat.lt_succ_of_lt
    exact mem_range.mp (hL (mem_image_of_mem (fun p : ι × ι => A p.1*C p.2) (mem_univ (i,j))))
  have hm (i j : ι) (s : ℕ) : (A i*(C j+A j*(D*s)))%D=A i*C j := by
    rw [show A i*(C j+A j*(D*s))=A i*C j+D*(A i*A j*s) by ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu i j)]
  refine ⟨D,hd,fun i j t s h => ?_⟩
  have e := congrArg (· % D) h
  rw [hm,hm] at e
  obtain rfl := hs i j e
  refine ⟨rfl,?_⟩
  exact (Nat.eq_of_mul_eq_mul_left hd
    (Nat.eq_of_mul_eq_mul_left (ha i) (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (ha i) h)))).symm

omit [Fintype ι] in
theorem shift_rows (A C : ι → ℕ) (n T : ℕ) :
    rows A (fun i => C i+A i*T) n = rows A C (n+T) := by
  ext i
  simp only [rows,show A i*n+(C i+A i*T)=A i*(n+T)+C i by ring]

omit [Fintype ι] in
theorem double_hit (A C : ι → ℕ) (t s n : ℕ) (w : Word ι) :
    hit (rows (fun p : ι × Bool => A p.1)
      (fun p : ι × Bool => C p.1 + A p.1*(if p.2 then t else s)))
      (fun p => w p.1) n =
    hit (rows A C) w (n+t) * hit (rows A C) w (n+s) := by
  have he : rows (fun p : ι × Bool => A p.1)
      (fun p : ι × Bool => C p.1 + A p.1*(if p.2 then t else s)) n = (fun p => w p.1) ↔
      rows A C (n+t)=w ∧ rows A C (n+s)=w := by
    rw [← shift_rows,← shift_rows A C n s]
    refine ⟨fun h => ⟨funext fun i => congrFun h (i,true),funext fun i => congrFun h (i,false)⟩,?_⟩
    rintro ⟨h,h'⟩
    funext p
    rcases p with ⟨i,_|_⟩
    · exact congrFun h' i
    exact congrFun h i
  simp only [hit,he]
  split_ifs <;> simp_all

end
end LocalPrediction
end
