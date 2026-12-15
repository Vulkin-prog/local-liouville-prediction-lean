module

public import LocalPrediction.BasisData
public import LocalPrediction.Matched

/-! # An oriented matching at one fixed gap -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {ι : Type} [Fintype ι] {A C : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι}
  {S D : ℕ}

omit [Fintype ι] in
theorem disjoint_starts (a : ℕ → Word ι) (i : ι) (S D N : ℕ) :
    ∀ n∈starts a i S D N, n+D ∉ starts a i S D N := by
  intro n hn h
  obtain ⟨hl,hr⟩ := (mem_filter.mp hn).2
  have he := (mem_filter.mp h).2.1
  rw [show n+D+S=n+S+D by omega,hr] at he
  simp [turn,hl] at he

theorem paired_count (hs : ∀ n, a (n+S)=rows A C n) (i : ι) (D n : ℕ) :
    (∑ w : Word ι, if w i then 0 else
      hit (rows (fun p : ι × Bool => A p.1) (fun p => C p.1 + A p.1*(if p.2 then D else 0)))
        (paired i w) n) =
    if a (n+S) i=false ∧ a (n+S+D)=turn i (a (n+S)) then 1 else 0 := by
  have he (w : Word ι) :
      rows (fun p : ι × Bool => A p.1) (fun p => C p.1 + A p.1*(if p.2 then D else 0)) n =
        paired i w ↔ a (n+S)=w ∧ a (n+S+D)=turn i w := by
    rw [show n+S+D=n+D+S by omega,hs,hs,← shift_rows A C n D]
    constructor
    · intro h
      refine ⟨?_,funext fun j => congrFun h (j,true)⟩
      funext j
      simpa [paired,rows] using congrFun h (j,false)
    rintro ⟨h₁,h₂⟩
    funext ⟨j,t⟩
    cases t
    · simpa [paired,rows] using congrFun h₁ j
    exact congrFun h₂ j
  rw [sum_eq_single (a (n+S))]
  · rw [hit,he]
    cases e : a (n+S) i <;> simp
  · intro w _ h
    rw [hit,he]
    simp [Ne.symm h]
  simp

theorem oriented_density (hg : prefixWords)
    (ha : ∀ i, 0<A i) (hs : ∀ n, a (n+S)=rows A C n)
    (hd : ∀ i j t s, A i*(C j+A j*(D*s))=A j*(C i+A i*(D*t)) → i=j ∧ t=s)
    (i : ι) :
    Tendsto (fun N : ℕ => ((starts a i S D N).card:ℝ)/N) atTop
      (𝓝 (((2:ℝ)^Fintype.card ι)⁻¹/2)) := by
  let A' (p : ι × Bool) := A p.1
  let C' (p : ι × Bool) := C p.1+A p.1*(if p.2 then D else 0)
  have hdis (p q : ι × Bool) (he : A' p*C' q=A' q*C' p) : p=q := by
    have h := hd p.1 q.1 (if p.2 then 1 else 0) (if q.2 then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    simp only [A',C',mul_ite,mul_zero] at he
    have hh := h he
    apply Prod.ext hh.1
    have he' := hh.2
    cases h₁ : p.2 <;> cases h₂ : q.2 <;> simp [h₁,h₂] at he' ⊢
  have ht (w : Word ι) (_ : w ∈ univ) :
      Tendsto (fun N : ℕ => (∑ n∈Icc 1 N, if w i then 0 else hit (rows A' C') (paired i w) n) / N)
        atTop (𝓝 (if w i then 0 else flat (paired i w))) := by
    cases e : w i
    · simpa using hg _ A' C' (fun p => ha _) hdis (paired i w)
    simp
  have h := tendsto_finsetSum univ ht
  have he : (∑ w : Word ι, if w i then 0 else flat (paired i w)) =
      ((2:ℝ)^Fintype.card ι)⁻¹/2 := by
    let p := ((2:ℝ)^Fintype.card ι)⁻¹
    have hv := flat_error i (fun _ => true) (fun _ => rfl)
    rw [loss] at hv
    calc
      _ = p * ∑ w : Word ι, if true=w i then 0 else flat w := by
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        cases e : w i <;> simp [flat,p,Fintype.card_prod,pow_mul,sq]
      _ = _ := by rw [hv]; unfold p; ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [← sum_div,sum_comm]
  congr 1
  simp_rw [show ∀ n, (∑ w : Word ι, if w i then 0 else hit (rows A' C') (paired i w) n) =
      _ from fun n => paired_count hs i D n]
  simp [starts]
  congr 1
  ext n
  simp only [mem_filter]

end
end LocalPrediction
end
