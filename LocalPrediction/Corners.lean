module

public import LocalPrediction.BasisData
public import LocalPrediction.Seed

/-! # Common returns, finite past, and the short-period alternative -/
open Finset
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {ι Q : Type} [Fintype ι] [Fintype Q] {a : ℕ → Bool} {B : ℕ → Q → Word ι}
    {W M N P T : ℕ}

/-- The signed displacement identity works with slopes of either sign. -/
theorem signed_shift (c d q : ι → ℤ) (D x h : ℤ) (j : ι) (hd : d j * c j = D) :
    D * x + d j * slope c (back q h j) = D * (x-h) + d j * slope c q := by
  have he : slope c (back q h j) = slope c q - c j * h := by
    simp [slope,back,mul_sub,sum_sub_distrib,mul_ite]
  rw [he,← hd]
  ring

theorem colour_class {β γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] (S : Finset β) (f : β → γ)
    (h : Fintype.card γ * M < S.card + Fintype.card γ) :
    ∃ c, M ≤ (S.filter fun x => f x = c).card := by
  by_contra! h'
  have he := sum_fiberwise S f (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,Nat.mul_one] at he
  have hl := sum_le_sum (s:=univ) (fun c _ => Nat.succ_le_iff.mpr (h' c))
  simp only [Nat.succ_eq_add_one,sum_add_distrib,he,sum_const,card_univ,smul_eq_mul,Nat.mul_one] at hl
  omega

/-- Lemma 4.2, with the finite corner guarantee as a hypothesis. -/
theorem finite_past (R : Q → ℕ → ι → Q) (valid : Q → ℕ → Prop)
    (hr : ∀ q h, valid q h → ∀ j x, h ≤ x → x < N → B (x-h) q j = B x (R q h j) j)
    (hd : corners R valid W M)
    (hz : 4 ^ Fintype.card ι * M < (exactPoints a B N).card + 4 ^ Fintype.card ι) : memory a W N := by
  intro x y hx hy hx' hy' he
  let f (q : Q) := (B x q,B y q)
  have hc : Fintype.card (Word ι × Word ι) = 4 ^ Fintype.card ι := by
    simp [Word,← mul_pow]
  obtain ⟨c,hh⟩ := colour_class (M:=M) (exactPoints a B N) f (by rwa [hc])
  obtain ⟨q,hq,h,hp,hw,hv,hj⟩ := hd _ hh
  obtain ⟨hq,hc'⟩ := mem_filter.mp hq
  simp only [exactPoints,mem_filter,mem_univ,true_and] at hq
  obtain ⟨P,hP⟩ := hq
  have hs (j : ι) : f (R q h j) = f q := ((mem_filter.mp (hj j)).2).trans hc'.symm
  have h1 : B (x-h) q = B x q := by
    ext j
    rw [hr q h hv j x (by omega) hx']
    exact congrFun (congrArg Prod.fst (hs j)) j
  have h2 : B (y-h) q = B y q := by
    ext j
    rw [hr q h hv j y (by omega) hy']
    exact congrFun (congrArg Prod.snd (hs j)) j
  have ho := he h hp hw
  rw [hP _ (by omega),hP (y-h) (by omega),h1,h2] at ho
  rwa [hP x hx',hP y hy']

theorem repeat_context (a : ℕ → Bool) (W P : ℕ) (hp : 2^W ≤ P) :
    ∃ s t, s < t ∧ t ≤ P ∧ ∀ u < W, a (s+u) = a (t+u) := by
  let f (s : Fin (P+1)) (u : Fin W) := a (s.val + u.val)
  obtain ⟨s,t,hn,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  rcases lt_or_gt_of_ne hn with hst|hst
  · exact ⟨s,t,hst,Nat.le_of_lt_succ t.isLt,fun u hu => congrFun h ⟨u,hu⟩⟩
  exact ⟨t,s,hst,Nat.le_of_lt_succ s.isLt,fun u hu => congrFun h.symm ⟨u,hu⟩⟩

theorem propagate {s t : ℕ} (hm : memory a W N) (hs : s < t)
    (he : ∀ u < W, a (s+u) = a (t+u)) :
    ∀ u, t + u < N → a (s+u) = a (t+u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    by_cases h : u < W
    · exact he _ h
    apply hm _ _ (by omega) (by omega) (by omega) hu
    intro b hb hb'
    rw [show s+u-b = s+(u-b) by omega,show t+u-b = t+(u-b) by omega]
    exact ih _ (by omega) (by omega)

theorem enlarge_period {p : ℕ} (hp : 0 < p) (hle : p ≤ P) :
    ∃ m ∈ periods P, p ∣ m := by
  refine ⟨p * (P/p),mem_Ioc.mpr ⟨?_,Nat.mul_div_le _ _⟩,dvd_mul_right ..⟩
  have h := Nat.lt_mul_div_succ P hp
  rw [Nat.mul_succ] at h
  have := Nat.le_mul_of_pos_right p (Nat.div_pos hle hp)
  omega

/-- The first P-1 positions suffice for the transient, and it suffices to
test periods strictly greater than P/2. -/
theorem periodic_tail (hm : memory a W N) (hp : 2^W ≤ P) (hn : P - 1 + T ≤ N) :
    ∃ m ∈ periods P, repeats a (P-1) T m := by
  obtain ⟨s,t,hs,ht,he⟩ := repeat_context a W P hp
  let p := t-s
  have hpos : 0 < p := by omega
  have eq (x : ℕ) (hx : x < T) : a (P-1+x) = a (P-1+x%p) := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hl : x < p
      · rw [Nat.mod_eq_of_lt hl]
      have h := propagate hm hs he (P-1+x-t) (by omega)
      rw [show t+(P-1+x-t) = P-1+x by omega,
          show s+(P-1+x-t) = P-1+(x-p) by omega] at h
      rw [← h,ih (x-p) (by omega) (by omega),← Nat.mod_eq_sub_mod (le_of_not_gt hl)]
  obtain ⟨m,hmem,hd⟩ := enlarge_period (P:=P) hpos (by omega)
  refine ⟨m,hmem,?_⟩
  intro x hx y hy hxy
  have em : x%p = y%p := Nat.ModEq.of_dvd hd hxy
  rw [eq x hx,eq y hy,em]

end
end LocalPrediction
end
