module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Projection counts, short periods and prediction on Liouville blocks

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Filter MeasureTheory Polynomial
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
@[expose] public section

/-- A binary word indexed by the sites. -/
abbrev Word (ι : Type) := ι → Bool

/-- Set coordinates outside the selected sites to zero. -/
def keep {ι : Type} (G : Finset ι) (w : Word ι) : Word ι :=
  fun i => if i ∈ G then w i else false

/-- Change one coordinate. -/
def turn {ι : Type} (i : ι) (w : Word ι) : Word ι :=
  fun j => if j = i then !(w j) else w j

/-- Support of the projected set of words. -/
def project {ι : Type} (A : Finset (Word ι)) (G : Finset ι) :=
  A.image (keep G)

/-- Directions of available Hamming neighbours in B. -/
def dirs {ι : Type} (G : Finset ι) (B : Finset (Word ι)) (w : Word ι) :=
  G.filter fun i => turn i w ∈ B

/-- Double the contribution of the unique edge incident to a leaf. -/
def charge {ι : Type} (G : Finset ι) (B : Finset (Word ι)) (w : Word ι) (i : ι) : ℕ :=
  if i ∈ dirs G B w then if (dirs G B w).card = 1 then 2 else 1 else 0

/-- Projection hypotheses of Lemma 3.3, restricted to subsets of F. -/
def rich {ι : Type} (A : Finset (Word ι)) (F : Finset ι) :=
  (∀ G ⊆ F, G.card = 2 → 4 ≤ (project A G).card) ∧
  ∀ G ⊆ F, 2 ≤ G.card → ∀ w ∈ project A G, (dirs G (project A G) w).Nonempty

/-- Only one coordinate has changed at a given location. -/
def singleChange {ι α : Type} (d : ι → ℕ) (g : ι → ℕ → α) (w : ι → α) (t u : ℕ) :=
  ∃! j, g j (d j * t + u) ≠ w j

/-- All words at or above the mass threshold t. -/
def heavy {ι : Type} [Fintype ι] (p : Word ι → ℝ) (t : ℝ) :=
  univ.filter fun w => t ≤ p w

/-- Mass of a word in a projection, using zero padding. -/
def marginal {ι : Type} [Fintype ι] (p : Word ι → ℝ) (G : Finset ι) (w : Word ι) :=
  ∑ x, if keep G x = w then p x else 0

/-- A predictor at i has no access to the i-th bit. -/
def blind {ι : Type} (i : ι) (P : Word ι → Bool) :=
  ∀ x, P (turn i x) = P x

/-- Error of a prediction table on the law p. -/
def loss {ι : Type} [Fintype ι] (p : Word ι → ℝ) (i : ι) (P : Word ι → Bool) :=
  ∑ w, if P w = w i then 0 else p w

/-- Every single-site predictor has error strictly greater than e. -/
def unpredictable {ι : Type} [Fintype ι] (p : Word ι → ℝ) (e : ℝ) :=
  ∀ i P, blind i P → e < loss p i P

/-- Every bit value has marginal mass one half. -/
def fair {ι : Type} [Fintype ι] (p : Word ι → ℝ) :=
  ∀ i (a : Bool), (∑ x, if x i = a then p x else 0) = 1/((2:ℕ):ℝ)

/-- Every direction is represented by some full edge. -/
def allAxes {ι : Type} (A : Finset (Word ι)) :=
  ∀ i : ι, ∃ w ∈ A, turn i w ∈ A

/-- All two-site projections have at least four distinct words. -/
def squares {ι : Type} (A : Finset (Word ι)) :=
  ∀ G : Finset ι, G.card = 2 → 4 ≤ (project A G).card

/-- Total mass of all one-bit neighbours in the projection. -/
def adjacent {ι : Type} [Fintype ι] (p : Word ι → ℝ) (G : Finset ι) (w : Word ι) :=
  ∑ x, if ∃ i ∈ G, keep G x = turn i w then p x else 0

/-- Positive part used as a convex test in Proposition 3.2. -/
def defect {ι : Type} [Fintype ι] (p : Word ι → ℝ) (G : Finset ι) (w : Word ι) (N : ℝ) :=
  max (marginal p G w - N * adjacent p G w) 0

/-- Slope with one grid coordinate per visible site. -/
def slope {ι : Type} [Fintype ι] (c q : ι → ℤ) := ∑ i, c i * q i

/-- Move backwards along one grid axis. -/
def back {ι : Type} (q : ι → ℤ) (h : ℤ) (j : ι) :=
  fun i => q i - if i = j then h else 0

/-- Exact grid points, with the positions numbered from zero. -/
def exactPoints {ι Q : Type} [Fintype Q] (a : ℕ → Bool) (B : ℕ → Q → Word ι) (N : ℕ) :=
  univ.filter fun q => ∃ P : Word ι → Bool, ∀ x < N, a x = P (B x q)

/-- A corner theorem at a specified cardinality threshold.
The validity predicate records whether all points are inside the grid. -/
def corners {ι Q : Type} (R : Q → ℕ → ι → Q) (valid : Q → ℕ → Prop) (W M : ℕ) :=
  ∀ C : Finset Q, M ≤ C.card →
    ∃ q ∈ C, ∃ h, 0 < h ∧ h ≤ W ∧ valid q h ∧ ∀ j, R q h j ∈ C

/-- The preceding W bits determine the next bit throughout the sample. -/
def memory (a : ℕ → Bool) (W N : ℕ) := ∀ x y, W ≤ x → W ≤ y → x < N → y < N →
  (∀ h, 0 < h → h ≤ W → a (x-h) = a (y-h)) → a x = a y

/-- Equality on the residue classes of p on a final segment. -/
def repeats (a : ℕ → Bool) (s T p : ℕ) :=
  ∀ x < T, ∀ y < T, x % p = y % p → a (s+x) = a (s+y)

/-- The upper half of the candidate periods. -/
def periods (P : ℕ) := Ioc (P / 2) P

/-- All primitive orders up to P occur just once. -/
def annihilator (P : ℕ) : ℝ[X] := ∏ d ∈ Icc 1 P, cyclotomic d ℝ

/-- A smaller cost in the prediction theorem. -/
def budget (P : ℕ) := ∑ d ∈ Icc 1 P, Nat.totient d

/-- Linear functional with the specified monomial moments. -/
def moments (x : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (basisMonomials ℝ).constr ℝ x

/-- Reconstruct T positions from the first budget P moments. -/
def synthesis (P T : ℕ) : (Fin (budget P) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin T) where
  toFun x := WithLp.toLp 2 fun i : Fin T =>
    ∑ j : Fin (budget P), ((X ^ i.val %ₘ annihilator P).coeff j.val) * x j
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]

/-- Code a bit as a real sign. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

/-- Column of signs beginning after s positions. -/
def column (s T : ℕ) (a : ℕ → Bool) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun i : Fin T => sign (a (s+i.val))

/-- Pairwise orthogonality and unit second moments. -/
def iso {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ι → ℝ) :=
  ∀ i j, Integrable (fun ω => X ω i * X ω j) μ ∧
    (∫ ω, X ω i * X ω j ∂μ) = if i = j then 1 else 0

/-- Squared norm of the orthogonal projection. -/
def energy {T : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    (y : EuclideanSpace ℝ (Fin T)) :=
  ∑ i, (inner ℝ ((stdOrthonormalBasis ℝ V i : V) : EuclideanSpace ℝ (Fin T)) y)^2

/-- Add one constant column and align the other signs with the target bit. -/
def aligned {L : ℕ} (b : Bool) (x : Fin L → Bool) : Option (Fin L) → ℝ
  | none => 1
  | some i => if x i = b then 1 else -1

/-- The extra unit gained when L is even. -/
def bonus (L : ℕ) : ℝ := if Even L then 1 else 0

/-- The optimal denominator for centred orthogonal signs. -/
def runCost (L : ℕ) : ℝ := L + 1 + bonus L

/-- A nonnegative polynomial majorant of the event that the target run occurs. -/
def runTest {L : ℕ} (b : Bool) (x : Fin L → Bool) :=
  (((∑ i, aligned b x i)^2 - bonus L) / ((L:ℝ) + 1 - bonus L)) / runCost L

/-- Error under a balanced two-bit law with correlation c. -/
def risk (c : ℝ) := (1 - |c|)/((2:ℕ):ℝ)

/-- The upper tail call function. -/
def call (c b : ℝ) := max (c-b) 0

/-- Two families of one-sided inequalities. -/
def calls {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (c : Ω → ℝ) :=
  ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    (Integrable (fun ω => call (c ω) b) μ ∧ (∫ ω, call (c ω) b ∂μ) ≤ (1-b)^2 / 4) ∧
    (Integrable (fun ω => call (-c ω) b) μ ∧ (∫ ω, call (-c ω) b ∂μ) ≤ (1-b)^2 / 4)

/-- Valid matching. Each pair is oriented from the zero bit to the one bit.
The context may include a block number as well as the visible signs. -/
def matching {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) (M : Finset (R × R)) :=
  (∀ q ∈ M, q.1 ∈ S ∧ q.2 ∈ S ∧ a q.1 = false ∧ a q.2 = true ∧ B q.1 = B q.2) ∧
  ∀ q ∈ M, ∀ z ∈ M, q.1 = z.1 ∨ q.2 = z.2 → q = z

/-- Unweighted loss in a block or a family of blocks. -/
def errors {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) (P : C → Bool) :=
  ∑ r ∈ S, if a r = P (B r) then 0 else (1:ℕ)

/-- Unnormalised harmonic weight on [u,v), with u=U+1 and v=V+1. -/
def harm (u v : ℕ) (f : ℕ → ℝ) := ∑ n ∈ Ico u v, f n / n

/-- Total harmonic mass of the window. -/
def volume (u v : ℕ) := harm u v (fun _ => 1)

/-- A sequence of signs on positive integers. -/
def signs (f : ℕ → ℝ) := ∀ n, 0 < n → |f n| = 1

/-- The arithmetic sequence in the paper. -/
def liouville (n : ℕ) : ℝ := ArithmeticFunction.liouville n

/-- Four specified affine forms. -/
def quartic (f : ℕ → ℝ) (n : ℕ) := f n * f (n+1) * f (3*n+1) * f (3*n+2)

/-- The two remaining signs. -/
def pair (f : ℕ → ℝ) (n : ℕ) := f (6*n+1) * f (6*n+5)

/-- Weighted local disagreement, with value two at an error. -/
def miss (s C : ℕ → ℝ) (n : ℕ) := 1 - s n * C n

/-- Signed value for a fixed choice of block orientations. -/
def score (u v : ℕ) (s C : ℕ → ℝ) := harm u v (fun n => s n * C n)

/-- Exact cost of changes between consecutive children. -/
def boundary (u v : ℕ) (s : ℕ → ℝ) := harm u v (fun n => |s (2*n) - s (2*n+1)|)

/-- Sum of the harmonic signed values with a common block label. -/
def cell (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) (j : ℕ) :=
  ∑ n ∈ Ico u v with b n = j, C n / n

/-- Absolute value is taken inside each block. -/
def localSum (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) :=
  ∑ j ∈ (Ico u v).image b, |cell u v b C j|

/-- Orient a block by the sign of its sum, consistently at ties. -/
def orient (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

/-- Sign attached to an integer, including the convention at unused labels. -/
def policy (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) (n : ℕ) :=
  orient (cell u v b C (b n))

/-- Cost of cuts in child coordinates. -/
def cutCost (u v : ℕ) (b : ℕ → ℕ) :=
  harm u v (fun n => if b (2*n) = b (2*n+1) then 0 else ((2:ℕ):ℝ))

/-- All projections on two or more sites, with a zero-padded word in each.
Each pair of a site set and a projected word has a single representative. -/
def tests (ι : Type) [Fintype ι] :=
  (univ : Finset (Finset ι × Word ι)).filter fun z =>
    2 ≤ z.1.card ∧ keep z.1 z.2 = z.2

/-- Normalised prescribed-word test at one layer. -/
def wordTest {ι : Type} [Fintype ι] (p : Word ι → ℝ) (τ n : ℕ → ℝ)
    (l : ℕ) (z : Finset ι × Word ι) :=
  ((2:ℕ):ℝ) * defect p z.1 z.2 (n l) / τ l

/-- Sum over all the projection tests at the k-2 layers. -/
def penalty {ι : Type} [Fintype ι] (p : Word ι → ℝ) (τ n : ℕ → ℝ) :=
  ∑ l ∈ range (Fintype.card ι - 2), ∑ z ∈ tests ι, wordTest p τ n l z

/-- Convex test for predicting a prescribed site. -/
def predictorTest (N : ℕ) (e : ℝ) := max (1-N*e) 0

end
end LocalPrediction
end
