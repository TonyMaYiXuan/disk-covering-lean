module

public import DiskCovering.N26.Lower.Candidate.WeightsNear
public import DiskCovering.N26.Lower.Candidate.Grounded
public import DiskCovering.N26.Lower.Candidate.RodProjections
meta import DiskCovering.N26.Lower.Candidate.WeightsNear
meta import DiskCovering.N26.Lower.Candidate.Grounded
meta import DiskCovering.N26.Lower.Candidate.RodProjections

import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Response
open Geometry.Basic (sqNorm)
open scoped BigOperators Matrix
open Energy.Harmonic.DirichletResponse Exact.Matrix.HarmonicResponse

def A : Matrix (Fin 46) (Fin 46) ℚ := freeLaplacian (a:=16) (f:=46) edge (weight proposal)
def B : Matrix (Fin 46) Anchor ℚ := boundaryBlock edge (weight proposal)
def Y : Matrix (Fin 46) (Fin 46) ℚ := approximateInverse inverseWitness
def T : Matrix (Fin 46) Anchor ℚ := extensionValue proposal inverseWitness
def extend (v : Node) (j : Anchor) : ℚ := Fin.addCases (fun i => if i=j then 1 else 0) (fun i => T i j) v

def rowsBelow {m n : Nat} (M : Matrix (Fin m) (Fin n) ℚ) (b : ℚ) : Bool :=
  decide (∀ i, ∑ j, |M i j| ≤ b)

-- Recompile the three incidence vectors before building the table of rods.
private def pairAnchor : Fin 16 → Anchor := compiledBody% anchorOfPair

@[local csimp] private theorem pairAnchor_eq : anchorOfPair = pairAnchor := rfl

private def pairOwner : Fin 16 → Fin 2 → Center :=
  fun i => (compiledBody% ownersOfPair) i

@[local csimp] private theorem pairOwner_eq : ownersOfPair = pairOwner := rfl

private def tripleOwner : Interior → Fin 3 → Center :=
  fun i => (compiledBody% ownersOfTriple) i

@[local csimp] private theorem tripleOwner_eq : ownersOfTriple = tripleOwner := rfl

private def edgeRows : Vector (Node × Node) 92 := Vector.ofFn (compiledBody% edge)

private theorem edgeRows_eq : edgeRows = Vector.ofFn edge := rfl

private theorem edgeRows_get : edgeRows.get = edge :=
  edgeRows_eq ▸ Exact.Certificate.FiniteTable.vector_get_ofFn edge

private def weightRows (p : Packet) : Vector ℚ 92 := Vector.ofFn (weight p)

private def coordinateRows (p : Packet) : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 92 16 :=
  Exact.Certificate.FiniteTable.materialize (coord p)

private def inverseRows (p : Precondition) : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 46 :=
  Exact.Certificate.FiniteTable.materialize (approximateInverse p)

private def extensionRows (p : Packet) (w : Precondition) : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 16 :=
  Exact.Certificate.FiniteTable.materialize (extensionValue p w)

@[noinline] private def checkMatrixRows (as ys : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 46)
    (bs ts : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 16) : Bool :=
  let A' := Matrix.of as.get
  let B' := Matrix.of bs.get
  let Y' := Matrix.of ys.get
  let T' := Matrix.of ts.get
  rowsBelow Y' 500 && rowsBelow T' 2 &&
    rowsBelow (1 - Y'*A') (4/5) && rowsBelow (A'*T'+B') (1/10^16)

@[noinline] private def checkPreconditionWith (es : Vector (Node × Node) 92) (ws : Vector ℚ 92)
    (ys : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 46) (ts : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 16) : Bool :=
  checkMatrixRows (Exact.Certificate.FiniteTable.materialize (freeLaplacian (a:=16) (f:=46) es.get ws.get)) ys
    (Exact.Certificate.FiniteTable.materialize (boundaryBlock (a:=16) (f:=46) es.get ws.get)) ts

private def checkPrecondition : Bool :=
  rowsBelow Y 500 && rowsBelow T 2 &&
    rowsBelow (1 - Y*A) (4/5) && rowsBelow (A*T+B) (1/10^16)

private theorem matrixOf_materialize {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    Matrix.of (Exact.Certificate.FiniteTable.materialize M).get = M :=
  congrArg Matrix.of (Exact.Certificate.FiniteTable.materialize_get M)

private theorem checkPreconditionWith_eq (edges : Rod → Node × Node) (w : Rod → ℚ)
    (y : Matrix (Fin 46) (Fin 46) ℚ) (t : Matrix (Fin 46) Anchor ℚ) :
    checkPreconditionWith (Vector.ofFn edges) (Vector.ofFn w)
      (Exact.Certificate.FiniteTable.materialize y) (Exact.Certificate.FiniteTable.materialize t) =
    (rowsBelow y 500 && rowsBelow t 2 &&
      rowsBelow (1 - y * freeLaplacian edges w) (4/5) &&
      rowsBelow (freeLaplacian (a:=16) (f:=46) edges w * t + boundaryBlock edges w) (1/10^16)) := by
  simp only [checkPreconditionWith, checkMatrixRows, Exact.Certificate.FiniteTable.vector_get_ofFn,
    matrixOf_materialize]

private theorem precondition_checked : checkPrecondition=true := by
  have checked : checkPreconditionWith edgeRows (weightRows proposal) (inverseRows inverseWitness)
      (extensionRows proposal inverseWitness) = true := by native_decide
  have eq := checkPreconditionWith_eq edge (weight proposal) Y T
  change checkPreconditionWith edgeRows (weightRows proposal) (inverseRows inverseWitness)
    (extensionRows proposal inverseWitness) = checkPrecondition at eq
  exact eq.symm.trans checked

private def extendWith (ts : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 16) (v : Node) (j : Anchor) : ℚ :=
  Fin.addCases (fun i => if i=j then 1 else 0) (fun i => ts.get i j) v

@[noinline] private def checkEdgeRows (es : Vector (Node × Node) 92)
    (ts : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 46 16) (cs : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 92 16) : Bool :=
  decide (∀ e j, |extendWith ts (es.get e).1 j - extendWith ts (es.get e).2 j - cs.get e j| ≤
    (1/10^16 : ℚ))

theorem edge_rows_checked : ∀ e j, |extend (edge e).1 j - extend (edge e).2 j - coord proposal e j| ≤ (1/10^16 : ℚ) := by
  have checked : checkEdgeRows edgeRows (extensionRows proposal inverseWitness)
      (coordinateRows proposal) = true := by native_decide
  unfold checkEdgeRows at checked
  simpa only [edgeRows_get, extendWith, extensionRows, coordinateRows, Exact.Certificate.FiniteTable.materialize_get,
    extend, T] using of_decide_eq_true checked

@[noinline] private def checkProposalNorms (ws : Vector ℚ 92)
    (cs : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 92 16) : Bool :=
  decide ((∀ e, 0 ≤ ws.get e) ∧ (∑ e, ws.get e ≤ 2) ∧
    (∀ e, ∑ j, |cs.get e j| ≤ 2))

theorem proposal_norms : (∀ e, 0≤weight proposal e) ∧ (∑ e, weight proposal e ≤ 2) ∧
    (∀ e, ∑ j, |coord proposal e j| ≤ 2) := by
  have checked : checkProposalNorms (weightRows proposal) (coordinateRows proposal) = true := by
    native_decide
  unfold checkProposalNorms at checked
  simpa only [weightRows, coordinateRows, Exact.Certificate.FiniteTable.vector_get_ofFn, Exact.Certificate.FiniteTable.materialize_get]
    using of_decide_eq_true checked

noncomputable section

def rootWeights := rodWeight Root.coordinates DiskCovering.N26.Lower.Candidate.StationaryLift.multipliers
def rootResponse := canonicalExtension rootWeights
def D := Energy.Harmonic.HarmonicFourier.difference edge (fullResponse rootResponse)

private theorem castBound {m n : Nat} {Q : Matrix (Fin m) (Fin n) ℚ} {b : ℚ}
    (hb : 0≤b) (h : rowsBelow Q b=true) : rowNorm (Q.map ((↑):ℚ→ℝ)) ≤ b := by
  unfold rowsBelow at h
  exact rowNorm_ratCast_le Q hb (of_decide_eq_true h)

theorem response_near : rowNorm (rootResponse - T.map ((↑):ℚ→ℝ)) ≤ 3/10^12 := by
  let wr := fun e => (weight proposal e:ℝ)
  let yr := Y.map ((↑):ℚ→ℝ)
  let tr := T.map ((↑):ℚ→ℝ)
  have numeric := precondition_checked
  simp only [checkPrecondition,Bool.and_eq_true] at numeric
  have hy := castBound (b := 500) (by norm_num) numeric.1.1.1
  have ht := castBound (b := 2) (by norm_num) numeric.1.1.2
  have hA := castBound (b := 4/5) (by norm_num) numeric.1.2
  have hT := castBound (b := 1/10^16) (by norm_num) numeric.2
  have hAlap : freeLaplacian (a:=16) (f:=46) edge wr = A.map ((↑):ℚ→ℝ) := by
    ext i j
    exact congrFun (congrFun (laplacian_ratCast edge (weight proposal)) (Fin.natAdd 16 i)) (Fin.natAdd 16 j)
  have hBlap : boundaryBlock (a:=16) (f:=46) edge wr = B.map ((↑):ℚ→ℝ) := by
    ext i j
    exact congrFun (congrFun (laplacian_ratCast edge (weight proposal)) (Fin.natAdd 16 i)) (Fin.castAdd 46 j)
  have defect : (1- Y*A).map ((↑):ℚ→ℝ) = 1-yr*freeLaplacian edge wr := by
    rw [hAlap]
    ext i j
    simp only [yr,Matrix.map_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply,
      Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,apply_ite,Rat.cast_one,Rat.cast_zero]
  have residual : (A*T+B).map ((↑):ℚ→ℝ) = freeLaplacian edge wr*tr+boundaryBlock edge wr := by
    rw [hAlap,hBlap]
    ext i j
    simp only [tr,Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]
  rw [defect] at hA
  rw [residual] at hT
  push_cast at hA hT
  apply (response_bound edge rootWeights wr yr tr (1/2^59) 500 (4/5) (1/10^16) (3/10^12)
    (by norm_num) weights_near (by exact_mod_cast hy) hA hT
    (by norm_num) ?_).2
  · have hnorm : rowNorm tr ≤ 2 := by exact_mod_cast ht
    have hstep := mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 184*(1/2^59))
    norm_num at hstep ⊢
    linarith

private theorem extra_close (v : Node) (j : Anchor) : |fullResponse rootResponse v j - (extend v j : ℝ)| ≤ 3/10^12 := by
  refine Fin.addCases (m := 16) (n := 46) (motive := fun w =>
    |fullResponse rootResponse w j - (extend w j : ℝ)| ≤ 3/10^12) (fun a => ?_) (fun i => ?_) v
  · by_cases hh : a=j <;> norm_num [fullResponse,extend,hh]
  · simpa [fullResponse,extend] using ((entry_abs_le (rootResponse-T.map ((↑):ℚ→ℝ)) i j).trans response_near)

theorem responseEntry (e : Rod) (j : Anchor) : |D e j - (coord proposal e j:ℝ)| ≤ 7/10^12 := by
  have a := _root_.abs_le.mp (extra_close (edge e).1 j)
  have b := _root_.abs_le.mp (extra_close (edge e).2 j)
  have hf : |(extend (edge e).1 j:ℝ) - extend (edge e).2 j - coord proposal e j| ≤ (1/10^16:ℝ) :=
    by
      have bound := (Rat.cast_le (K := ℝ)).mpr (edge_rows_checked e j)
      push_cast at bound
      exact bound
  have h := _root_.abs_le.mp hf
  unfold D Energy.Harmonic.HarmonicFourier.difference
  exact _root_.abs_le.mpr ⟨by linarith [a.1,b.2,h.1],by linarith [a.2,b.1,h.2]⟩

theorem fixed_rod_cap (θ : Anchor → ℝ) (ht : ArcDifferences θ) (e : Rod) :
    sqNorm (Energy.Harmonic.HarmonicFourier.point (D e) θ) ≤ (27/10:ℝ)*radius^2 := by
  have h₁ := DiskCovering.N26.Lower.Candidate.StationaryLift.se2
  have hf : (11/200:ℝ) ≤ Root.coordinates 2 := by
    exact (show (11/200:ℝ) ≤ (DiskCovering.N26.Lower.Candidate.StationaryLift.sb2.lo:ℝ) by norm_num [DiskCovering.N26.Lower.Candidate.StationaryLift.sb2,Root.Tape.bound]).trans h₁.1
  have hf' : radius^2=Root.coordinates 2 := Real.sq_sqrt (by linarith)
  apply rod_cap e _ θ _ (by rwa [hf']) _ ht
  intro j
  have hh := _root_.abs_le.mp (responseEntry e j)
  change ((coord proposal e j-1/10^8:ℚ):ℝ) ≤ D e j ∧ D e j ≤ ((coord proposal e j+1/10^8:ℚ):ℝ)
  push_cast
  constructor <;> linarith [hh.1,hh.2]

end
end DiskCovering.N26.Lower.Candidate.Response
