module

public import DiskCovering.Energy.Graph.BoundaryResponse
public import DiskCovering.N28.Lower.B16.K10.Core.Subdivision
public import DiskCovering.N28.Lower.B16.FlatPlacement
public import DiskCovering.Energy.Schur.HermitianSchur

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqNorm)
open scoped BigOperators
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.Energy.Simplex.SignedCircleCertificate
open DiskCovering.Energy DiskCovering.Energy.Graph

structure Witness where
  key : Nat
  faces : Array Nat
  weights : Array Nat
  anchor : Array Int
  pair : Array Int
  rounded : Array Int
  tree : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.Tree

def readWitness : Exact.Certificate.CompactData.Reader Witness := fun c => do
  let (key,c) ← Exact.Certificate.CompactData.readNat c
  let (faces,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (weights,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (ref,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt c
  let (pairs,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt c
  let (rounded,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt c
  let (depth,c) ← Exact.Certificate.CompactData.readNat c
  let (tree,c) ← DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.readTree depth c
  return (⟨key,faces,weights,ref,pairs,rounded,tree⟩,c)

def parse (p : Exact.Certificate.CompactData.Payload) := Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList readWitness)

def corners (w : Witness) : DiskCovering.N28.Lower.B16.FlatPlacement.Faces := fun i j =>
  Fin.ofNat 28 (w.faces.getD (3*i.val+j.val) 0)

def pairs : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun i => ((List.finRange 16).filter fun j => i.val<j.val).map fun j => (i,j)

def pairTable := pairs.toArray
def pair (e : Fin 120) := pairTable.getD e.val (0,0)
def datum (w : Witness) (e : Fin 120) (i : Nat) : ℤ := w.pair.getD (6*e.val+i) 0

def rodTerm (r : Witness) (e : Fin 146) : ℚ × Atom 82 :=
  let edge := DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners r) e
  ((r.weights.getD e.val 0 : ℚ),.rod edge.1 edge.2)

def responseTerm (r : Witness) (e : Fin 120) : ℚ × Atom 82 :=
  (-(datum r e 0 : ℚ),.rod (DiskCovering.N28.Lower.B16.FlatPlacement.anchor (pair e).1) (DiskCovering.N28.Lower.B16.FlatPlacement.anchor (pair e).2))

def terms (r : Witness) : Terms 82 :=
  (10^12,.norm 0) :: (List.ofFn (rodTerm r) ++ List.ofFn (responseTerm r))

private theorem eval_sum (z : Fin 82 → Point) (ts : Terms 82) :
    eval z ts = (ts.map (fun t => (t.1 : ℝ) * t.2.eval z)).sum := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [eval,List.map_cons,List.sum_cons,ih]

def den : ℚ := 10^12
def turnsScale : ℚ := 10^15
def trigScale : ℚ := 10^13
def gapCap : ℚ := 72475077327373/10^15

def cw (w : Witness) (e : Fin 120) : ℚ := (datum w e 0 : ℚ) / den

noncomputable def energy (r : Witness) (z : Fin 82 → Point) : ℝ :=
  ∑ e : Fin 146, ((r.weights.getD e.val 0 : ℝ)/10^12)*
    sqDist (z (DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners r) e).1) (z (DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners r) e).2)

theorem boundary_le {w : Witness} (hg : DiskCovering.Energy.Schur.Exact.HermitianSchur.check (terms w)=true) (z : Fin 82 → Point) :
    (∑ e, (cw w e : ℝ)*sqDist (z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor (pair e).1)) (z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor (pair e).2))) ≤ energy w z := by
  let t (k : Fin 82) : Point := ((z k).1-(z 0).1,(z k).2-(z 0).2)
  have hz : sqNorm (t 0)=0 := by simp [t,sqNorm]
  have ht (a b : Fin 82) : sqDist (t a) (t b)=sqDist (z a) (z b) := by simp only [t,sqDist]; ring
  have h := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound (terms w) hg t
  rw [terms,eval_sum] at h
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    rodTerm,responseTerm,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,ht,hz,mul_zero,zero_add,
    Rat.cast_natCast,Rat.cast_neg,Rat.cast_intCast,neg_mul,Finset.sum_neg_distrib] at h
  have hraw : (∑ e, (datum w e 0 : ℝ)*sqDist (z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor (pair e).1)) (z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor (pair e).2))) ≤
      ∑ e : Fin 146, (w.weights.getD e.val 0 : ℝ)*sqDist (z (DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners w) e).1)
        (z (DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners w) e).2) := by linarith only [h]
  have hdiv := div_le_div_of_nonneg_right hraw (show (0:ℝ) ≤ 10^12 by norm_num)
  unfold energy cw den
  push_cast
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact hdiv

def circle (w : Witness) : Certificate 16 120 where
  gapCap := gapCap
  anchor i := (w.anchor.getD i.val 0 : ℚ)/turnsScale
  pairs e := ⟨(pair e).1,(pair e).2,cw w e,(datum w e 1 : ℚ)/trigScale,2,
    (datum w e 2 : ℚ)/trigScale,(datum w e 3 : ℚ)/trigScale,
    (datum w e 4 : ℚ)/trigScale,(datum w e 5 : ℚ)/trigScale⟩
  gram := ⟨#[],#[],0⟩
  negativeUpperThreshold := fun _ => 0
  negativeLowerThreshold := fun _ => 0
  negativeRadius := fun _ => 0
  linearThreshold := 0

def cost (r : Witness) : ℚ :=
  (∑ e : Fin 146, (r.weights.getD e.val 0 : ℚ)/10^12)*upperRadiusQ^2

def energyLower (w : Witness) : ℚ := cost w+1/10^10

def roundedMat (w : Witness) : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.Mat := Exact.Certificate.FiniteTable.materialize fun i j =>
  (w.rounded.getD (16*i.val+j.val) 0 : ℚ)

def lowerMat (w : Witness) : DiskCovering.Energy.Graph.JointQuadraticForm.QMatrix 16 :=
  fun i j => (roundedMat w).get i j / 10^15

def shape (w : Witness) : Prop :=
  w.faces.size=114 ∧ w.weights.size=146 ∧ w.anchor.size=16 ∧ w.pair.size=720 ∧ w.rounded.size=256 ∧
  (∀ i : Fin 114,w.faces.getD i.val 28 < 28) ∧ (∀ i : Fin 146,0 < w.weights.getD i.val 0)
instance (w : Witness) : Decidable (shape w) := by unfold shape; infer_instance

def compare (w : Witness) : Bool :=
  decide (∀ i j, lowerMat w i j ≤
    DiskCovering.Energy.Simplex.SignedCircleSimplex.matrix (circle w) (energyLower w) i j)

@[no_expose] def compareTable (w : Witness) : Bool :=
  let m := DiskCovering.Energy.Simplex.SignedCircleSimplex.matrixTable (circle w) (energyLower w)
  let approx := roundedMat w
  decide (∀ i j,approx.get i j / 10^15 ≤ DiskCovering.Energy.Simplex.SignedCircleSimplex.tableView m i j)

@[csimp] theorem compare_eq_compareTable : compare = compareTable := by
  funext w
  unfold compare compareTable
  apply decide_eq_decide.mpr
  simp only [DiskCovering.Energy.Simplex.SignedCircleSimplex.matrixTable_eq,lowerMat]

def acceptsRow (w : Witness) : Bool :=
  decide (shape w) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (terms w) && DiskCovering.Energy.Simplex.SignedCircleCertificate.baseCheck (circle w) &&
    compare w && DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.check w.tree (roundedMat w) DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.basis

def accepts (p : Exact.Certificate.CompactData.Payload) (keys : List Nat) : Bool :=
  (parse p).any fun rs => decide (rs.map Witness.key=keys) && rs.all acceptsRow

namespace Taylor
open DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Simplex.SignedCircleCertificate DiskCovering.Energy.Simplex.SignedCircleSimplex

private theorem from_nonnegative {n p : Nat} (c : Certificate n p) (lower : ℚ)
    (hbase : baseCheck c=true) (hslack' : 0<slack c)
    (g u : Fin n → ℝ) (hg : CappedTurns c g u)
    (hnonneg : 0 ≤ DiskCovering.Energy.Graph.JointQuadraticForm.qEval (matrix c lower) (barycentric c g)) :
    (lower:ℝ) ≤ DiskCovering.Energy.Simplex.SignedCircleCertificate.energy c u := by
  have hcomparison:=DiskCovering.Energy.Simplex.SimplexCopositive.entrywise_lower (matrix c lower)
    (realMatrix c lower) (matrix_lower c lower) (barycentric c g)
    (barycentric_nonnegative c hslack' g u hg)
  have hpoly:=hnonneg.trans hcomparison
  rw [matrix_identity c lower hslack' g u hg] at hpoly
  have ha (e : Fin p) : (anchorDifference c e : ℝ)∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) := by
    have he:=(base_conditions_of_check c hbase).2 e
    exact ⟨by exact_mod_cast he.2.1,by exact_mod_cast he.2.2.1⟩
  have hx (e : Fin p) : u (c.pairs e).right-u (c.pairs e).left∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) := pair_bounds c hbase g u hg e
  have ht:=DiskCovering.Energy.Analytic.SignedCircleTangent.pair_sum_lower
    (fun e=>((c.pairs e).weight : ℝ)) (fun e=>(pairLower c e : ℝ))
    (fun e=>(pairUpper c e : ℝ)) (fun e=>(anchorDifference c e : ℝ))
    (fun e=>u (c.pairs e).right-u (c.pairs e).left) (fun e=>(curvature c e : ℝ))
    ha hx (fun e _ hy=>curvature_sound c hbase e hy)
  rw [linear_identity] at ht
  have hanchor:=anchor_lower_sound c hbase
  have he:=gradient_error_payment c hbase g u hg
  have herror0 : (0 : ℝ)≤(errorBudget c : ℝ) := by
    simp only [errorBudget,Rat.cast_sum,Rat.cast_mul]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg ((abs_nonneg _).trans (gradient_error c hbase i))
      ((abs_nonneg _).trans (point_displacement c g u hg i))
  have hpi:=mul_le_mul_of_nonneg_right pi_bounds.2 herror0
  have he':=mul_le_mul_of_nonneg_left he (show 0≤4*Real.pi by positivity)
  change _≤DiskCovering.Energy.Simplex.SignedCircleCertificate.energy c u at ht
  linarith
theorem lower {w : Witness} (base : baseCheck (circle w)=true) (cmp : compare w=true)
    (tree : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.check w.tree (roundedMat w) DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.basis=true) (g u : Fin 16 → ℝ)
    (hg : CappedTurns (circle w) g u) : (energyLower w:ℝ) ≤ DiskCovering.Energy.Simplex.SignedCircleCertificate.energy (circle w) u := by
  let c := circle w
  let a := barycentric c g
  have hs : 0 < slack c := by norm_num [c,circle,slack,gapCap]
  have hx := barycentric_nonnegative c hs g u hg
  have hsum := barycentric_total c hs g u hg
  have hcap (i : Fin 16) : a i ≤ (DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.cap:ℝ) := by
    have hzero := hg.nonnegative i
    have ht : 0 < (slack c:ℝ) := by exact_mod_cast hs
    apply (div_le_iff₀ ht).mpr
    change ((gapCap:ℚ):ℝ)-g i ≤ (DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.cap:ℝ)*(slack c:ℝ)
    norm_num [gapCap,DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.cap,slack,c,circle]
    linarith only [hzero]
  have hp := DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.on_simplex w.tree (roundedMat w) tree a hx hsum hcap
  have heq : DiskCovering.Energy.Graph.JointQuadraticForm.qEval (lowerMat w) a =
      DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.quadratic (roundedMat w) a / 10^15 := by
    unfold DiskCovering.Energy.Graph.JointQuadraticForm.qEval DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.quadratic DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision.weight lowerMat
    simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlow : 0 ≤ DiskCovering.Energy.Graph.JointQuadraticForm.qEval (lowerMat w) a := by rw [heq]; linarith only [hp]
  have hh : ∀ i j,lowerMat w i j ≤ matrix c (energyLower w) i j := by
    unfold compare at cmp
    exact of_decide_eq_true cmp
  have hmatrix := DiskCovering.Energy.Simplex.SimplexCopositive.entrywise_lower (lowerMat w)
    (fun i j => (matrix c (energyLower w) i j : ℝ)) (fun i j => by exact_mod_cast hh i j) a hx
  exact from_nonnegative c (energyLower w) base hs g u hg (hlow.trans hmatrix)

end Taylor

theorem excludes_points {w : Witness} (h : acceptsRow w=true) (z : Fin 82 → Point)
    (g u : Fin 16 → ℝ) (phase : ℝ) (hc : CappedTurns (circle w) g u)
    (point : ∀ i,z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor i)=DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (phase+u i))
    (rods : ∀ e : Fin 146,sqDist (z (DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners w) e).1)
      (z (DiskCovering.N28.Lower.B16.FlatPlacement.edge (corners w) e).2)≤upperRadius^2) : False := by
  obtain ⟨h₁,tree⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₂,cmp⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨h₃,base⟩ := Bool.and_eq_true_iff.mp h₂
  obtain ⟨_,gram⟩ := Bool.and_eq_true_iff.mp h₃
  have hl := Taylor.lower base cmp tree g u hc
  have he := boundary_le gram z
  have hdist (i j : Fin 16) : sqDist (z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor i)) (z (DiskCovering.N28.Lower.B16.FlatPlacement.anchor j)) =
      2*(1-Real.cos (2*Real.pi*(u j-u i))) := by
    rw [point,point,DiskCovering.Energy.Graph.BoundaryResponse.circle_chord]
    rw [show phase+u j-(phase+u i)=u j-u i by ring]
  have hbnd : DiskCovering.Energy.Simplex.SignedCircleCertificate.energy (circle w) u ≤ energy w z := by
    simp_rw [hdist] at he
    simpa only [DiskCovering.Energy.Simplex.SignedCircleCertificate.energy,circle,mul_left_comm,mul_assoc,mul_comm] using he
  have hcost : energy w z ≤ (cost w : ℝ) := by
    unfold energy cost
    simp only [Rat.cast_mul,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
      Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (rods e) (by positivity)
  have hs := (hl.trans hbnd).trans hcost
  change ((cost w+1/10^10:ℚ):ℝ)≤_ at hs
  push_cast at hs
  linarith

end DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy
