module

public import DiskCovering.N28.Lower.Minimality.Flat15.Data
public import DiskCovering.N28.Lower.Energy.IntegerGramSound
public import DiskCovering.Energy.Simplex.SignedCircleSimplex
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.N28.Root.ComparisonRadius
public import Mathlib.Logic.Equiv.Fin.Rotate
meta import DiskCovering.N28.Lower.Minimality.Flat15.Data
meta import DiskCovering.N28.Lower.Energy.IntegerGramSound
meta import DiskCovering.Energy.Simplex.SignedCircleSimplex
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

/-! Scalar energy of the single original 27-center flat graph, with 15 unit-circle anchors. -/
namespace DiskCovering.N28.Lower.Minimality.Flat15
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqDist_eq)
open scoped BigOperators
open DiskCovering.Energy.Simplex.SignedCircleCertificate
open Exact.Certificate.CompactData
open Geometry.UnitDiskVoronoi

def anchor (i : Fin 15) : Fin 79 := i.castLE (by decide)
def center (i : Fin 27) : Fin 79 := ⟨15+i.val,by omega⟩
def witness (f : Fin 37) : Fin 79 := ⟨42+f.val,by omega⟩
def rim (i : Fin 15) : Fin 27 := i.castLE (by decide)
def next (i : Fin 15) := finRotate 15 i

def edge (e : Fin 141) : Fin 79 × Fin 79 :=
  if e.val < 30 then
    let i := Fin.ofNat 15 (e.val/2)
    (anchor i,center (rim (if e.val%2=0 then i else next i)))
  else
    let f := Fin.ofNat 37 ((e.val-30)/3)
    let s := Fin.ofNat 3 ((e.val-30)%3)
    (witness f,center (corners f s))

def pairs : List (Fin 15 × Fin 15) :=
  (List.finRange 15).flatMap fun i => ((List.finRange 15).filter fun j => i < j).map fun j => (i,j)
def pairTable := pairs.toArray
def pair (e : Fin 105) := pairTable.getD e.val (0,0)
structure Witness where
  scaleSq : Int
  columns : List (DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector 79)
  anchor : Array Int
  pair : Array Int

def readEntry : Reader (DiskCovering.N28.Lower.Energy.Area.IntegerGram.Entry 79) := fun cursor => do
  let (i,cursor) ← readNat cursor
  let (value,cursor) ← readInt cursor
  if h : i < 79 then return ((⟨i,h⟩,value),cursor)
  else none

def readWitness : Reader Witness := fun cursor => do
  let (key,cursor) ← readNat cursor
  if key ≠ 0 then none else do
    let (scaleSq,cursor) ← readInt cursor
    let (columns,cursor) ← readList (readList readEntry) cursor
    let (anchor,cursor) ← readList readInt cursor
    let (pair,cursor) ← readList readInt cursor
    return (⟨scaleSq,columns,anchor.toArray,pair.toArray⟩,cursor)

def proposal : Option Witness := do
  let [w] ← parse packet (readList readWitness) | none
  return w

def W := proposal.getD ⟨0,[],#[],#[]⟩

def den : ℚ := 10^12
def turnsScale : ℚ := 10^15
def trigScale : ℚ := 10^13
def gapCap : ℚ := 72475077327373/10^15

abbrev Term := (Fin 79 × Fin 79) × Int

def edgeForm (t : Term) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form 79 :=
  let a : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector 79 := [(t.1.1,1),(t.1.2,-1)]
  DiskCovering.N28.Lower.Energy.Area.IntegerGram.scale t.2 (DiskCovering.N28.Lower.Energy.Area.IntegerGram.outer a a)

private theorem form_sum (ts : List Term) (x : Fin 79 → ℝ) :
    DiskCovering.N28.Lower.Energy.Area.IntegerGram.value (ts.flatMap edgeForm) x =
      (ts.map (fun t => (t.2 : ℝ)*(x t.1.1-x t.1.2)^2)).sum := by
  induction ts with
  | nil => simp [DiskCovering.N28.Lower.Energy.Area.IntegerGram.value]
  | cons t ts ih =>
    simp only [List.flatMap_cons,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [edgeForm,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_scale,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_outer]
    simp only [DiskCovering.N28.Lower.Energy.Area.IntegerGram.linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,add_zero]
    ring

def datum (e : Fin 105) (k : Nat) := W.pair.getD (6*e.val+k) 0

def upperTerm (e : Fin 141) : Term := (edge e,(weights e : Int))
def lowerTerm (e : Fin 105) : Term := ((anchor (pair e).1,anchor (pair e).2),-datum e 0)
def grounded : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form 79 :=
  ((List.ofFn upperTerm ++ List.ofFn lowerTerm).flatMap edgeForm) ++ [((0,0),10^12)]

def price (e : Fin 105) : ℚ := (datum e 0 : ℚ) / den
def rodWeight (e : Fin 141) : ℚ := (weights e : ℚ) / den
def cost : ℚ := (∑ e, rodWeight e) * upperRadiusQ^2
def bound : ℚ := cost+1/10^10

def circle : Certificate 15 105 where
  gapCap := gapCap
  anchor i := (W.anchor.getD i.val 0 : ℚ)/turnsScale
  pairs e := ⟨(pair e).1,(pair e).2,price e,(datum e 1 : ℚ)/trigScale,2,
    (datum e 2 : ℚ)/trigScale,(datum e 3 : ℚ)/trigScale,
    (datum e 4 : ℚ)/trigScale,(datum e 5 : ℚ)/trigScale⟩
  gram := ⟨#[],#[],0⟩
  negativeUpperThreshold := fun _ => 0
  negativeLowerThreshold := fun _ => 0
  negativeRadius := fun _ => 0
  linearThreshold := 0

private theorem checked :
    proposal.isSome = true ∧ W.anchor.size=15 ∧ W.pair.size=630 ∧
    (∀ e : Fin 141, 0 < weights e) ∧
    DiskCovering.N28.Lower.Energy.Area.IntegerGram.check W.scaleSq grounded W.columns = true ∧
    DiskCovering.Energy.Simplex.SignedCircleCertificate.baseCheck circle = true ∧
    DiskCovering.Energy.Simplex.SignedCircleSimplex.checkCore circle (fun _ => 1) bound = true := by native_decide

private theorem one_axis (x : Fin 79 → ℝ) (hx : x 0=0) :
    (∑ e : Fin 105, (datum e 0 : ℝ)*(x (anchor (pair e).1)-x (anchor (pair e).2))^2) ≤
      ∑ e : Fin 141, (weights e : ℝ)*(x (edge e).1-x (edge e).2)^2 := by
  have h := DiskCovering.N28.Lower.Energy.Area.IntegerGram.check_sound W.scaleSq grounded W.columns checked.2.2.2.2.1 x
  rw [grounded,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_append,form_sum] at h
  simp only [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    upperTerm,lowerTerm,Int.cast_natCast,Int.cast_neg,neg_mul,
    Finset.sum_neg_distrib] at h
  have h0 : DiskCovering.N28.Lower.Energy.Area.IntegerGram.value ([((0,0),10^12)] : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form 79) x = 0 := by
    simp [DiskCovering.N28.Lower.Energy.Area.IntegerGram.value,hx]
  rw [h0] at h
  linarith

private theorem boundary_lower (z : Fin 79 → Point) :
    (∑ e : Fin 105, (price e : ℝ)*sqDist (z (anchor (pair e).1)) (z (anchor (pair e).2))) ≤
      ∑ e : Fin 141, (rodWeight e : ℝ)*sqDist (z (edge e).1) (z (edge e).2) := by
  let x (i : Fin 79) := (z i).1-(z 0).1
  let y (i : Fin 79) := (z i).2-(z 0).2
  have hx := one_axis x (by simp [x])
  have hy := one_axis y (by simp [y])
  have eq (i j : Fin 79) : sqDist (z i) (z j)=(x i-x j)^2+(y i-y j)^2 := by
    dsimp [sqDist,x,y]; ring
  have h : (∑ e : Fin 105, (datum e 0 : ℝ)*sqDist (z (anchor (pair e).1)) (z (anchor (pair e).2))) ≤
      ∑ e : Fin 141, (weights e : ℝ)*sqDist (z (edge e).1) (z (edge e).2) := by
    simp_rw [eq,mul_add,Finset.sum_add_distrib]
    exact add_le_add hx hy
  have hh := div_le_div_of_nonneg_right h (show (0:ℝ)≤10^12 by norm_num)
  unfold price rodWeight den
  push_cast
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact hh

/-- Compare the actual 141 rods with the energy lower bound for their 15 cyclic anchors. -/
theorem exclude_from_rods (z : Fin 79 → Point) (g u : Fin 15 → ℝ) (phase : ℝ)
    (hgu : CappedTurns circle g u)
    (hpoint : ∀ i, z (anchor i) = boundaryPoint (phase+u i))
    (hrods : ∀ e, sqDist (z (edge e).1) (z (edge e).2) ≤ upperRadius^2) : False := by
  obtain ⟨hbase,hcore⟩ := checked.2.2.2.2.2
  have ac : DiskCovering.Energy.Simplex.SignedCircleSimplex.check circle (fun _ => 1) bound=true :=
    Bool.and_eq_true_iff.mpr ⟨hbase,hcore⟩
  have henergy := DiskCovering.Energy.Simplex.SignedCircleSimplex.check_sound circle _ _ ac g u hgu
  have edge_lower := boundary_lower z
  have hs (i j : Fin 15) : sqDist (z (anchor i)) (z (anchor j)) =
      2*(1-Real.cos (2*Real.pi*(u j-u i))) := by
    rw [hpoint,hpoint,sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot]
    rw [show 2*Real.pi*(phase+u i-(phase+u j)) = -(2*Real.pi*(u j-u i)) by ring,
      Real.cos_neg]
    ring
  have hcircle : DiskCovering.Energy.Simplex.SignedCircleCertificate.energy circle u ≤
      ∑ e : Fin 141,(rodWeight e : ℝ)*sqDist (z (edge e).1) (z (edge e).2) := by
    simp_rw [hs] at edge_lower
    simpa only [DiskCovering.Energy.Simplex.SignedCircleCertificate.energy,circle,mul_left_comm,mul_assoc,mul_comm] using edge_lower
  have cost_le : (∑ e : Fin 141,(rodWeight e : ℝ)*sqDist (z (edge e).1) (z (edge e).2)) ≤
      (cost : ℝ) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (e : Fin 141) _ =>
      mul_le_mul_of_nonneg_left (hrods e) (show (0:ℝ)≤(rodWeight e:ℝ) by
        unfold rodWeight den; positivity))
    simpa only [cost,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow,upperRadius,Finset.sum_mul] using h
  have impossible := (henergy.trans hcircle).trans cost_le
  change ((cost+1/10^10 : ℚ) : ℝ) ≤ (cost : ℝ) at impossible
  push_cast at impossible
  linarith

end DiskCovering.N28.Lower.Minimality.Flat15
