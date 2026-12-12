module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.ForceData
public import DiskCovering.N30.Lower.Candidate.ForcePolynomial
meta import DiskCovering.N30.Lower.Candidate.ForceData
meta import DiskCovering.N30.Lower.Candidate.ForcePolynomial
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress

open Upper
open scoped BigOperators

abbrev Axis := Fin 2
abbrev Level := Fin 11
abbrev Site := Fin 30

def component {α : Type} (a : α × α) (d : Axis) : α := if d=0 then a.1 else a.2

def scalePair (a : Formula) (p : PairExpr) : PairExpr := (a.times p.1,a.times p.2)
def plusPair (a b : PairExpr) : PairExpr := (a.1.plus b.1,a.2.plus b.2)

structure Homogeneous where
  den : Formula
  q : PairExpr
  baryDen : Formula
  baryA : Formula
  baryB : Formula
  baryC : Formula

def homogeneousTriangle (a b c : PairExpr) : Homogeneous :=
  let u := subExpr b a
  let v := subExpr c a
  let det := crossExpr u v
  let dd := (Formula.rat 2).times det
  let uu := normExpr u
  let vv := normExpr v
  let w := ((uu.times v.2).diff (vv.times u.2),(u.1.times vv).diff (v.1.times uu))
  let q := plusPair (scalePair dd a) w
  let ad := dd.times det
  let bnum := crossExpr w v
  let cnum := crossExpr u w
  ⟨dd,q,ad,(ad.diff bnum).diff cnum,bnum,cnum⟩

def homogeneousPair (a b : PairExpr) : Homogeneous :=
  let dd := (Formula.rat 2).times (crossExpr a b)
  let la := loadExpr a
  let lb := loadExpr b
  let q := ((la.times b.2).diff (lb.times a.2),(lb.times a.1).diff (la.times b.1))
  let t := (q.2.minus,q.1)
  let ad := dotExpr (subExpr a b) t
  let aa := (dotExpr b t).minus
  ⟨dd,q,ad,aa,ad.diff aa,.rat 0⟩

def shape (f : Contact) : Homogeneous :=
  let a := siteExpr (sites f).1
  let b := siteExpr (sites f).2.1
  if f.val<24 then homogeneousTriangle a b (siteExpr (sites f).2.2) else homogeneousPair a b

def nodeExpr (f : Contact) : PairExpr :=
  let a := siteExpr (sites f).1
  let b := siteExpr (sites f).2.1
  if f.val<24 then circumExpr a b (siteExpr (sites f).2.2) else contactExpr a b

def Homogeneous.bary (a : Homogeneous) (j : Nat) : Formula :=
  if j=0 then a.baryA else if j=1 then a.baryB else a.baryC

def Homogeneous.common (a : Homogeneous) : Formula := (a.baryDen.times a.den).times a.den

def degreeNumerator (e : Rod) (d : Axis) : Formula :=
  let f := contactIndex e
  let a := shape f
  let c := siteExpr (vertex f (slot e))
  ((a.bary (slot e)).times a.den).times (component (subExpr (scalePair a.den c) a.q) d)

def selectLevel (e : Rod) : Level := orbit.getD (contactIndex e).val 0

def incidence (i : Site) (k : Level) (e : Rod) : Bool :=
  decide (vertex (contactIndex e) (slot e) = i ∧ selectLevel e = k)

def fsum {n : Nat} (g : Fin n → Formula) : Formula :=
  (List.finRange n).foldr (fun i a => (g i).plus a) (.rat 0)

theorem fsum_val {n : Nat} (z : Root.VectorR) (g : Fin n → Formula) :
    (fsum g).val z = ∑ i, (g i).val z := by
  have hh (xs : List (Fin n)) : (xs.foldr (fun i a => (g i).plus a) (.rat 0)).val z =
      (xs.map (fun i => (g i).val z)).sum := by
    induction xs with
    | nil => simp [Formula.val]
    | cons i xs ih => simp [Formula.val,ih]
  rw [fsum,hh,Fin.sum_univ_def]

def dterm (p : Root.Coord) (m : Root.Monomial) : Formula :=
  let n := m.factors.count p
  if n=0 then .rat 0 else (Formula.rat ((m.coeff : ℚ)*(n : ℚ))).times (monomial (m.factors.erase p))

def partialLevel (k : Level) (p : Root.Coord) : Formula :=
  (Root.Inputs.polys (Fin.castAdd 16 k)).foldr (fun m v => (dterm p m).plus v) (.rat 0)

theorem derivative_agrees (k : Level) : partialLevel k 15 = derivative k := rfl

def reducedRow (p : Fin 15) : Formula :=
  fsum fun k : Level => (Formula.param (Fin.natAdd 16 k)).times (partialLevel k (Fin.castAdd 12 p))

theorem reduced_rows : ∀ p : Fin 15,
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (reducedRow p) (.rat 1) (Fin.castAdd 1 (Fin.natAdd 11 p)) = true := by
  native_decide

theorem reduced_stationarity (p : Fin 15) : ∑ k : Level,
    Root.exactRoot (Fin.natAdd 16 k)*(partialLevel k (Fin.castAdd 12 p)).val Root.exactRoot = 0 := by
  simpa only [reducedRow,fsum_val,Formula.val] using
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (reduced_rows p)

def coordRaw := coordCode.decode.getD #[]
def coordinateAt (i : Site) (d : Axis) (offset : Nat) : Int :=
  coordRaw.getD (6*i.val+3*d.val+offset) 0
def direction (i : Site) (d : Axis) := (coordinateAt i d 0).toNat % 15
def directionFin (i : Site) (d : Axis) : Fin 15 := ⟨direction i d,Nat.mod_lt _ (by decide)⟩
def signQ (i : Site) (d : Axis) : ℚ := coordinateAt i d 1
def countQ (i : Site) (d : Axis) : ℚ := coordinateAt i d 2
def orbitSize (k : Level) : ℚ := multiplicity.getD k.val 0
def representative (k : Level) : Contact :=
  ⟨((representativeCode.decode.getD #[]).getD k.val 0).toNat%40,Nat.mod_lt _ (by decide)⟩

def groupNumerator (i : Site) (d : Axis) (k : Level) : Formula :=
  fsum fun e => if incidence i k e then degreeNumerator e d else .rat 0

def forceRow (i : Site) (d : Axis) (k : Level) : Formula :=
  let den := (shape (representative k)).common
  let grad := partialLevel k (Fin.castAdd 12 (directionFin i d))
  ((((Formula.rat (-(countQ i d))).times (derivative k)).times (groupNumerator i d k))).diff
    ((((Formula.rat (signQ i d * orbitSize k)).times radiusExpr).times grad).times den)

abbrev Reader (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readMonomial : Reader Formula := do
  let num ← Exact.Certificate.CompactStream.readInt
  let den ← Exact.Certificate.CompactStream.readNat
  let ex ← Exact.Certificate.CompactStream.readNat
  let initial := Formula.rat ((num : ℚ)/den)
  return (List.finRange 16).foldl (fun s (i : Fin 16) =>
    ((List.replicate (ex / 32^i.val % 32) (Fin.castAdd 11 i)).foldl
      (fun a p => a.times (.param p)) s)) initial

def readQuotient : Reader Formula := do
  let ts ← Exact.Certificate.CompactStream.readList readMonomial
  return ts.foldr Formula.plus (.rat 0)

def forceQuotients := (Exact.Certificate.CompactStream.parse forceQuotientCode (Exact.Certificate.CompactStream.readMany readQuotient 780)).getD [] |>.toArray
def forceQuotient (i : Site) (d : Axis) (k : Level) : Formula :=
  forceQuotients.getD (22*i.val+11*d.val+k.val) (.rat 0)

theorem count_checks : (∀ i d, 0 < countQ i d) ∧ (∀ k, 0 < orbitSize k) ∧ forceQuotients.size=780 := by
  native_decide

def forceCheck (i : Site) : Bool := decide (∀ d k,
  DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (forceRow i d k) (forceQuotient i d k) (Fin.castAdd 16 k) = true)

end DiskCovering.N30.Lower.Candidate.Stress
