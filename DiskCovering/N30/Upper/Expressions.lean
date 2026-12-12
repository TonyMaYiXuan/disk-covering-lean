module

public import DiskCovering.N30.Root.Comparison
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Configuration
public import DiskCovering.N30.Lower.Exact.RationalProgram
public import DiskCovering.Geometry.Basic.QuadrilateralFiveDisks
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Upper
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Exact.Interval

inductive Formula where
  | rat (q : ℚ)
  | param (j : Root.Coord)
  | minus (a : Formula)
  | plus (a b : Formula)
  | times (a b : Formula)
  | recip (a : Formula)
  deriving DecidableEq

namespace Formula
noncomputable def val (z : Root.VectorR) : Formula → ℝ
  | .rat q => (q : ℝ)
  | .param j => z j
  | .minus a => -a.val z
  | .plus a b => a.val z + b.val z
  | .times a b => a.val z * b.val z
  | .recip a => (a.val z)⁻¹

def box : Formula → Bounds
  | .rat q => pointBounds q
  | .param j => Root.Inputs.seedBox j
  | .minus a => negBounds a.box
  | .plus a b => addBounds a.box b.box
  | .times a b => mulBounds a.box b.box
  | .recip a => Lower.Exact.RationalProgram.inverseBounds a.box

def safe : Formula → Bool
  | .rat _ | .param _ => true
  | .minus a => a.safe
  | .plus a b | .times a b => a.safe && b.safe
  | .recip a => a.safe && Lower.Exact.RationalProgram.nonzeroCheck a.box

theorem sound {z : Root.VectorR} (hz : Root.IsRoot z) (e : Formula) (hs : e.safe = true) :
    Contains e.box (e.val z) := by
  induction e with
  | rat q => exact pointBounds_contains q
  | param j => exact Root.coord_mem hz.1 j
  | minus a ih => exact negBounds_contains (ih hs)
  | plus a b ha hb =>
    have h := Bool.and_eq_true_iff.mp hs
    exact addBounds_contains (ha h.1) (hb h.2)
  | times a b ha hb =>
    have h := Bool.and_eq_true_iff.mp hs
    exact mulBounds_contains (ha h.1) (hb h.2)
  | recip a ih =>
    have h := Bool.and_eq_true_iff.mp hs
    exact Lower.Exact.RationalProgram.inverseBounds_contains h.2 (ih h.1)

def positive (e : Formula) : Bool := e.safe && decide (0 < e.box.lo)

theorem positive_sound {z : Root.VectorR} (hz : Root.IsRoot z) {e : Formula}
    (h : e.positive = true) : 0 < e.val z := by
  have hc := Bool.and_eq_true_iff.mp h
  have hlo : (0 : ℝ) < (e.box.lo : ℝ) := by exact_mod_cast (of_decide_eq_true hc.2 : 0 < e.box.lo)
  exact hlo.trans_le (sound hz e hc.1).1

def diff (a b : Formula) : Formula := .plus a (.minus b)
def square (a : Formula) : Formula := .times a a
end Formula

abbrev PairExpr := Formula × Formula
noncomputable def pointAt (z : Root.VectorR) (v : PairExpr) : Point := (v.1.val z, v.2.val z)
def subExpr (a b : PairExpr) : PairExpr := (a.1.diff b.1, a.2.diff b.2)
def crossExpr (a b : PairExpr) : Formula := (a.1.times b.2).diff (a.2.times b.1)
def orientExpr (a b c : PairExpr) : Formula := crossExpr (subExpr b a) (subExpr c a)
def normExpr (a : PairExpr) : Formula := a.1.square.plus a.2.square
def distExpr (a b : PairExpr) : Formula := normExpr (subExpr a b)
def radiusExpr : Formula := .param 15
def slackExpr (w c : PairExpr) : Formula := radiusExpr.square.diff (distExpr w c)

theorem orientation_value (z : Root.VectorR) (a b c : PairExpr) :
    (orientExpr a b c).val z = orient (pointAt z a) (pointAt z b) (pointAt z c) := by
  simp only [orientExpr, subExpr, pointAt, crossExpr, Formula.diff, Formula.val,
    orient, cross, vsub, sub_eq_add_neg]

theorem slack_value (z : Root.VectorR) (w c : PairExpr) :
    (slackExpr w c).val z = (z 15)^2 - sqDist (pointAt z w) (pointAt z c) := by
  simp only [slackExpr, normExpr, distExpr, subExpr, pointAt, Formula.diff,
    Formula.square, Formula.val, radiusExpr, sqDist, pow_two, sub_eq_add_neg]

def loadExpr (a : PairExpr) : Formula :=
  ((Formula.rat 1).plus (normExpr a)).diff radiusExpr.square

/- Solve the two linear equations 2q·a = 1+|a|²-r² and
2q·b = 1+|b|²-r². The reciprocal is used only after a strict sign check. -/
def contactExpr (a b : PairExpr) : PairExpr :=
  let p := loadExpr a
  let q := loadExpr b
  let d := ((Formula.rat 2).times (crossExpr a b)).recip
  (((p.times b.2).diff (q.times a.2)).times d,
   ((q.times a.1).diff (p.times b.1)).times d)

structure SiteFace where
  a : Fin 30
  b : Fin 30
  c : Fin 30
  deriving DecidableEq

def SiteFace.labels (f : SiteFace) : Fin 3 → Fin 30 := ![f.a,f.b,f.c]

end DiskCovering.N30.Upper
