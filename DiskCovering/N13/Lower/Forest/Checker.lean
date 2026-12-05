module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Interval.RationalTrig50
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Lower.Forest

open DiskCovering CompactData
open DiskCovering.Interval

def angle (ticks : Int) : ℚ := (ticks : ℚ) / 160000

structure IntBox where
  lo : Int
  hi : Int
  deriving Inhabited

def IntBox.scaled (p : IntBox) (scale : Int) : Bounds :=
  ⟨(p.lo : ℚ) / (scale : ℚ), (p.hi : ℚ) / (scale : ℚ)⟩

def readPair : Reader IntBox := fun c => do
  let (lo, c) ← readInt c
  let (hi, c) ← readInt c
  return (⟨lo, hi⟩, c)

def readDirection : Reader (IntBox × IntBox) := fun c => do
  let (x, c) ← readPair c
  let (y, c) ← readPair c
  return ((x, y), c)

structure CapRow where
  arc : IntBox
  nx : Int
  ny : Int
  offset : Int
  lam : Int
  eta : Int
  sx : Int
  sy : Int
  supportLength : Int

def readCap : Reader CapRow := fun c => do
  let (arc, c) ← readPair c
  let (nx, c) ← readInt c
  let (ny, c) ← readInt c
  let (offset, c) ← readInt c
  let (lam, c) ← readInt c
  let (eta, c) ← readInt c
  let (sx, c) ← readInt c
  let (sy, c) ← readInt c
  let (norm, c) ← readInt c
  return (⟨arc,nx,ny,offset,lam,eta,sx,sy,norm⟩, c)

structure RodRow where
  src : Nat
  dst : Nat
  fx : Int
  fy : Int
  bound : Int

def readRod : Reader RodRow := fun c => do
  let (u, c) ← readNat c
  let (v, c) ← readNat c
  let (x, c) ← readInt c
  let (y, c) ← readInt c
  let (b, c) ← readInt c
  return (⟨u,v,x,y,b⟩, c)

structure LocalRow where
  arc : IntBox
  anchor : IntBox × IntBox
  first : IntBox × IntBox
  last : IntBox × IntBox
  deriving Inhabited

def readLocal : Reader LocalRow := fun c => do
  let (arc, c) ← readPair c
  let (q, c) ← readDirection c
  let (left, c) ← readDirection c
  let (right, c) ← readDirection c
  return (⟨arc,q,left,right⟩, c)

inductive Leaf where
  | dual (residual node : Nat) (caps : List CapRow) (rods : List RodRow)
  | localLeaf (residual node : Nat) (anchors : List LocalRow)

def readLeaf : Reader Leaf := fun c => do
  let (tag, c) ← readNat c
  let (residual, c) ← readNat c
  let (node, c) ← readNat c
  match tag with
  | 0 =>
    let (caps, c) ← readList readCap c
    let (rods, c) ← readList readRod c
    return (.dual residual node caps rods, c)
  | 1 =>
    let (anchors, c) ← readMany readLocal 9 c
    return (.localLeaf residual node anchors, c)
  | _ => none

def checkArc (a : IntBox) : Bool :=
  decide (0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ 160000 ∧ a.hi - a.lo < 80000)

def scaleA : Int := 10^15
def scaleB : Int := 10^18
def localScale : Int := 10^24

def checkCap (a : CapRow) : Bool :=
  let mid := angle (a.arc.lo + a.arc.hi)
  let width := angle (a.arc.hi - a.arc.lo)
  let near (n : Int) := IntBox.scaled ⟨n-1,n+1⟩ scaleA
  checkArc a.arc &&
    decide (0 ≤ a.lam ∧ 0 ≤ a.eta ∧ 0 ≤ a.supportLength ∧
      a.sx^2 + a.sy^2 ≤ a.supportLength^2) &&
    RationalTrig50.checkCosPi mid (near a.nx) &&
    RationalTrig50.checkSinPi mid (near a.ny) &&
    RationalTrig50.checkCosPi width ⟨((a.offset + 2000 : Int) : ℚ) / (scaleB : ℚ), 2⟩

def checkRod (r : RodRow) : Bool :=
  decide (r.src < 37 ∧ r.dst < 37 ∧ 0 ≤ r.bound ∧ r.fx^2 + r.fy^2 ≤ r.bound^2)

def CapRow.anchorForce (a : CapRow) (vertical : Bool) : Int :=
  (a.lam * (if vertical then a.ny else a.nx) -
    a.eta * (if vertical then a.sy else a.sx)) * 10^6

def CapRow.work (a : CapRow) : Int :=
  a.lam*(a.offset - 1000*a.nx) - 1000*a.eta*(a.supportLength-a.sx)

def RodRow.net (r : RodRow) (vertical : Bool) (v : Nat) : Int :=
  let f := if vertical then r.fy else r.fx
  (if v = r.src then f else 0) - (if v = r.dst then f else 0)

/-- Virtual edges from the moving anchors to the fixed anchor express the
same nodal load as the rod flows. -/
def starRod (a : CapRow × Nat) : RodRow :=
  ⟨a.2+1,0,a.1.anchorForce false,a.1.anchorForce true,0⟩

def starRods (caps : List CapRow) : List RodRow := caps.zipIdx.map starRod

def target (caps : List CapRow) (vertical : Bool) (v : Nat) : Int :=
  ((starRods caps).map fun r => r.net vertical v).sum

def checkEquilibrium (caps : List CapRow) (rods : List RodRow) : Bool :=
  (List.range 37).all fun v => [false,true].all fun d =>
    decide ((rods.map (fun r => r.net d v)).sum = target caps d v)

def checkSeparation (caps : List CapRow) (rods : List RodRow) : Bool :=
  let norm := (rods.map RodRow.bound).sum
  let work := (caps.map CapRow.work).sum
  decide (0 < norm ∧ 346645456927389644 * norm < 10^21 * work)

def checkDual (caps : List CapRow) (rods : List RodRow) : Bool :=
  decide (8 ≤ caps.length ∧ caps.length ≤ 11 ∧ rods.length + caps.length = 71) &&
    caps.all checkCap && rods.all checkRod &&
    (starRods caps).all (fun r => decide (r.src < 37 ∧ r.dst < 37)) &&
    checkEquilibrium caps rods &&
    checkSeparation caps rods

def minProduct (a b : IntBox) : Int :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))

def dotLower (a b : IntBox × IntBox) : Int := minProduct a.1 b.1 + minProduct a.2 b.2

def checkDirection (ticks : Int) (p : IntBox × IntBox) : Bool :=
  RationalTrig50.checkCosPi (angle (ticks+ticks)) (p.1.scaled localScale) &&
  RationalTrig50.checkSinPi (angle (ticks+ticks)) (p.2.scaled localScale)

def LocalRow.dotBound (r : LocalRow) : Int :=
  min (dotLower r.anchor r.first) (dotLower r.anchor r.last)

def checkLocal (r : LocalRow) : Bool :=
  checkArc r.arc && checkDirection r.arc.lo r.first && checkDirection r.arc.hi r.last &&
    decide (r.anchor.1.lo ≤ r.anchor.1.hi ∧ r.anchor.2.lo ≤ r.anchor.2.hi ∧ 0 < r.dotBound)

open scoped BigOperators

def localSquaredSum (rows : List LocalRow) : Int :=
  ∑ i : Fin 9, (2*localScale^2 - 2*(rows.getD i.val default).dotBound)

def checkLeaf : Leaf → Bool
  | .dual residual _ cs rs => decide (residual < 1761) && checkDual cs rs
  | .localLeaf residual _ rows =>
    decide (residual = 1138 ∧ rows.length = 9) && rows.all checkLocal &&
    decide (64 * localSquaredSum rows ≤ localScale^2)

def checkBlock (p : CompactData.Payload) (expected : Nat) : Bool :=
  match CompactData.parse p (readList readLeaf) with
  | none => false
  | some leaves => decide (leaves.length = expected) && leaves.all checkLeaf

theorem mem_of_row {α : Type*} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [← he]
  exact List.get_mem xs ⟨i,hi⟩

theorem checkBlock_sound {p : CompactData.Payload} {n : Nat} (h : checkBlock p n = true) :
    ∃ rows, CompactData.parse p (readList readLeaf) = some rows ∧ rows.length = n ∧
      ∀ row ∈ rows, checkLeaf row = true := by
  unfold checkBlock at h
  cases hd : CompactData.parse p (readList readLeaf) with
  | none => simp [hd] at h
  | some rows =>
    simp only [hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨rows, rfl, h.1, h.2⟩

theorem checkSeparation_sound {caps : List CapRow} {rods : List RodRow}
    (h : checkSeparation caps rods = true) :
    0 < (rods.map RodRow.bound).sum ∧
      346645456927389644 * (rods.map RodRow.bound).sum < 10^21 * (caps.map CapRow.work).sum := by
  unfold checkSeparation at h
  exact of_decide_eq_true h

end DiskCovering.N13.Lower.Forest
