module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N13.Lower.Residual.Forest.TopoData
public import DiskCovering.Exact.Interval.RationalTrig50
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest

open DiskCovering
open DiskCovering.Exact.Certificate Exact.Certificate.CompactStream
open Exact.Interval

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

def tightSqrt (sq : Nat) : Int :=
  let b := Nat.sqrt sq
  if b * b == sq then (b : Int) else ((b + 1 : Nat) : Int)

def readCap : Reader CapRow := fun c => do
  let (arc, c) ← readPair c
  let (nx, c) ← readInt c
  let (ny, c) ← readInt c
  let (offset, c) ← readInt c
  let (lam, c) ← readInt c
  let (flags, c) ← readNat c
  let (sx, sy, c) ←
    if flags &&& 1 != 0 then do
      let (sx, c) ← readInt c
      let (sy, c) ← readInt c
      pure (sx, sy, c)
    else
      pure (0, 0, c)
  let (eta, c) ←
    if flags &&& 2 != 0 then readInt c else pure (0, c)
  let sup := tightSqrt (sx.natAbs * sx.natAbs + sy.natAbs * sy.natAbs)
  return (⟨arc,nx,ny,offset,lam,eta,sx,sy,sup⟩, c)

structure RodRow where
  src : Nat
  dst : Nat
  fx : Int
  fy : Int
  bound : Int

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

def forceScale : Int := 10^26

def buildSpanningTree (edges : Array (Nat × Nat)) :
    Array Bool × Array (Nat × Nat × Nat) := Id.run do
  let mut adj : Array (Array (Nat × Nat)) := Array.replicate 37 #[]
  for ei in [:edges.size] do
    let (u, v) := edges[ei]!
    if u < 37 && v < 37 && u != v then
      adj := adj.modify u (·.push (ei, v))
      adj := adj.modify v (·.push (ei, u))
  let mut seen : Array Bool := Array.replicate 37 false
  seen := seen.set! 0 true
  let mut isTree : Array Bool := Array.replicate edges.size false
  let mut queue : Array Nat := #[0]
  let mut treeOrder : Array (Nat × Nat × Nat) := #[]
  for step in [:37] do
    if step < queue.size then
      let u := queue[step]!
      for (ei, w) in adj[u]! do
        if !seen[w]! then
          seen := seen.set! w true
          isTree := isTree.set! ei true
          treeOrder := treeOrder.push (w, u, ei)
          queue := queue.push w
  return (isTree, treeOrder)

def reconstructRods (caps : List CapRow) (edges : Array (Nat × Nat)) (c : Cursor) :
    Option (List RodRow × Cursor) := do
  let (isTree, treeOrder) := buildSpanningTree edges
  if treeOrder.size != 36 then failure
  let mut remX : Array Int := Array.replicate 37 0
  let mut remY : Array Int := Array.replicate 37 0
  let mut k : Nat := 0
  for a in caps do
    if k + 1 < 37 then
      let afx := (a.lam * a.nx - a.eta * a.sx) * 10^6
      let afy := (a.lam * a.ny - a.eta * a.sy) * 10^6
      remX := remX.modify (k + 1) (· + afx)
      remX := remX.modify 0 (· - afx)
      remY := remY.modify (k + 1) (· + afy)
      remY := remY.modify 0 (· - afy)
    k := k + 1
  let mut fxs : Array Int := Array.replicate edges.size 0
  let mut fys : Array Int := Array.replicate edges.size 0
  let mut cur := c
  for ei in [:edges.size] do
    if !isTree[ei]! then
      let (qfx, cur1) ← readInt cur
      let (qfy, cur2) ← readInt cur1
      cur := cur2
      let fx := qfx * forceScale
      let fy := qfy * forceScale
      let (u, v) := edges[ei]!
      fxs := fxs.set! ei fx
      fys := fys.set! ei fy
      remX := remX.modify u (· - fx)
      remX := remX.modify v (· + fx)
      remY := remY.modify u (· - fy)
      remY := remY.modify v (· + fy)
  for idx in [:36] do
    let (w, _, ei) := treeOrder[35 - idx]!
    let (u, v) := edges[ei]!
    let fx := if u == w then remX[w]! else -remX[w]!
    let fy := if u == w then remY[w]! else -remY[w]!
    fxs := fxs.set! ei fx
    fys := fys.set! ei fy
    remX := remX.modify u (· - fx)
    remX := remX.modify v (· + fx)
    remY := remY.modify u (· - fy)
    remY := remY.modify v (· + fy)
  let rods := (List.range edges.size).map fun ei =>
    let (u, v) := edges[ei]!
    let fx := fxs[ei]!
    let fy := fys[ei]!
    ⟨u, v, fx, fy, tightSqrt (fx.natAbs * fx.natAbs + fy.natAbs * fy.natAbs)⟩
  return (rods, cur)

def readLeaf : Reader Leaf := fun c => do
  let (tag, c) ← readNat c
  let (residual, c) ← readNat c
  let (node, c) ← readNat c
  match tag with
  | 0 =>
    let (nc, c) ← readNat c
    let (topoIdx, c) ← readNat c
    let (caps, c) ← readMany readCap nc c
    let some edges := topoTable[topoIdx]? | failure
    let (rods, cur) ← reconstructRods caps edges c
    return (.dual residual node caps rods, cur)
  | 1 =>
    let (anchors, c) ← readMany readLocal 9 c
    return (.localLeaf residual node anchors, c)
  | _ => failure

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
    Exact.Interval.RationalTrig50.checkCosPi mid (near a.nx) &&
    Exact.Interval.RationalTrig50.checkSinPi mid (near a.ny) &&
    Exact.Interval.RationalTrig50.checkCosPi width ⟨((a.offset + 2000 : Int) : ℚ) / (scaleB : ℚ), 2⟩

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
  Exact.Interval.RationalTrig50.checkCosPi (angle (ticks+ticks)) (p.1.scaled localScale) &&
  Exact.Interval.RationalTrig50.checkSinPi (angle (ticks+ticks)) (p.2.scaled localScale)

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

def checkBlock (p : CompactStream.Payload) (expected : Nat) : Bool :=
  match CompactStream.parse p (readList readLeaf) with
  | none => false
  | some leaves => decide (leaves.length = expected) && leaves.all checkLeaf

theorem mem_of_row {α : Type*} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [← he]
  exact List.get_mem xs ⟨i,hi⟩

theorem checkBlock_sound {p : CompactStream.Payload} {n : Nat} (h : checkBlock p n = true) :
    ∃ rows, CompactStream.parse p (readList readLeaf) = some rows ∧ rows.length = n ∧
      ∀ row ∈ rows, checkLeaf row = true := by
  unfold checkBlock at h
  cases hd : CompactStream.parse p (readList readLeaf) with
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

end DiskCovering.N13.Lower.Residual.Forest
