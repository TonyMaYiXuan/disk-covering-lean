module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.BoundaryNeighborhood
public import DiskCovering.Exact.Interval.IntervalRounded
meta import DiskCovering.N30.Upper.BoundaryNeighborhood
meta import DiskCovering.Exact.Interval.IntervalRounded
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Upper.Atlas
open Root (radius)
open Geometry.Basic (InTriangle sqNorm vsub)
open Geometry.Rod (orient triangle_of_halfplanes)
open Exact.Interval

abbrev Rect := Bounds × Bounds
def Mem (b : Rect) (p : Point) : Prop := Contains b.1 p.1 ∧ Contains b.2 p.2
def domain : Rect := (⟨-1,1⟩,⟨-1,1⟩)

def subtract (a b : Rect) : Rect := (subBounds a.1 b.1, subBounds a.2 b.2)
def normBound (a : Rect) : Bounds := addBounds (mulBounds a.1 a.1) (mulBounds a.2 a.2)
def detBound (a b : Rect) : Bounds := subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)
def orientBound (a b p : Rect) := detBound (subtract b a) (subtract p a)
def distBound (a b : Rect) := normBound (subtract a b)

theorem sub_mem {a b : Rect} {p q : Point} (ha : Mem a p) (hb : Mem b q) :
    Mem (subtract a b) (vsub p q) :=
  ⟨subBounds_contains ha.1 hb.1, subBounds_contains ha.2 hb.2⟩

theorem norm_mem {a : Rect} {p : Point} (ha : Mem a p) : Contains (normBound a) (sqNorm p) := by
  simpa only [normBound,sqNorm,pow_two] using addBounds_contains (mulBounds_contains ha.1 ha.1)
    (mulBounds_contains ha.2 ha.2)

theorem orient_mem {a b c : Rect} {p q t : Point} (hp : Mem a p) (hq : Mem b q) (ht : Mem c t) :
    Contains (orientBound a b c) (orient p q t) :=
  let h := sub_mem hq hp
  let g := sub_mem ht hp
  subBounds_contains (mulBounds_contains h.1 g.2) (mulBounds_contains h.2 g.1)

theorem dist_mem {a b : Rect} {p q : Point} (hp : Mem a p) (hq : Mem b q) :
    Contains (distBound a b) (sqDist p q) := norm_mem (sub_mem hp hq)

def roundedPair (e : PairExpr) : Rect :=
  (Exact.Interval.Rounded.outward (2^30) e.1.box, Exact.Interval.Rounded.outward (2^30) e.2.box)

def siteRectangles : Array Rect := Array.ofFn (fun i : Fin 30 => roundedPair (siteExpr i))
def contactRectangles : Array Rect := Array.ofFn (fun i : Fin 16 => roundedPair (boundaryExpr i))
def siteBox (i : Fin 30) : Rect := siteRectangles[i.val]'(by simp [siteRectangles])
def contactBox (i : Fin 16) : Rect := contactRectangles[i.val]'(by simp [contactRectangles])
def rBox : Bounds := Exact.Interval.Rounded.outward (2^30) radiusExpr.box

theorem pair_safe : (∀ i, (siteExpr i).1.safe = true ∧ (siteExpr i).2.safe = true) ∧
    (∀ i, (boundaryExpr i).1.safe = true ∧ (boundaryExpr i).2.safe = true) := by native_decide

theorem rounded_mem (e : PairExpr) (he : e.1.safe = true ∧ e.2.safe = true) :
    Mem (roundedPair e) (pointAt Root.exactRoot e) :=
  ⟨Exact.Interval.Rounded.outward_contains _ _ (Formula.sound Root.exactRoot_spec _ he.1),
    Exact.Interval.Rounded.outward_contains _ _ (Formula.sound Root.exactRoot_spec _ he.2)⟩

theorem site_mem (i : Fin 30) : Mem (siteBox i) (centers i) := by
  simpa only [siteBox,siteRectangles,Array.getElem_ofFn,site_binding] using
    rounded_mem (siteExpr i) (pair_safe.1 i)

theorem contact_mem (i : Fin 16) : Mem (contactBox i) (boundaryPointAt i) := by
  simpa only [contactBox,contactRectangles,Array.getElem_ofFn,boundaryPointAt] using
    rounded_mem (boundaryExpr i) (pair_safe.2 i)

theorem radius_mem : Contains rBox radius :=
  Exact.Interval.Rounded.outward_contains _ _ (Root.coord_mem Root.exactRoot_spec.1 15)

def Region (p : Point) : Prop :=
  (∃ i : Fin 42, InTriangle (centers (siteFaces i).a)
    (centers (siteFaces i).b) (centers (siteFaces i).c) p) ∨
  ∃ i : Fin 30, sqDist p (centers i) ≤ radius^2

inductive Leaf where
  | outside
  | site (i : Fin 30)
  | contact (i : Fin 16)
  | face (i : Fin 42)

def Leaf.check (b : Rect) : Leaf → Bool
  | .outside => decide (1 < (normBound b).lo)
  | .site i => decide ((distBound b (siteBox i)).hi ≤ (mulBounds rBox rBox).lo)
  | .contact i => decide ((distBound b (contactBox i)).hi ≤ (1/16 : ℚ)^2)
  | .face i =>
    let f := siteFaces i
    let a := siteBox f.a
    let c := siteBox f.b
    let d := siteBox f.c
    decide (0 ≤ (orientBound a c b).lo ∧ 0 ≤ (orientBound c d b).lo ∧ 0 ≤ (orientBound d a b).lo)

theorem site_orientations : ∀ i : Fin 42,
    0 < (orientBound (siteBox (siteFaces i).a) (siteBox (siteFaces i).b) (siteBox (siteFaces i).c)).lo := by
  native_decide

theorem orient_lo {a b c : Rect} {p q t : Point} (hp : Mem a p) (hq : Mem b q) (ht : Mem c t)
    (h : 0 ≤ (orientBound a b c).lo) : 0 ≤ orient p q t :=
  (show (0 : ℝ) ≤ ((orientBound a b c).lo : ℝ) by exact_mod_cast h).trans (orient_mem hp hq ht).1

theorem Leaf.sound (l : Leaf) {b : Rect} (h : l.check b = true)
    {p : Point} (hp : inUnitDisk p) (hb : Mem b p) : Region p := by
  cases l with
  | outside =>
    have hc : 1 < (normBound b).lo := of_decide_eq_true h
    have hreal : (1 : ℝ) < ((normBound b).lo : ℝ) := by exact_mod_cast hc
    have hp' : sqNorm p ≤ 1 := by simpa [inUnitDisk,sqDist,sqNorm] using hp
    exact (not_lt_of_ge hp' (hreal.trans_le (norm_mem hb).1)).elim
  | site i =>
    right
    have hu : (distBound b (siteBox i)).hi ≤ (mulBounds rBox rBox).lo := of_decide_eq_true h
    have hr := mulBounds_contains radius_mem radius_mem
    exact ⟨i, (dist_mem hb (site_mem i)).2.trans ((Rat.cast_le.mpr hu).trans (by simpa only [pow_two] using hr.1))⟩
  | contact i =>
    right
    apply near_boundary hp i
    have hc : (distBound b (contactBox i)).hi ≤ (1/16 : ℚ)^2 := of_decide_eq_true h
    have hcast : ((distBound b (contactBox i)).hi : ℝ) ≤ (((1/16 : ℚ)^2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hc
    apply (dist_mem hb (contact_mem i)).2.trans
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  | face i =>
    let f := siteFaces i
    have habc := orient_mem (site_mem f.a) (site_mem f.b) (site_mem f.c)
    have hgt : (0 : ℝ) < ((orientBound (siteBox f.a) (siteBox f.b) (siteBox f.c)).lo : ℝ) := by
      exact_mod_cast site_orientations i
    obtain ⟨hab,hbc,hca⟩ := of_decide_eq_true h
    left
    refine ⟨i, ?_⟩
    exact triangle_of_halfplanes (hgt.trans_le habc.1)
      (orient_lo (site_mem f.a) (site_mem f.b) hb hab)
      (orient_lo (site_mem f.b) (site_mem f.c) hb hbc)
      (orient_lo (site_mem f.c) (site_mem f.a) hb hca)

def firstHalf (b : Bounds) : Bounds := ⟨b.lo,(b.lo+b.hi)/2⟩
def lastHalf (b : Bounds) : Bounds := ⟨(b.lo+b.hi)/2,b.hi⟩
theorem half_mem {b : Bounds} {x : ℝ} (h : Contains b x) :
    Contains (firstHalf b) x ∨ Contains (lastHalf b) x := by
  rcases le_total x ((firstHalf b).hi : ℝ) with h1 | h1
  · exact Or.inl ⟨h.1,h1⟩
  · exact Or.inr ⟨h1,h.2⟩

inductive Tree where
  | leaf (l : Leaf)
  | splitX (l r : Tree)
  | splitY (l r : Tree)

def Tree.check : Tree → Rect → Bool
  | .leaf l, b => l.check b
  | .splitX l r, b => l.check (firstHalf b.1,b.2) && r.check (lastHalf b.1,b.2)
  | .splitY l r, b => l.check (b.1,firstHalf b.2) && r.check (b.1,lastHalf b.2)

theorem Tree.sound (t : Tree) (b : Rect) (h : t.check b = true)
    {p : Point} (hp : inUnitDisk p) (hb : Mem b p) : Region p := by
  induction t generalizing b with
  | leaf l => exact l.sound h hp hb
  | splitX l r hl hr =>
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h
    rcases half_mem hb.1 with h1 | h1
    · exact hl _ hc ⟨h1,hb.2⟩
    · exact hr _ hd ⟨h1,hb.2⟩
  | splitY l r hl hr =>
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h
    rcases half_mem hb.2 with h2 | h2
    · exact hl _ hc ⟨hb.1,h2⟩
    · exact hr _ hd ⟨hb.1,h2⟩

def readTree : ℕ → Exact.Certificate.CompactStream.Reader Tree
  | 0 => fun _ => none
  | fuel+1 => fun cur => do
    let (n,cur) ← Exact.Certificate.CompactStream.readNat cur
    if n = 0 then return (.leaf .outside,cur)
    else if h : n < 31 then return (.leaf (.site ⟨n-1,by omega⟩),cur)
    else if h : n < 47 then return (.leaf (.contact ⟨n-31,by omega⟩),cur)
    else if h : n < 89 then return (.leaf (.face ⟨n-47,by omega⟩),cur)
    else if n == 89 || n == 90 then
      let (l,cur) ← readTree fuel cur
      let (r,cur) ← readTree fuel cur
      return (if n=89 then .splitX l r else .splitY l r,cur)
    else none

def decodeTree (p : Exact.Certificate.CompactStream.Payload) : Option Tree := Exact.Certificate.CompactStream.parse p (readTree 40)

end DiskCovering.N30.Upper.Atlas
