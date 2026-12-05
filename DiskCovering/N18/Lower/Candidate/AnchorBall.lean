module

public import DiskCovering.N18.Lower.Forest.Model
public import DiskCovering.N18.Root.Definition
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

namespace DiskCovering.N18.Candidate
open Forest RationalBoxTree
open scoped BigOperators

def isolationRadius : ℚ := 7/60

noncomputable def referenceAnchor (i : Fin 11) : Point :=
  (Root.vector ⟨2*i.val,by omega⟩, Root.vector ⟨2*i.val+1,by omega⟩)

def referenceX (i : Fin 11) : Interval.Bounds :=
  ⟨Root.x0Q ⟨2*i.val,by omega⟩-Root.innerRadius,
    Root.x0Q ⟨2*i.val,by omega⟩+Root.innerRadius⟩

def referenceY (i : Fin 11) : Interval.Bounds :=
  ⟨Root.x0Q ⟨2*i.val+1,by omega⟩-Root.innerRadius,
    Root.x0Q ⟨2*i.val+1,by omega⟩+Root.innerRadius⟩

theorem referenceX_contains (i : Fin 11) :
    Interval.Contains (referenceX i) (referenceAnchor i).1 := by
  simpa [referenceX,referenceAnchor,Interval.Contains] using
    Root.coordinate_bounds ⟨2*i.val,by omega⟩

theorem referenceY_contains (i : Fin 11) :
    Interval.Contains (referenceY i) (referenceAnchor i).2 := by
  simpa [referenceY,referenceAnchor,Interval.Contains] using
    Root.coordinate_bounds ⟨2*i.val+1,by omega⟩

structure TrigPointBounds where
  x : Interval.Bounds
  y : Interval.Bounds

def TrigPointBounds.check (p : TrigPointBounds) (u : ℚ) : Bool :=
  RationalTrig.checkCosTurn u p.x.lo p.x.hi &&
  RationalTrig.checkSinTurn u p.y.lo p.y.hi

theorem TrigPointBounds.contains (p : TrigPointBounds) (u : ℚ)
    (hc : p.check u = true) :
    Interval.Contains p.x (turnPoint (u : ℝ)).1 ∧
    Interval.Contains p.y (turnPoint (u : ℝ)).2 := by
  have hh : RationalTrig.checkCosTurn u p.x.lo p.x.hi = true ∧
      RationalTrig.checkSinTurn u p.y.lo p.y.hi = true := by
    simpa only [TrigPointBounds.check,Bool.and_eq_true] using hc
  exact ⟨RationalTrig.cosTurnBounds_sound _ _ _ hh.1,
    RationalTrig.sinTurnBounds_sound _ _ _ hh.2⟩

def endpointDistance (i : Fin 11) (p : TrigPointBounds) : Interval.Bounds :=
  let dx := Interval.subBounds p.x (referenceX i)
  let dy := Interval.subBounds p.y (referenceY i)
  Interval.addBounds (Interval.mulBounds dx dx) (Interval.mulBounds dy dy)

theorem endpointDistance_contains (i : Fin 11) (p : TrigPointBounds) (u : ℚ)
    (hc : p.check u = true) :
    Interval.Contains (endpointDistance i p)
      (sqDist (turnPoint (u : ℝ)) (referenceAnchor i)) := by
  have hh := p.contains u hc
  have hx := Interval.subBounds_contains hh.1 (referenceX_contains i)
  have hy := Interval.subBounds_contains hh.2 (referenceY_contains i)
  have hd := Interval.addBounds_contains (Interval.mulBounds_contains hx hx)
    (Interval.mulBounds_contains hy hy)
  simpa only [endpointDistance,sqDist,pow_two] using hd

/-- Every point of a short closed arc obeys a common squared-distance bound
once its two endpoints do.  This replaces an unchecked numerical assertion
about the interior of a LOCAL leaf. -/
theorem short_arc_distance_le {lo hi t d : ℝ} {p : Point}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (ht : lo ≤ t ∧ t ≤ hi)
    (hspan : hi-lo ≤ 1/2)
    (hl : sqDist (turnPoint lo) p ≤ d)
    (hh : sqDist (turnPoint hi) p ≤ d) :
    sqDist (turnPoint t) p ≤ d := by
  have hnorm (u : ℝ) : sqNorm (turnPoint u) = 1 := by
    simp [turnPoint,sqNorm,Real.cos_sq_add_sin_sq]
  have hsqrt : (Real.sqrt d)^2 = d := Real.sq_sqrt hd0
  have hcap : CircularCap (turnPoint lo) (turnPoint hi) (turnPoint t) :=
    UnitDiskVoronoi.boundaryPoint_short_arc_cap ht.1 ht.2 hspan
  have h := CircularCap.distance_le (r := Real.sqrt d) (hnorm lo) (hnorm hi)
    (by simpa only [hsqrt] using hd1)
    (by simpa only [hsqrt] using hl)
    (by simpa only [hsqrt] using hh) hcap
  simpa only [hsqrt] using h

structure AnchorBallCertificate where
  left : Fin 11 → TrigPointBounds
  right : Fin 11 → TrigPointBounds
  distance : Fin 11 → ℚ

def AnchorBallCertificate.check (c : AnchorBallCertificate) (b : QBox 12) : Bool :=
  decide (∀ i : Fin 11,
    0 ≤ b.lo i.succ ∧ b.lo i.succ ≤ b.hi i.succ ∧ b.hi i.succ ≤ 1 ∧
    b.hi i.succ-b.lo i.succ ≤ 1/2 ∧
    0 ≤ c.distance i ∧ c.distance i < 1) &&
  decide (∀ i, (c.left i).check (b.lo i.succ) = true ∧
    (c.right i).check (b.hi i.succ) = true ∧
    (endpointDistance i (c.left i)).hi ≤ c.distance i ∧
    (endpointDistance i (c.right i)).hi ≤ c.distance i) &&
  decide ((∑ i, c.distance i) ≤ isolationRadius^2)

/-- The reference points here are coordinates of `Root.vector`, the same
174-variable root used by `N18.radius`; no separately chosen approximate
candidate or uniqueness assertion is assumed. -/
theorem AnchorBallCertificate.sound (c : AnchorBallCertificate) (b : QBox 12)
    (hc : c.check b = true) (theta : Fin 12 → ℝ) (hb : b.Contains theta) :
    (∑ i : Fin 11, sqDist (turnPoint (theta i.succ)) (referenceAnchor i)) ≤
      (isolationRadius : ℝ)^2 := by
  have hh : ((∀ i : Fin 11,
      0 ≤ b.lo i.succ ∧ b.lo i.succ ≤ b.hi i.succ ∧ b.hi i.succ ≤ 1 ∧
      b.hi i.succ-b.lo i.succ ≤ 1/2 ∧ 0 ≤ c.distance i ∧ c.distance i < 1) ∧
      (∀ i, (c.left i).check (b.lo i.succ) = true ∧
        (c.right i).check (b.hi i.succ) = true ∧
        (endpointDistance i (c.left i)).hi ≤ c.distance i ∧
        (endpointDistance i (c.right i)).hi ≤ c.distance i)) ∧
      (∑ i, c.distance i) ≤ isolationRadius^2 := by
    simpa only [AnchorBallCertificate.check,Bool.and_eq_true,decide_eq_true_eq] using hc
  have hpoint (i : Fin 11) :
      sqDist (turnPoint (theta i.succ)) (referenceAnchor i) ≤ (c.distance i : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (c.distance i : ℝ) := by exact_mod_cast (hh.1.1 i).2.2.2.2.1
    have hr1 : (c.distance i : ℝ) < 1 := by exact_mod_cast (hh.1.1 i).2.2.2.2.2
    have hspan : (b.hi i.succ : ℝ)-(b.lo i.succ : ℝ) ≤ 1/2 := by
      have h := (Rat.cast_le (K := ℝ)).2 (hh.1.1 i).2.2.2.1
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    have hl := (endpointDistance_contains i (c.left i) _ (hh.1.2 i).1).2
    have hu := (endpointDistance_contains i (c.right i) _ (hh.1.2 i).2.1).2
    have hlq : ((endpointDistance i (c.left i)).hi : ℝ) ≤ (c.distance i : ℝ) := by
      exact_mod_cast (hh.1.2 i).2.2.1
    have huq : ((endpointDistance i (c.right i)).hi : ℝ) ≤ (c.distance i : ℝ) := by
      exact_mod_cast (hh.1.2 i).2.2.2
    exact short_arc_distance_le hr0 hr1 (hb i.succ) hspan (hl.trans hlq) (hu.trans huq)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hq : (∑ i, (c.distance i : ℝ)) ≤ (isolationRadius : ℝ)^2 := by
    exact_mod_cast hh.2
  exact hs.trans hq

noncomputable def anchorDistance (point : Vertex → Point) : ℝ :=
  ∑ i : Fin 11, sqDist (point (vertex i.succ.val)) (referenceAnchor i)

end DiskCovering.N18.Candidate
