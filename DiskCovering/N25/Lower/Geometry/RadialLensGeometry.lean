module

public import DiskCovering.N25.Lower.Energy.RadialLens
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity



@[expose] public section

/-! The radial obstruction evaluated on the original witness and center.
The deep site is not translated to the origin, and no radius or angle is
chosen independently of these two actual points. -/

namespace DiskCovering.N25.Lower.Geometry.RadialLensGeometry
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqDist_eq)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

theorem turn_radians (w p : Point) :
    2*Real.pi*DiskCovering.Geometry.Basic.SignedAngle.turn w p=DiskCovering.Geometry.Basic.SignedAngle.value w p := by
  unfold DiskCovering.Geometry.Basic.SignedAngle.turn
  field_simp [Real.pi_ne_zero]

theorem actual_physical {w p : Point} {u a : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    DiskCovering.N25.Lower.Energy.RadialLens.Physical u a (DiskCovering.Geometry.Basic.SignedAngle.turn w p) := by
  have hT:=(radial_bounds hu hbound ha).2.2.2.2
  have hfar : u<u*(radialT u a-1) := by
    nlinarith [mul_pos hu (show 0<radialT u a-2 by linarith)]
  have hv:=disk_center_view_bound hu.le hfar hw hp
  have he : u/(u*(radialT u a-1))=1/(radialT u a-1) := by
    field_simp [hu.ne',show radialT u a-1≠0 by linarith]
  rw [he] at hv
  have hangle : DiskCovering.Geometry.Basic.VectorAngle.angle w p≤Real.arcsin (1/(radialT u a-1)) := by
    exact (div_le_div_iff_of_pos_right (by positivity : 0<2*Real.pi)).mp hv
  refine ⟨ha,?_⟩
  rw [turn_radians,DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  exact hangle

theorem actual_lower {w p : Point} {u a : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    DiskCovering.N25.Lower.Energy.RadialLens.obstruction u a (DiskCovering.Geometry.Basic.SignedAngle.turn w p)≤length p/u := by
  have hdomain:=DiskCovering.N25.Lower.Energy.RadialLens.physical_domain hu hbound (actual_physical hu hbound ha hw hp)
  have hr : radialT u a-1≤length w/u := (le_div_iff₀ hu).mpr (by nlinarith)
  have hgram:=DiskCovering.Geometry.Basic.SignedAngle.gram_value w p
  have hid : (length p/u)^2+(length w/u)^2-
      2*(length p/u)*(length w/u)*Real.cos (DiskCovering.Geometry.Basic.SignedAngle.value w p)=sqDist w p/u^2 := by
    field_simp [hu.ne']
    rw [length_sq,length_sq,sqDist_eq,hgram]
    ring
  have hd : (length p/u)^2+(length w/u)^2-
      2*(length p/u)*(length w/u)*Real.cos (DiskCovering.Geometry.Basic.SignedAngle.value w p)≤1 := by
    rw [hid]
    exact (div_le_one (sq_pos_of_pos hu)).mpr hp
  unfold DiskCovering.N25.Lower.Energy.RadialLens.obstruction
  rw [turn_radians]
  apply DiskCovering.N25.Lower.Energy.RadialLens.lower_of_distance hdomain.1 hr
    (div_nonneg (length_nonneg _) hu.le) _ hd
  have hc:=DiskCovering.N25.Lower.Energy.RadialLens.cos_pos hdomain
  rw [turn_radians] at hc
  exact hc.le

theorem obstruction_neg (u a g : ℝ) :
    DiskCovering.N25.Lower.Energy.RadialLens.obstruction u a (-g)=DiskCovering.N25.Lower.Energy.RadialLens.obstruction u a g := by
  unfold DiskCovering.N25.Lower.Energy.RadialLens.obstruction DiskCovering.N25.Lower.Energy.RadialLens.value DiskCovering.N25.Lower.Energy.RadialLens.root
  simp only [mul_neg,Real.cos_neg,Real.sin_neg,neg_sq]

theorem signed_actual_physical {w p : Point} {u a ε : ℝ}
    (hε : ε=1 ∨ ε=-1)
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    DiskCovering.N25.Lower.Energy.RadialLens.Physical u a (ε*DiskCovering.Geometry.Basic.SignedAngle.turn w p) := by
  have hh:=actual_physical hu hbound ha hw hp
  rcases hε with rfl|rfl
  · simpa using hh
  · simpa only [DiskCovering.N25.Lower.Energy.RadialLens.Physical,neg_one_mul,mul_neg,abs_neg] using hh

theorem signed_actual_lower {w p : Point} {u a ε : ℝ}
    (hε : ε=1 ∨ ε=-1)
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    DiskCovering.N25.Lower.Energy.RadialLens.obstruction u a (ε*DiskCovering.Geometry.Basic.SignedAngle.turn w p)≤length p/u := by
  have hh:=actual_lower hu hbound ha hw hp
  rcases hε with rfl|rfl
  · simpa using hh
  · simpa only [neg_one_mul,obstruction_neg] using hh

/-- The outside face supplies both the radial witness bound and the
actual bar to the endpoint, from the same covering. -/
theorem outside_face_lower {n : ℕ} {c : Fin n→Point} {ρ u : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c ρ) (hρ : ρ<1/2)
    (hc : covers n c u) (hu : 0<u) (hbound : 17*u^2≤1)
    (i : Fin C.count) (f : VoronoiFace c) (hi : C.owner i∈f.val)
    (p : Fin n) (hp : p∈f.val) {ε : ℝ} (hε : ε=1 ∨ ε=-1) :
    DiskCovering.N25.Lower.Energy.RadialLens.Physical u ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) (ε*DiskCovering.Geometry.Basic.SignedAngle.turn f.witness (c p)) ∧
      DiskCovering.N25.Lower.Energy.RadialLens.obstruction u ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)
        (ε*DiskCovering.Geometry.Basic.SignedAngle.turn f.witness (c p))≤length (c p)/u := by
  have ha:=(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hρ hc i
  have hw:=boundary_face_witness_radial C hc hu h.no_three_collinear i f hi
  have hd:=cell_distance_le hc (f.witness_mem h.no_three_collinear p hp)
  exact ⟨signed_actual_physical hε hu hbound ha hw hd,
    signed_actual_lower hε hu hbound ha hw hd⟩

/-- The unsigned half-angle is the absolute value of the same actual
principal turn.  This convenient form does not choose a polar-lift branch. -/
theorem outside_face_absolute {n : ℕ} {c : Fin n→Point} {ρ u : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c ρ) (hρ : ρ<1/2)
    (hc : covers n c u) (hu : 0<u) (hbound : 17*u^2≤1)
    (i : Fin C.count) (f : VoronoiFace c) (hi : C.owner i∈f.val)
    (p : Fin n) (hp : p∈f.val) :
    DiskCovering.N25.Lower.Energy.RadialLens.Physical u ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) (viewShare f.witness (c p)) ∧
      DiskCovering.N25.Lower.Energy.RadialLens.obstruction u ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)
        (viewShare f.witness (c p))≤length (c p)/u := by
  have he : viewShare f.witness (c p)=|DiskCovering.Geometry.Basic.SignedAngle.turn f.witness (c p)| := by
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    rfl
  rw [he]
  by_cases hg : 0≤DiskCovering.Geometry.Basic.SignedAngle.turn f.witness (c p)
  · have hh:=outside_face_lower C h hρ hc hu hbound i f hi p hp
      (ε:=1) (Or.inl rfl)
    simpa only [one_mul,abs_of_nonneg hg] using hh
  · have hh:=outside_face_lower C h hρ hc hu hbound i f hi p hp
      (ε:=-1) (Or.inr rfl)
    simpa only [neg_one_mul,abs_of_neg (lt_of_not_ge hg)] using hh


end
end DiskCovering.N25.Lower.Geometry.RadialLensGeometry
