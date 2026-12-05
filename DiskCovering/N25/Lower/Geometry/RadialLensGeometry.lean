module

public import DiskCovering.N25.Lower.Energy.RadialLens
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity



@[expose] public section

/-! The radial obstruction evaluated on the original witness and center.
The deep site is not translated to the origin, and no radius or angle is
chosen independently of these two actual points. -/

namespace DiskCovering.RadialLensGeometry

open SupportCapacity SupportCapacityGeometry RadialNormalization
open UnitDiskVoronoi UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

theorem turn_radians (w p : Point) :
    2*Real.pi*SignedAngle.turn w p=SignedAngle.value w p := by
  unfold SignedAngle.turn
  field_simp [Real.pi_ne_zero]

theorem actual_physical {w p : Point} {u a : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    RadialLens.Physical u a (SignedAngle.turn w p) := by
  have hT:=(radial_bounds hu hbound ha).2.2.2.2
  have hfar : u<u*(radialT u a-1) := by
    nlinarith [mul_pos hu (show 0<radialT u a-2 by linarith)]
  have hv:=disk_center_view_bound hu.le hfar hw hp
  have he : u/(u*(radialT u a-1))=1/(radialT u a-1) := by
    field_simp [hu.ne',show radialT u a-1≠0 by linarith]
  rw [he] at hv
  have hangle : VectorAngle.angle w p≤Real.arcsin (1/(radialT u a-1)) := by
    exact (div_le_div_iff_of_pos_right (by positivity : 0<2*Real.pi)).mp hv
  refine ⟨ha,?_⟩
  rw [turn_radians,SignedAngle.abs_value]
  exact hangle

theorem actual_lower {w p : Point} {u a : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    RadialLens.obstruction u a (SignedAngle.turn w p)≤length p/u := by
  have hdomain:=RadialLens.physical_domain hu hbound (actual_physical hu hbound ha hw hp)
  have hr : radialT u a-1≤length w/u := (le_div_iff₀ hu).mpr (by nlinarith)
  have hgram:=SignedAngle.gram_value w p
  have hid : (length p/u)^2+(length w/u)^2-
      2*(length p/u)*(length w/u)*Real.cos (SignedAngle.value w p)=sqDist w p/u^2 := by
    field_simp [hu.ne']
    rw [length_sq,length_sq,sqDist_eq,hgram]
    ring
  have hd : (length p/u)^2+(length w/u)^2-
      2*(length p/u)*(length w/u)*Real.cos (SignedAngle.value w p)≤1 := by
    rw [hid]
    exact (div_le_one (sq_pos_of_pos hu)).mpr hp
  unfold RadialLens.obstruction
  rw [turn_radians]
  apply RadialLens.lower_of_distance hdomain.1 hr
    (div_nonneg (length_nonneg _) hu.le) _ hd
  have hc:=RadialLens.cos_pos hdomain
  rw [turn_radians] at hc
  exact hc.le

theorem obstruction_neg (u a g : ℝ) :
    RadialLens.obstruction u a (-g)=RadialLens.obstruction u a g := by
  unfold RadialLens.obstruction RadialLens.value RadialLens.root
  simp only [mul_neg,Real.cos_neg,Real.sin_neg,neg_sq]

theorem signed_actual_physical {w p : Point} {u a ε : ℝ}
    (hε : ε=1 ∨ ε=-1)
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    RadialLens.Physical u a (ε*SignedAngle.turn w p) := by
  have hh:=actual_physical hu hbound ha hw hp
  rcases hε with rfl|rfl
  · simpa using hh
  · simpa only [RadialLens.Physical,neg_one_mul,mul_neg,abs_neg] using hh

theorem signed_actual_lower {w p : Point} {u a ε : ℝ}
    (hε : ε=1 ∨ ε=-1)
    (hu : 0<u) (hbound : 17*u^2≤1) (ha : a∈physicalDomain u)
    (hw : u*(radialT u a-1)≤length w) (hp : sqDist w p≤u^2) :
    RadialLens.obstruction u a (ε*SignedAngle.turn w p)≤length p/u := by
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
    RadialLens.Physical u (C.arcShare i) (ε*SignedAngle.turn f.witness (c p)) ∧
      RadialLens.obstruction u (C.arcShare i)
        (ε*SignedAngle.turn f.witness (c p))≤length (c p)/u := by
  have ha:=C.arcShare_physical h hρ hc i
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
    RadialLens.Physical u (C.arcShare i) (viewShare f.witness (c p)) ∧
      RadialLens.obstruction u (C.arcShare i)
        (viewShare f.witness (c p))≤length (c p)/u := by
  have he : viewShare f.witness (c p)=|SignedAngle.turn f.witness (c p)| := by
    rw [SignedAngle.abs_turn]
    rfl
  rw [he]
  by_cases hg : 0≤SignedAngle.turn f.witness (c p)
  · have hh:=outside_face_lower C h hρ hc hu hbound i f hi p hp
      (ε:=1) (Or.inl rfl)
    simpa only [one_mul,abs_of_nonneg hg] using hh
  · have hh:=outside_face_lower C h hρ hc hu hbound i f hi p hp
      (ε:=-1) (Or.inr rfl)
    simpa only [neg_one_mul,abs_of_neg (lt_of_not_ge hg)] using hh


end
end DiskCovering.RadialLensGeometry
