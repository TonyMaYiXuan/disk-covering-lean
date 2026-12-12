module

public import DiskCovering.N22.Lower.Certificates.AngleTransport
public import DiskCovering.N22.Lower.Certificates.FaceRodTransport
public import DiskCovering.N22.Lower.Classification.OwnerRadius
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

/-!
Actual Voronoi realizations of the finite residual networks.

Every free center below is an actual site, every face vertex is the unique
witness of an actual face, and every pin is an endpoint of the same actual
boundary-owner cycle.  A single optional reflection acts on the whole network.
The finite layout checker prevents a face witness or a center from being
silently used as a circle pin.  Rod inequalities are conclusions of the
transport, rather than extra hypotheses attached to a proposed network.

The remaining input is exactly the geometric embedding of a retained
interface, its physical boundary phases, and its stated arc resources.
No assertion of existence of such an embedding is hidden in this module.
Source authored without a Lean execution environment.
-/

namespace DiskCovering.N22.Lower.Certificates.ActualNetworkTransport

open scoped BigOperators
open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi

inductive NodeRole (pins centers faces : ℕ) where
  | pin : Fin pins → NodeRole pins centers faces
  | center : Fin centers → NodeRole pins centers faces
  | witness : Fin faces → NodeRole pins centers faces
  deriving DecidableEq

/-- The actual producer uses the order pins, sites, face witnesses. -/
def orderedRoles (pins centers faces : ℕ) (i : Fin (pins+centers+faces)) :
    NodeRole pins centers faces :=
  if hp : i.val < pins then .pin ⟨i.val, hp⟩
  else if hc : i.val < pins+centers then .center ⟨i.val-pins, by omega⟩
  else .witness ⟨i.val-pins-centers, by omega⟩

def layoutCheck {v r t n f k c q p b : ℕ}
    (E : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k)
    (F : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate v r c q p b)
    (role : Fin v → NodeRole p c q) : Bool :=
  decide ((∀ i, role (F.center i)=.center i) ∧
    (∀ i, role (F.witness i)=.witness i) ∧
    (∀ i, role (F.pin i)=.pin i) ∧
    (∀ e, ∃ i, role (E.boundaryPair e).source=.pin i) ∧
    (∀ e, ∃ i, role (E.boundaryPair e).target=.pin i))

/-- A package of existing finite data and their actual checks.  There are
no real geometric assumptions among its fields. -/
structure CheckedInterface where
  vertices : ℕ
  rods : ℕ
  terms : ℕ
  coordinates : ℕ
  facets : ℕ
  rank : ℕ
  centers : ℕ
  faces : ℕ
  pins : ℕ
  boundaryRods : ℕ
  energy : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate vertices rods terms coordinates facets rank
  face : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate vertices rods centers faces pins boundaryRods
  angle : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate energy
  role : Fin vertices → NodeRole pins centers faces
  energy_checked : DiskCovering.N22.Lower.Certificates.EnergyInterface.check energy=true
  faces_checked : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check energy.rod face=true
  angles_checked : DiskCovering.N22.Lower.Certificates.AngleTransport.check energy angle=true
  layout_checked : layoutCheck energy face role=true
  cap_eq : energy.cap=63312864959/250000000000

namespace CheckedInterface

theorem layout (T : CheckedInterface) :
    (∀ i, T.role (T.face.center i)=.center i) ∧
    (∀ i, T.role (T.face.witness i)=.witness i) ∧
    (∀ i, T.role (T.face.pin i)=.pin i) ∧
    (∀ e, ∃ i, T.role (T.energy.boundaryPair e).source=.pin i) ∧
    (∀ e, ∃ i, T.role (T.energy.boundaryPair e).target=.pin i) := by
  have h := T.layout_checked
  unfold layoutCheck at h
  exact of_decide_eq_true h

theorem cap_real (T : CheckedInterface) : (T.energy.cap : ℝ)=DiskCovering.N22.Lower.Residual.U := by
  rw [T.cap_eq]
  norm_num [DiskCovering.N22.Lower.Residual.U]

end CheckedInterface

noncomputable section

/-- Reflection is global.  Reversing a combinatorial template does not
reflect its different face or pin occurrences independently. -/
def mirror (reverse : Bool) (p : Point) : Point :=
  if reverse then (p.1,-p.2) else p

theorem mirror_sqDist (reverse : Bool) (p q : Point) :
    sqDist (mirror reverse p) (mirror reverse q)=sqDist p q := by
  cases reverse <;> simp [mirror, sqDist]
  ring

theorem mirror_boundaryPoint (reverse : Bool) (u : ℝ) :
    mirror reverse (boundaryPoint u)=
      boundaryPoint (if reverse then -u else u) := by
  cases reverse <;> simp [mirror, boundaryPoint, Real.cos_neg, Real.sin_neg]

/-- The pin is one of the two endpoints of this same owner's actual arc.
Point equality permits the one-turn seam without duplicating an owner. -/
def EndpointOf (D : StrictVoronoiCover) (p : Fin (D.B+1)) (i : Fin D.m) : Prop :=
  ∃ k : Fin D.B, i=D.boundary.owner k ∧
    (boundaryPoint (D.boundary.turns p)=boundaryPoint (D.boundary.turns k.castSucc) ∨
     boundaryPoint (D.boundary.turns p)=boundaryPoint (D.boundary.turns k.succ))

theorem endpoint_rod (D : StrictVoronoiCover) {p : Fin (D.B+1)} {i : Fin D.m}
    (h : EndpointOf D p i) :
    sqDist (boundaryPoint (D.boundary.turns p)) (D.center i) ≤ DiskCovering.N22.Lower.Residual.U^2 := by
  rcases h with ⟨k, hi, hp | hp⟩
  · rw [hi, hp]
    exact (D.pin_rods_U k).1
  · rw [hi, hp]
    exact (D.pin_rods_U k).2

/-- Only actual finite labels and actual incidences are supplied by a
geometric normal form.  No distance, energy, or positivity is an input. -/
structure ActualData (D : StrictVoronoiCover) (T : CheckedInterface) where
  site : Fin T.centers → Fin D.m
  face : Fin T.faces → D.Face
  pin : Fin T.pins → Fin (D.B+1)
  face_mem : ∀ f j, site (T.face.face f j) ∈ (face f).val
  endpoint : ∀ e, EndpointOf D (pin (T.face.boundary e).1)
    (site (T.face.boundary e).2)

namespace ActualData

variable {D : StrictVoronoiCover} {T : CheckedInterface} (A : ActualData D T)

def nodePoint (reverse : Bool) : NodeRole T.pins T.centers T.faces → Point
  | .pin i => mirror reverse (boundaryPoint (D.boundary.turns (A.pin i)))
  | .center i => mirror reverse (D.center (A.site i))
  | .witness i => mirror reverse (D.witness (A.face i))

def realization (reverse : Bool) (v : Fin T.vertices) : Point :=
  A.nodePoint reverse (T.role v)

theorem center_eq (reverse : Bool) (i : Fin T.centers) :
    A.realization reverse (T.face.center i)=mirror reverse (D.center (A.site i)) := by
  simp only [realization, (T.layout).1 i, nodePoint]

theorem witness_eq (reverse : Bool) (i : Fin T.faces) :
    A.realization reverse (T.face.witness i)=mirror reverse (D.witness (A.face i)) := by
  simp only [realization, (T.layout).2.1 i, nodePoint]

theorem pin_eq (reverse : Bool) (i : Fin T.pins) :
    A.realization reverse (T.face.pin i)=
      mirror reverse (boundaryPoint (D.boundary.turns (A.pin i))) := by
  simp only [realization, (T.layout).2.2.1 i, nodePoint]

theorem face_rods (reverse : Bool) (f : Fin T.faces) (j : Fin 3) :
    sqDist (A.realization reverse (T.face.witness f))
      (A.realization reverse (T.face.center (T.face.face f j))) ≤
        (T.energy.cap : ℝ)^2 := by
  rw [A.witness_eq, A.center_eq, mirror_sqDist, T.cap_real]
  exact D.witness_rod_U (A.face f) (A.face_mem f j)

theorem boundary_rods (reverse : Bool) (e : Fin T.boundaryRods) :
    sqDist (A.realization reverse (T.face.pin (T.face.boundary e).1))
      (A.realization reverse (T.face.center (T.face.boundary e).2)) ≤
        (T.energy.cap : ℝ)^2 := by
  rw [A.pin_eq, A.center_eq, mirror_sqDist, T.cap_real]
  exact endpoint_rod D (A.endpoint e)

theorem all_rods (reverse : Bool) (e : Fin T.rods) :
    sqDist (A.realization reverse (T.energy.rod e).source)
      (A.realization reverse (T.energy.rod e).target) ≤ (T.energy.cap : ℝ)^2 :=
  DiskCovering.N22.Lower.Certificates.FaceRodTransport.rods_from_faces T.energy.rod T.face T.faces_checked
    (A.realization reverse) (T.energy.cap : ℝ)
    (A.face_rods reverse) (A.boundary_rods reverse) e

/-- The angular input mentions the actual endpoint at each pin node.  The
two endpoints of every Schur pair are then transported by the checked layout.
All rows use the same `x`, including shared owner-resource facets. -/
theorem excludes (reverse : Bool) (rotation : ℝ) (x : Fin T.coordinates → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i=1)
    (hfacet : ∀ p, 0 ≤ ∑ i, (T.energy.facet p i : ℝ)*x i)
    (hphase : ∀ v i, T.role v=.pin i →
      mirror reverse (boundaryPoint (D.boundary.turns (A.pin i)))=
        DiskCovering.N22.Lower.Certificates.AngleTransport.pinPoint T.angle rotation x v) : False := by
  apply DiskCovering.N22.Lower.Certificates.AngleTransport.excludes T.energy T.energy_checked T.angle T.angles_checked
    (A.realization reverse) rotation x (A.all_rods reverse) hx hsum hfacet
  intro e
  obtain ⟨i, hi⟩ := (T.layout).2.2.2.1 e
  obtain ⟨j, hj⟩ := (T.layout).2.2.2.2 e
  constructor
  · simpa only [realization, hi, nodePoint] using
      hphase (T.energy.boundaryPair e).source i hi
  · simpa only [realization, hj, nodePoint] using
      hphase (T.energy.boundaryPair e).target j hj

/-- A real phase identity may cross the seam by any integer number of
turns.  This is converted to equality of the actual physical pin points. -/
theorem phase_of_integer_turn (reverse : Bool) (rotation : ℝ)
    (x : Fin T.coordinates → ℝ) (v : Fin T.vertices) (i : Fin T.pins)
    (z : ℤ)
    (h : (if reverse then -(D.boundary.turns (A.pin i))
          else D.boundary.turns (A.pin i)) =
      rotation/(2*Real.pi)+DiskCovering.N22.Lower.Certificates.AngleTransport.pinTurn T.angle x v+(z : ℝ)) :
    mirror reverse (boundaryPoint (D.boundary.turns (A.pin i)))=
      DiskCovering.N22.Lower.Certificates.AngleTransport.pinPoint T.angle rotation x v := by
  rw [mirror_boundaryPoint, h, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift]
  have hπ : 2*Real.pi ≠ 0 := by positivity
  have he : 2*Real.pi*(rotation/(2*Real.pi)+DiskCovering.N22.Lower.Certificates.AngleTransport.pinTurn T.angle x v)=
      rotation+2*Real.pi*DiskCovering.N22.Lower.Certificates.AngleTransport.pinTurn T.angle x v := by
    field_simp [hπ]
  simp only [boundaryPoint, DiskCovering.N22.Lower.Certificates.AngleTransport.pinPoint, he]

end ActualData
end
end DiskCovering.N22.Lower.Certificates.ActualNetworkTransport
