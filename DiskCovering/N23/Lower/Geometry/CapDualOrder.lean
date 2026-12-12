module

public import DiskCovering.N23.Lower.Classification.Incidence
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

@[expose] public section

/-! The signed Delaunay condition at one physical cap base.  The first
identity is polynomial in the same four sites.  Its sign follows from
the original face's empty circumcircle, before introducing coordinates
on a chord or replacing a witness by a variable.  The two radius gates
below are likewise consequences of original face witnesses. -/
namespace DiskCovering.N23.Lower.Geometry.CapDualOrder
open DiskCovering.Geometry.Basic (cross dot vsub)
open DiskCovering.Geometry.Rod (orient)

open Energy.SupportCapacity.SupportCapacityGeometry

/-- A division-free version of the order of the two circumcenters along
the perpendicular bisector.  The denominator 4 is a fixed rational. -/
noncomputable def balance (a b s t : Point) : ℝ :=
  orient a b s*(sqDist t (edgeMidpoint a b)-sqDist a b/4)-
    orient a b t*(sqDist s (edgeMidpoint a b)-sqDist a b/4)

theorem balance_eq_power (a b s t w : Point) :
    balance a b s t =
      orient a b s*(sqDist w t-sqDist w a)-
      orient a b t*(sqDist w s-sqDist w a)+
      cross (vsub s a) (vsub t a)*(sqDist w b-sqDist w a) := by
  dsimp [balance,edgeMidpoint,orient,cross,vsub,sqDist]
  ring

theorem balance_eq_tied_power {a b s t w : Point}
    (hab : sqDist w a=sqDist w b) (has : sqDist w a=sqDist w s) :
    balance a b s t=orient a b s*(sqDist w t-sqDist w a) := by
  rw [balance_eq_power,←hab,←has]
  ring

theorem balance_nonneg_of_nearest {a b s t w : Point}
    (hab : sqDist w a=sqDist w b) (has : sqDist w a=sqDist w s)
    (hs : 0≤orient a b s) (ht : sqDist w a≤sqDist w t) :
    0≤balance a b s t := by
  rw [balance_eq_tied_power hab has]
  exact mul_nonneg hs (sub_nonneg.mpr ht)

theorem balance_pos_of_farther {a b s t w : Point}
    (hab : sqDist w a=sqDist w b) (has : sqDist w a=sqDist w s)
    (hs : 0<orient a b s) (ht : sqDist w a<sqDist w t) :
    0<balance a b s t := by
  rw [balance_eq_tied_power hab has]
  exact mul_pos hs (sub_pos.mpr ht)

/-- The rank-two projection identity.  With y the inner signed height
times the base length and w the opposite outer height, its right side is
`(y+w)*y*w+w*p^2+y*q^2-(y+w)*length^4/4`.  Thus the Delaunay product
constraint uses the actual chord projections, not independent heights. -/
theorem balance_projection (a b s t : Point) :
    sqDist a b*balance a b s t=
      let d := vsub b a
      let m := edgeMidpoint a b
      let y := orient a b s
      let w := -orient a b t
      let p := dot d (vsub s m)
      let q := dot d (vsub t m)
      (y+w)*y*w+w*p^2+y*q^2-(y+w)*(sqDist a b)^2/4 := by
  dsimp [balance,edgeMidpoint,orient,cross,vsub,sqDist,dot]
  ring

/-- The actual squared circumradius, with its positive area denominator
cleared. This is valid without a separate circumcenter formula. -/
theorem tied_circle_product {a b s w : Point}
    (hab : sqDist w a=sqDist w b) (has : sqDist w a=sqDist w s) :
    sqDist a b*sqDist a s*sqDist b s=
      4*sqDist w a*(orient a b s)^2 := by
  have hb : sqDist w b=sqDist w a+sqDist a b-
      2*dot (vsub w a) (vsub b a) := by
    dsimp [sqDist,dot,vsub]
    ring
  have hs : sqDist w s=sqDist w a+sqDist a s-
      2*dot (vsub w a) (vsub s a) := by
    dsimp [sqDist,dot,vsub]
    ring
  have hu : dot (vsub w a) (vsub b a)=sqDist a b/2 := by linarith
  have hv : dot (vsub w a) (vsub s a)=sqDist a s/2 := by linarith
  have hg : sqDist w a*(orient a b s)^2=
      sqDist a s*(dot (vsub w a) (vsub b a))^2-
      2*dot (vsub b a) (vsub s a)*dot (vsub w a) (vsub b a)*
        dot (vsub w a) (vsub s a)+
      sqDist a b*(dot (vsub w a) (vsub s a))^2 := by
    dsimp [sqDist,orient,cross,vsub,dot]
    ring
  have hbs : sqDist b s=sqDist a b+sqDist a s-
      2*dot (vsub b a) (vsub s a) := by
    dsimp [sqDist,dot,vsub]
    ring
  rw [hu,hv] at hg
  rw [hbs]
  nlinarith only [hg]

theorem good_face_polynomial {a b s w : Point} {r : ℝ}
    (hab : sqDist w a=sqDist w b) (has : sqDist w a=sqDist w s)
    (hr : sqDist w a≤r^2) :
    sqDist a b*sqDist a s*sqDist b s≤4*r^2*(orient a b s)^2 := by
  rw [tied_circle_product hab has]
  have hh:=mul_le_mul_of_nonneg_right hr (sq_nonneg (orient a b s))
  nlinarith only [hh]

end DiskCovering.N23.Lower.Geometry.CapDualOrder

namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem face_third_orientation (f : D.Face) {a b s : Fin D.m}
    (he : (a,b)∈directedEdges (positiveTriangle f))
    (hs : s∈f.val) (hsa : s≠a) (hsb : s≠b) :
    0<orient (D.center a) (D.center b) (D.center s) := by
  obtain ⟨d,hd,ha,hb,hab,hbd,had,hpos⟩:=
    directed_edge_owners D.normalizedCover f he
  have hf:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hab hsa.symm hsb.symm ha hb hs
  have hds : d=s := by
    rw [hf] at hd
    rcases (show d=a ∨ d=b ∨ d=s by simpa using hd) with hd | hd | hd
    · exact (had hd.symm).elim
    · exact (hbd hd.symm).elim
    · exact hd
  simpa only [hds] using hpos

/-- The true face witness supplies both ties and the radius bound. -/
theorem face_radius_polynomial (f : D.Face) {a b s : Fin D.m}
    (ha : a∈f.val) (hb : b∈f.val) (hs : s∈f.val) :
    sqDist (D.center a) (D.center b)*sqDist (D.center a) (D.center s)*
        sqDist (D.center b) (D.center s)≤
      4*D.rho^2*(orient (D.center a) (D.center b) (D.center s))^2 := by
  have hwa:=D.witness_nearest f ha
  have hwb:=D.witness_nearest f hb
  have hws:=D.witness_nearest f hs
  exact DiskCovering.N23.Lower.Geometry.CapDualOrder.good_face_polynomial
    (le_antisymm (hwa.2 b) (hwb.2 a))
    (le_antisymm (hwa.2 s) (hws.2 a)) (D.witness_rods f ha)

/-- Every fourth original site obeys the exact polynomial empty-circle
inequality of this face. The fourth site need not be an invented cap tip. -/
theorem face_dual_balance_nonneg (f : D.Face) {a b s : Fin D.m}
    (he : (a,b)∈directedEdges (positiveTriangle f))
    (hs : s∈f.val) (hsa : s≠a) (hsb : s≠b) (t : Fin D.m) :
    0≤DiskCovering.N23.Lower.Geometry.CapDualOrder.balance (D.center a) (D.center b) (D.center s) (D.center t) := by
  obtain ⟨_,_,ha,hb,_,_,_,_⟩:=directed_edge_owners D.normalizedCover f he
  have hwa:=D.witness_nearest f ha
  have hwb:=D.witness_nearest f hb
  have hws:=D.witness_nearest f hs
  exact DiskCovering.N23.Lower.Geometry.CapDualOrder.balance_nonneg_of_nearest
    (le_antisymm (hwa.2 b) (hwb.2 a))
    (le_antisymm (hwa.2 s) (hws.2 a))
    ((face_third_orientation D) f he hs hsa hsb).le (hwa.2 t)

/-- General position makes the same actual Delaunay condition strict. -/
theorem face_dual_balance_pos (f : D.Face) {a b s t : Fin D.m}
    (he : (a,b)∈directedEdges (positiveTriangle f))
    (hs : s∈f.val) (hsa : s≠a) (hsb : s≠b) (ht : t∉f.val) :
    0<DiskCovering.N23.Lower.Geometry.CapDualOrder.balance (D.center a) (D.center b) (D.center s) (D.center t) := by
  obtain ⟨_,_,ha,hb,hab,_,_,_⟩:=directed_edge_owners D.normalizedCover f he
  have hat : a≠t := by intro h;exact ht (h ▸ ha)
  have hbt : b≠t := by intro h;exact ht (h ▸ hb)
  have hst : s≠t := by intro h;exact ht (h ▸ hs)
  have hfar:=face_strictly_farther D.normalizedCover f
    hab hsa.symm hat hsb.symm hbt hst ha hb hs
  have hwa:=D.witness_nearest f ha
  have hwb:=D.witness_nearest f hb
  have hws:=D.witness_nearest f hs
  exact DiskCovering.N23.Lower.Geometry.CapDualOrder.balance_pos_of_farther
    (le_antisymm (hwa.2 b) (hwb.2 a))
    (le_antisymm (hwa.2 s) (hws.2 a))
    ((face_third_orientation D) f he hs hsa hsb) hfar

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
