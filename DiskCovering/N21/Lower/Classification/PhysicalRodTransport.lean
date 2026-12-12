module

public import DiskCovering.N21.Lower.Classification.RealVoronoi
public import DiskCovering.Geometry.Rod.ActualVoronoiRods

@[expose] public section

/-! A physical label is an actual site, an actual owner switch, or the unique
common point of an actual face.  Rod inequalities are proved from incidence
and the original prepared cover.  No independent rod-length field is stored.
The subsequent classification must still produce these actual incidences. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length length_le_of_sq_le sqNorm vsub)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi

noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def anchor (i : Fin D.B) : Point :=
  boundaryPoint (D.boundary.turns i.castSucc)

theorem anchor_unit (i : Fin D.B) : sqNorm (D.anchor i) = 1 :=
  boundaryPoint_sqNorm _

theorem anchor_left_rod (i : Fin D.B) :
    sqDist (D.anchor i) (D.center (D.boundary.owner i)) ≤ D.rho ^ 2 :=
  (D.anchor_rods i).1

/-- The right pin is the next left pin even when crossing the seam. -/
theorem anchor_right_rod (i : Fin D.B) :
    sqDist (D.anchor (D.boundary.next i))
      (D.center (D.boundary.owner i)) ≤ D.rho ^ 2 := by
  have h := ((Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods D.boundary) D.covering i).1
  rwa [D.boundary.switch_eq_next_start i] at h

end StrictVoronoiCover

/-- Every constructor retains the actual label in the one prepared diagram. -/
inductive PhysicalVertex {R : ℝ} (D : StrictVoronoiCover R) where
  | site : Fin D.m → PhysicalVertex D
  | anchor : Fin D.B → PhysicalVertex D
  | face : D.Face → PhysicalVertex D

namespace PhysicalVertex

variable {R : ℝ} {D : StrictVoronoiCover R}

def position : PhysicalVertex D → Point
  | .site i => D.center i
  | .anchor k => D.anchor k
  | .face f => D.witness f

/-- A rod is witnessed by actual nearest-site membership or by a genuine
endpoint of the same owner's responsibility arc. -/
inductive Rod : PhysicalVertex D → PhysicalVertex D → Prop where
  | anchor_left (k : Fin D.B) : Rod (.anchor k) (.site (D.boundary.owner k))
  | anchor_right (k : Fin D.B) :
      Rod (.anchor (D.boundary.next k)) (.site (D.boundary.owner k))
  | face_site (f : D.Face) (i : Fin D.m) (hi : i ∈ f.val) :
      Rod (.face f) (.site i)
  | symm {a b} : Rod a b → Rod b a

theorem sqDist_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

theorem Rod.length_bound {a b : PhysicalVertex D} (h : Rod a b) :
    sqDist a.position b.position ≤ D.rho ^ 2 := by
  induction h with
  | anchor_left k => exact D.anchor_left_rod k
  | anchor_right k => exact D.anchor_right_rod k
  | face_site f i hi => exact (Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) D.covering D.prepared.general_position.no_three hi
  | symm h ih => rw [sqDist_swap]; exact ih

theorem Rod.strict_length_bound {a b : PhysicalVertex D} (h : Rod a b) :
    length (vsub a.position b.position) < R := by
  have hlength : length (vsub a.position b.position) ≤ D.rho :=
    length_le_of_sq_le D.radius_nonneg h.length_bound
  exact hlength.trans_lt D.rho_lt

/-- A whole finite rod table uses one position map.  In particular, three
incidences with `.face f` use the same actual common witness. -/
theorem table_length_bounds {v e : ℕ} (labels : Fin v → PhysicalVertex D)
    (rods : Fin e → Fin v × Fin v)
    (hincidence : ∀ k, Rod (labels (rods k).1) (labels (rods k).2)) :
    ∀ k, sqDist ((labels (rods k).1).position)
      ((labels (rods k).2).position) ≤ D.rho ^ 2 := by
  intro k
  exact (hincidence k).length_bound

/-- Membership in one actual face supplies all three edges to its unique
physical witness and all three exact equal-distance identities. -/
theorem face_three_rods (f : D.Face) (sites : Fin 3 → Fin D.m)
    (hmember : ∀ k, sites k ∈ f.val) :
    (∀ k, sqDist (D.witness f) (D.center (sites k)) ≤ D.rho ^ 2) ∧
      (∀ i j, sqDist (D.witness f) (D.center (sites i)) =
        sqDist (D.witness f) (D.center (sites j))) := by
  exact ⟨fun k => (Rod.face_site f (sites k) (hmember k)).length_bound,
    fun i j => D.witness_equal_distance f (hmember i) (hmember j)⟩

end PhysicalVertex
end
end DiskCovering.N21.Lower.Classification
