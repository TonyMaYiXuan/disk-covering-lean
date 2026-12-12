module

public import DiskCovering.N24.Lower.B16.CapIntervals
public import DiskCovering.N24.Lower.B16.OriginalBoundaryPrices
public import DiskCovering.N24.Lower.B14.FacePrices

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafBoundary
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B16.OriginalFacePrice DiskCovering.Geometry.UnitDiskVoronoi Minimality.B13OwnerArea
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
noncomputable section

def cost (i j : Fin D.B) (f : D.Face) (v : Fin D.m) (w : Fin 11) : ℝ :=
  (cross (p D i) (p D j)/2-DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)/comparisonRadius^2-
    (B16.CapIntervals.price w:ℝ)*B13.OriginalTriangle.corner f v

/-- The same six-by-eleven support lines apply to all original one- and
two-step SOO faces of the single-leaf annulus, including faces at the leaf. -/
structure Lines : Prop where
  edge : ∀ (i : Fin D.B) (f : D.Face) (v : Fin D.m), v∈f.val →
    D.boundary.owner i∈f.val → D.boundary.owner (D.boundary.next i)∈f.val →
    v≠D.boundary.owner i → v≠D.boundary.owner (D.boundary.next i) →
    ∀ (k : Fin 6) (w : Fin 11),(B16.CapIntervals.ordinaryIntercept k w:ℝ)+(B16.CapIntervals.rate k:ℝ)*gap D i≤
      cost D i (D.boundary.next i) f v w
  ear : ∀ (i : Fin D.B) (ear f : D.Face) (v : Fin D.m),
    let j := D.boundary.next i
    let k := D.boundary.next j
    D.boundary.owner i∈ear.val → D.boundary.owner j∈ear.val → D.boundary.owner k∈ear.val →
    v∈f.val → D.boundary.owner i∈f.val → D.boundary.owner k∈f.val →
    v≠D.boundary.owner i → v≠D.boundary.owner k →
    ∀ (c : Fin 6) (w : Fin 11),(B16.CapIntervals.earIntercept c w:ℝ)+
      (B16.CapIntervals.rate c:ℝ)*(gap D i+gap D j)≤cost D i k f v w

theorem actual (hR : R≤comparisonRadius) (hb : D.B=14) : Lines D := by
  constructor
  · intro i f v vf fi fj vi vj k w
    have ne := D.boundary.neighbor_labels_ne (show 2≤D.B by omega) i
    have X := ordinary_read D hR i f v vf fi fj vi vj ne
    have nn := positive_gap D (D.rho_lt.le.trans hR) i
    have range : gap D i∈Set.Icc (0:ℝ) (2/3) :=
      ⟨nn,by linarith only [gap_bound D i,(angle_bounds D hR i).2,(angle_bounds D hR (D.boundary.next i)).2]⟩
    exact (B16.CapIntervals.ordinary_line k w range X.feasible (B16.ChordSupport.halfChord_range X)
      (by linarith only [X.halfChord_sq])).trans (X.charged _)
  · intro i ear f v
    dsimp only
    intro ei ej ek vf fi fk vi vk c w
    obtain ⟨range,X⟩ := (B16.OriginalBoundaryPrices.actual_of_count D hR (Or.inl hb)).twoStep i ear f v ei ej ek vf fi fk vi vk
    exact (B16.CapIntervals.ear_line c w range X.feasible (B16.ChordSupport.halfChord_range X)
      (by linarith only [X.halfChord_sq])).trans (X.charged _)

end
end DiskCovering.N24.Lower.B14.LeafBoundary
