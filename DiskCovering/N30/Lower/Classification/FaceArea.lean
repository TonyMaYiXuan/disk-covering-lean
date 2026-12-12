module

public import DiskCovering.N30.Lower.Classification.CentralBlock

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross sqNorm vsub)
open Geometry.Rod (orient)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical

/-- Twice the signed area of three points in one disk. The rational coefficient
comes from the two-dimensional determinant inequality with multiplier 45/26. -/
theorem triangle_area_charge (p q t w : Point) {r : ℝ}
    (hp : sqDist w p ≤ r ^ 2) (hq : sqDist w q ≤ r ^ 2) (ht : sqDist w t ≤ r ^ 2) :
    orient p q t ≤ (13 / 5 : ℝ) * r ^ 2 := by
  let u := vsub p q
  let v : Point := (p.1 + q.1 - 2 * t.1, p.2 + q.2 - 2 * t.2)
  have hdet : cross u v = 2 * orient p q t := by dsimp [u,v,cross,orient,vsub]; ring
  have hsum : 3 * sqNorm u + sqNorm v ≤ 6 * (sqDist w p + sqDist w q + sqDist w t) := by
    dsimp [u,v,sqNorm,sqDist,vsub]
    nlinarith only [sq_nonneg (p.1 + q.1 + t.1 - 3*w.1),
      sq_nonneg (p.2 + q.2 + t.2 - 3*w.2)]
  have hcs : (45/13 : ℝ) * cross u v ≤ 3 * sqNorm u + sqNorm v := by
    dsimp [cross,sqNorm]
    nlinarith only [sq_nonneg ((45/26 : ℝ) * u.1 - v.2),
      sq_nonneg ((45/26 : ℝ) * u.2 + v.1), sq_nonneg u.1, sq_nonneg u.2]
  linarith only [hsum,hcs,hdet,hp,hq,ht]

/-- The bound is summed over the actual clipped Voronoi faces. Interior oriented
edge terms cancel and every surviving term is a consecutive boundary-owner pair. -/
theorem outer_area_cap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ i : Fin D.B, cross (D.center (D.boundary.owner i))
      (D.center (D.boundary.owner (D.boundary.next i)))) ≤
        (D.faces.card : ℝ) * ((13/5 : ℝ) * D.rho ^ 2) := by
  classical
  let wt := fun e : Fin D.m × Fin D.m => cross (D.center e.1) (D.center e.2)
  have each (f : D.Face) : (∑ e ∈ directedEdges (positiveTriangle f), wt e) ≤
      (13/5 : ℝ) * D.rho ^ 2 := by
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hAB : (t.a,t.b) ≠ (t.b,t.c) := fun e => ht.1.1 (congrArg Prod.fst e)
    have hAC : (t.a,t.b) ≠ (t.c,t.a) := fun e => ht.2.2.1 (congrArg Prod.fst e).symm
    have hBC : (t.b,t.c) ≠ (t.c,t.a) := fun e => ht.2.1.1 (congrArg Prod.fst e)
    have hverts : t.vertices = f.val := positiveTriangle_vertices f
    have hrod (j : Fin D.m) (hj : j ∈ t.vertices) := D.witness_rods f (hverts ▸ hj)
    have ha := hrod t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hb := hrod t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hc := hrod t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have he : (∑ e ∈ directedEdges t, wt e) = orient (D.center t.a) (D.center t.b) (D.center t.c) := by
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton, wt]
      dsimp [orient, cross, vsub]
      ring
    exact he.le.trans (triangle_area_charge _ _ _ _ ha hb hc)
  have hsum := Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary (Finset.univ : Finset D.Face)
    (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt,cross]; ring)
  rw [(diagram_faces D).1] at hsum
  have hcycle : ∑ e ∈ outerEdges D.boundary, wt e =
      ∑ i : Fin D.B, wt (D.boundary.owner i,D.boundary.owner (D.boundary.next i)) := by
    rw [outerEdges, Finset.sum_image]
    intro i _ j _ he
    exact D.boundary.owner_injective (congrArg Prod.fst he)
  have hcard : Fintype.card D.Face = D.faces.card := by
    change Fintype.card ↥(voronoiFaces D.center) = (voronoiFaces D.center).card
    exact Fintype.card_coe _
  rw [hcycle] at hsum
  calc
    _ = ∑ f : D.Face, ∑ e ∈ directedEdges (positiveTriangle f), wt e := hsum.symm
    _ ≤ ∑ _f : D.Face, (13/5 : ℝ) * D.rho ^ 2 := Finset.sum_le_sum fun f _ => each f
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end DiskCovering.N30.Lower.Classification
