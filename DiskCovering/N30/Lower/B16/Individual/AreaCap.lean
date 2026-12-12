module

public import DiskCovering.N30.Lower.Classification.FaceArea

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross sqNorm sqNorm_nonneg vsub)
open Geometry.Rod (orient)

def triangleCap : ℚ := 12990381057 / 10^10

namespace PhysicalFloor

open DiskCovering.N30.Lower.Classification Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators Classical
noncomputable section

/-- A rational multiplier below √3 gives the twice-area constant used by these
rows, with the original three distances measured about one face witness. -/
theorem triangle_cap (p q t w : Point) {r : ℝ}
    (hp : sqDist w p ≤ r^2) (hq : sqDist w q ≤ r^2) (ht : sqDist w t ≤ r^2) :
    orient p q t ≤ 2*(triangleCap:ℝ)*r^2 := by
  let a : ℝ := 173205080756/10^11
  let u := vsub p q
  let v : Point := (p.1+q.1-2*t.1,p.2+q.2-2*t.2)
  have hd : cross u v = 2*orient p q t := by dsimp [u,v,cross,orient,vsub]; ring
  have hh : 3*sqNorm u+sqNorm v ≤ 6*(sqDist w p+sqDist w q+sqDist w t) := by
    dsimp [u,v,sqNorm,sqDist,vsub]
    nlinarith only [sq_nonneg (p.1+q.1+t.1-3*w.1),sq_nonneg (p.2+q.2+t.2-3*w.2)]
  have hk : 0≤3-a^2 := by norm_num [a]
  have hx := mul_nonneg hk (sqNorm_nonneg u)
  have hc : 2*a*cross u v ≤ 3*sqNorm u+sqNorm v := by
    dsimp [cross,sqNorm] at hx ⊢
    nlinarith only [hx,sq_nonneg (a*u.1-v.2),sq_nonneg (a*u.2+v.1)]
  rw [hd] at hc
  have h : 4*a*orient p q t ≤ 18*r^2 := by linarith only [hh,hc,hp,hq,ht]
  dsimp [a] at h
  unfold triangleCap
  push_cast
  linarith only [h,sq_nonneg r]

def edgeFlux {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) (e : Fin D.m × Fin D.m) : ℝ :=
  cross (D.center e.1) (D.center e.2)

theorem face_flux {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : D.Face) :
    (∑ e ∈ directedEdges (positiveTriangle f), edgeFlux D e) ≤ 2*(triangleCap:ℝ)*D.rho^2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hverts : t.vertices = f.val := positiveTriangle_vertices f
  have leg (i : Fin D.m) (hi : i∈t.vertices) := D.witness_rods f (hverts ▸ hi)
  have ha := leg t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have hb := leg t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have hc := leg t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have he : (∑ e ∈ directedEdges t, edgeFlux D e) = orient (D.center t.a) (D.center t.b) (D.center t.c) := by
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton,edgeFlux]
    dsimp [orient,cross,vsub]
    ring
  exact he.le.trans (triangle_cap _ _ _ _ ha hb hc)

/-- The original positive face orientations cancel along every interior edge of
the complete clipped complex. The boundary is the whole owner polygon. -/
theorem outer_area {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ i : Fin D.B, cross (D.center (D.boundary.owner i))
      (D.center (D.boundary.owner (D.boundary.next i)))) ≤
        (D.faces.card : ℝ)*(2*(triangleCap:ℝ)*D.rho^2) := by
  classical
  let wt := fun e : Fin D.m × Fin D.m => cross (D.center e.1) (D.center e.2)
  have each (f : D.Face) : (∑ e ∈ directedEdges (positiveTriangle f), wt e) ≤
      2*(triangleCap:ℝ)*D.rho^2 := by
    exact face_flux D f
  have hsum := Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary (Finset.univ : Finset D.Face)
    (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt,cross]; ring)
  rw [(diagram_faces D).1] at hsum
  have hcyc : ∑ e ∈ outerEdges D.boundary, wt e =
      ∑ i : Fin D.B, wt (D.boundary.owner i,D.boundary.owner (D.boundary.next i)) := by
    rw [outerEdges,Finset.sum_image]
    intro i _ j _ he
    exact D.boundary.owner_injective (congrArg Prod.fst he)
  have hcard : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
  rw [hcyc] at hsum
  calc
    _ = ∑ f : D.Face, ∑ e ∈ directedEdges (positiveTriangle f), wt e := hsum.symm
    _ ≤ ∑ _f : D.Face, 2*(triangleCap:ℝ)*D.rho^2 := Finset.sum_le_sum fun f _ => each f
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end

end PhysicalFloor
end DiskCovering.N30.Lower.B16.Individual
