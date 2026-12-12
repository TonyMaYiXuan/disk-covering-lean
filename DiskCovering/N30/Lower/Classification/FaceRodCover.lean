module

public import DiskCovering.N30.Lower.Classification.FaceArea
public import DiskCovering.Geometry.Circle.CircularCap
public import DiskCovering.Geometry.Basic.SignedAngle

import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.FaceRodCover
open DiskCovering.Geometry.Circle (CircularCap unit_pair_chord_level unit_pair_disk_normal_sq_pos)
open DiskCovering.Geometry.Basic (cross dot dot_self sqDist_pos sqNorm vadd vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

/-- The antisymmetric part agrees with the principal angle on every pair that
can be viewed in a common open half-plane. It is alternating even at antipodes. -/
def edge (x a b : Point) : ℝ :=
  (value (vsub a x) (vsub b x) - value (vsub b x) (vsub a x))/2

theorem reverse (x a b : Point) : edge x a b + edge x b a = 0 := by
  unfold edge
  ring

theorem in_half_plane {x a b w : Point} (ha : 0 < dot w (vsub a x))
    (hb : 0 < dot w (vsub b x)) : edge x a b = value (vsub a x) (vsub b x) := by
  unfold edge
  linarith only [value_antisymm_of_halfPlane ha hb]

theorem add_edge {x a b c w : Point} (ha : 0 < dot w (vsub a x))
    (hb : 0 < dot w (vsub b x)) (hc : 0 < dot w (vsub c x)) :
    edge x a b + edge x b c = edge x a c := by
  rw [in_half_plane ha hb, in_half_plane hb hc, in_half_plane ha hc]
  exact value_add_of_halfPlane ha hb hc

private theorem dist_nonneg (p q : Point) : 0 ≤ sqDist p q := by
  unfold sqDist
  positivity

private theorem disk_dot {a w x : Point} (h : sqDist w a < sqDist x a ∨ sqDist w a < sqDist x w) :
    0 < dot (vsub w x) (vsub a x) := by
  have he : 2*dot (vsub w x) (vsub a x) = sqDist x w + sqDist x a - sqDist w a := by
    dsimp [dot,vsub,sqDist]; ring
  rcases h with ha | hw
  · linarith only [he,ha,dist_nonneg x w]
  · linarith only [he,hw,dist_nonneg x a]

/-- A test point outside its common owner disk lies strictly to the left of
the ordered unit chord. The circular cap includes all points on the chord. -/
theorem positive_chord {x a b c : Point} {r : ℝ} (hx : inUnitDisk x)
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hr : r^2 < 1)
    (hab : 0 < cross a b) (hca : sqDist a c ≤ r^2) (hcb : sqDist b c ≤ r^2)
    (hmiss : r^2 < sqDist x c) : 0 < edge x a b := by
  have hlevel : dot (vadd a b) x < dot (vadd a b) a := by
    by_contra! h
    exact hmiss.not_ge (DiskCovering.Geometry.Circle.CircularCap.distance_le ha hb hr hca hcb ⟨hx,h⟩)
  have hnorm := unit_pair_disk_normal_sq_pos ha hb hr hca hcb
  have hhalf := unit_pair_chord_level ha hb
  have hd : dot (vadd a b) a = 1 + dot a b := by
    dsimp [vadd,dot,sqNorm] at ha ⊢
    nlinarith only [ha]
  have hp : 0 < 1+dot a b := by linarith only [hnorm,hhalf,hd]
  have he : (1+dot a b)*cross (vsub a x) (vsub b x) =
      cross a b * (1+dot a b-dot (vadd a b) x) := by
    dsimp [dot,cross,vadd,vsub,sqNorm] at ha hb ⊢
    linear_combination (b.2*x.1-b.1*x.2)*ha + (a.1*x.2-a.2*x.1)*hb
  have hcross : 0 < cross (vsub a x) (vsub b x) := by
    apply (mul_pos_iff_of_pos_left hp).mp
    rw [he]
    exact mul_pos hab (by linarith only [hlevel,hd])
  have hleft := disk_dot (w:=c) (a:=a) (x:=x) (Or.inr (by
    calc
      sqDist c a = sqDist a c := by dsimp [sqDist]; ring
      _ < sqDist x c := hca.trans_lt hmiss))
  have hright := disk_dot (w:=c) (a:=b) (x:=x) (Or.inr (by
    calc
      sqDist c b = sqDist b c := by dsimp [sqDist]; ring
      _ < sqDist x c := hcb.trans_lt hmiss))
  rw [in_half_plane hleft hright,value,ite_eq_left hcross.le]
  exact (DiskCovering.Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_pos hcross).1

/-- Collinear equal unit endpoints in one radius-small disk actually coincide:
their common normal is nonzero, while antipodal unit endpoints have zero sum. -/
theorem coincident {a b c : Point} {r : ℝ} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hr : r^2 < 1) (hca : sqDist a c ≤ r^2) (hcb : sqDist b c ≤ r^2)
    (hz : cross a b = 0) : a = b := by
  have hn := unit_pair_disk_normal_sq_pos ha hb hr hca hcb
  have id : sqNorm (vadd a b)*sqDist a b = (sqNorm a-sqNorm b)^2 + 4*(cross a b)^2 := by
    dsimp [vadd,cross,sqDist,sqNorm]; ring
  rw [ha,hb,hz] at id
  by_contra ne
  exact (mul_pos hn (sqDist_pos ne)).ne' (by nlinarith only [id])

/-- The oriented faces retain all crossings in a single combinatorial identity.
This statement depends only on labels. It continues to hold after moving the
physical centers and splitting coincident auxiliary face witnesses. -/
theorem boundary_identity {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (v : Fin D.m → Fin D.m → ℝ) (hv : ∀ i j, v i j + v j i = 0) :
    (∑ f : D.Face, let t := positiveTriangle f; v t.a t.b + v t.b t.c + v t.c t.a) =
    ∑ i : Fin D.B, v (D.boundary.owner i) (D.boundary.owner (D.boundary.next i)) := by
  classical
  let wt := fun e : Fin D.m × Fin D.m => v e.1 e.2
  have h := sum_faces_eq_boundary (Finset.univ : Finset D.Face)
    (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => hv e.1 e.2)
  rw [(diagram_faces D).1,outerEdges,Finset.sum_image] at h
  · rw [← h]
    apply Finset.sum_congr rfl
    intro f _
    let t := positiveTriangle f
    have hh := positiveTriangle_valid D.normalizedCover f
    have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => hh.1.1 (congrArg Prod.fst h)
    have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => hh.2.2.1 (congrArg Prod.fst h).symm
    have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => hh.2.1.1 (congrArg Prod.fst h)
    change _ = ∑ e ∈ directedEdges t, wt e
    simp [directedEdges, wt, hab, hac, hbc, t, add_assoc]
  · intro i _ j _ h
    exact D.boundary.owner_injective (congrArg Prod.fst h)

/-- Sufficient cover for every realization of the oriented diagram with its
own centers, independent face points and ordered switches. No empty-circle
equality or nondegeneracy is needed of the moved auxiliary faces. -/
theorem covers_of_weak_rods {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (c : Fin D.m → Point) (q : Fin D.B → Point) (w : D.Face → Point) {r : ℝ}
    (hr : 0 ≤ r) (hsmall : r^2 < 1) (hu : ∀ i, sqNorm (q i) = 1)
    (horder : ∀ i, 0 ≤ cross (q i) (q (D.boundary.next i)))
    (hopen : ∃ i, 0 < cross (q i) (q (D.boundary.next i)))
    (ha : ∀ i, sqDist (q i) (c (D.boundary.owner i)) ≤ r^2)
    (hb : ∀ i, sqDist (q i) (c (D.boundary.owner (D.boundary.next i))) ≤ r^2)
    (hw : ∀ (f : D.Face) j, j ∈ f.val → sqDist (w f) (c j) ≤ r^2) :
    covers D.m c r := by
  classical
  refine ⟨hr, ?_⟩
  intro x hx
  by_contra! miss
  let o := fun i => c (D.boundary.owner i)
  let next := finRotate D.B
  have hnext (i) : D.boundary.next i = next i := DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary i
  have hleg (i) : sqDist (q i) (o (next i)) ≤ r^2 := by
    simpa only [o, hnext] using hb i
  have hzero := boundary_identity D (fun i j => edge x (c i) (c j)) (fun i j => reverse x _ _)
  have hfaces (f : D.Face) :
      let t := positiveTriangle f
      edge x (c t.a) (c t.b) + edge x (c t.b) (c t.c) + edge x (c t.c) (c t.a) = 0 := by
    let t := positiveTriangle f
    have hv : t.vertices = f.val := positiveTriangle_vertices f
    have hdot (j : Fin D.m) (hj : j ∈ t.vertices) :=
      disk_dot (w:=w f) (x:=x) (Or.inl ((hw f j (hv ▸ hj)).trans_lt (miss j)))
    have h1 := hdot t.a (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have h2 := hdot t.b (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have h3 := hdot t.c (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    change edge x (c t.a) (c t.b) + edge x (c t.b) (c t.c) + edge x (c t.c) (c t.a) = 0
    rw [add_edge h1 h2 h3,reverse]
  simp_rw [hfaces,hnext] at hzero
  have ho : (∑ i, edge x (o i) (o (next i))) = 0 := by simpa [o] using hzero.symm
  have self_dot (p z : Point) (h : 0 < dot (vsub p x) (vsub z x)) :
      0 < dot (vsub p x) (vsub p x) := by
    rw [dot_self]
    exact norm_pos_of_dot_pos h
  have insertQ (i) : edge x (o i) (q i) + edge x (q i) (o (next i)) =
      edge x (o i) (o (next i)) := by
    have h1 := disk_dot (Or.inl ((ha i).trans_lt (miss _)))
    have h2 := disk_dot (Or.inl ((hleg i).trans_lt (miss _)))
    exact add_edge h1 (self_dot _ _ h1) h2
  have removeO (i) : edge x (q i) (o (next i)) + edge x (o (next i)) (q (next i)) =
      edge x (q i) (q (next i)) := by
    have h1 := disk_dot (w:=o (next i)) (a:=q i) (x:=x) (Or.inr (by
      rw [show sqDist (o (next i)) (q i) = sqDist (q i) (o (next i)) by dsimp [sqDist]; ring]
      exact (hleg i).trans_lt (miss _)))
    have h2 := disk_dot (w:=o (next i)) (a:=q (next i)) (x:=x) (Or.inr (by
      rw [show sqDist (o (next i)) (q (next i)) = sqDist (q (next i)) (o (next i)) by dsimp [sqDist]; ring]
      exact (ha (next i)).trans_lt (miss _)))
    exact add_edge h1 (self_dot _ _ h1) h2
  have hc : (∑ i, edge x (q i) (q (next i))) = 0 := calc
    _ = ∑ i, (edge x (q i) (o (next i)) + edge x (o (next i)) (q (next i))) := by simp_rw [removeO]
    _ = ∑ i, (edge x (o i) (q i) + edge x (q i) (o (next i))) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp next (fun i => edge x (o i) (q i)),add_comm]
    _ = 0 := by simp_rw [insertQ]; exact ho
  have positive (i) (hi : 0 < cross (q i) (q (next i))) : 0 < edge x (q i) (q (next i)) :=
    positive_chord hx (hu i) (hu _) hsmall hi (hleg i) (ha _) (miss _)
  have nonneg (i) : 0 ≤ edge x (q i) (q (next i)) := by
    have hq : 0 ≤ cross (q i) (q (next i)) := hnext i ▸ horder i
    rcases lt_or_eq_of_le hq with hlt | he
    · exact (positive i hlt).le
    · have hh := coincident (hu i) (hu (next i)) hsmall (hleg i) (ha _) he.symm
      rw [hh]; simp [edge]
  obtain ⟨j,hj⟩ := hopen
  have hp := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) => nonneg i)
    ⟨j,Finset.mem_univ _,positive j (hnext j ▸ hj)⟩
  exact hp.ne' hc

theorem covers_of_rods {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (c : Fin D.m → Point) (q : Fin D.B → Point) (w : D.Face → Point) {r : ℝ}
    (hr : 0 ≤ r) (hsmall : r^2 < 1) (hu : ∀ i, sqNorm (q i) = 1)
    (horder : ∀ i, 0 < cross (q i) (q (D.boundary.next i)))
    (ha : ∀ i, sqDist (q i) (c (D.boundary.owner i)) ≤ r^2)
    (hb : ∀ i, sqDist (q i) (c (D.boundary.owner (D.boundary.next i))) ≤ r^2)
    (hw : ∀ (f : D.Face) j, j ∈ f.val → sqDist (w f) (c j) ≤ r^2) : covers D.m c r :=
  covers_of_weak_rods D c q w hr hsmall hu (fun i => (horder i).le)
    ⟨⟨0,D.boundary.count_pos⟩,horder _⟩ ha hb hw

end
end DiskCovering.N30.Lower.Classification.FaceRodCover
