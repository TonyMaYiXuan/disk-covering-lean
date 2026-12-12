module

public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.FaceBudget
open Geometry.Basic (cross sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation

noncomputable section

/-- Sharp bound for twice the area of any triangle with a common radius-r
witness. The two squares are the nonpositive-orientation Fourier component
of the three radius vectors, together with their centroid component. -/
theorem triangle_bound {a b c w : Point} {r : ℝ}
    (ha : sqDist w a ≤ r^2) (hb : sqDist w b ≤ r^2) (hc : sqDist w c ≤ r^2) :
    cross a b + cross b c + cross c a ≤ 3 * Real.sqrt 3 / 2 * r^2 := by
  let x := vsub a w
  let y := vsub b w
  let z := vsub c w
  let t := Real.sqrt 3
  have ht : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have norm_sub (p : Point) : sqNorm (vsub p w) = sqDist w p := by dsimp [sqNorm,vsub,sqDist]; ring
  have transArea : cross a b + cross b c + cross c a =
      cross x y + cross y z + cross z x := by dsimp [x,y,z,cross,vsub]; ring
  have hid :
      (2*x.1-y.1-z.1-t*(y.2-z.2))^2 + (2*x.2-y.2-z.2+t*(y.1-z.1))^2
        + 2*((x.1+y.1+z.1)^2 + (x.2+y.2+z.2)^2) =
      6*(sqNorm x+sqNorm y+sqNorm z) - 4*t*(cross x y+cross y z+cross z x)
        + (t^2-3)*((y.1-z.1)^2+(y.2-z.2)^2) := by dsimp [cross,sqNorm]; ring
  rw [ht,sub_self,zero_mul,add_zero] at hid
  have hsum : sqNorm x+sqNorm y+sqNorm z ≤ 3*r^2 := by
    dsimp only [x,y,z]
    rw [norm_sub, norm_sub, norm_sub]
    linarith
  rw [transArea]
  apply le_of_mul_le_mul_left (a := 4*t) _ (by positivity)
  change _ ≤ 4*t*(3*t/2*r^2)
  calc
    _ ≤ 6*(sqNorm x+sqNorm y+sqNorm z) := by
      nlinarith only [hid, sq_nonneg (2*x.1-y.1-z.1-t*(y.2-z.2)),
        sq_nonneg (2*x.2-y.2-z.2+t*(y.1-z.1)), sq_nonneg (x.1+y.1+z.1),
        sq_nonneg (x.2+y.2+z.2)]
    _ ≤ 18*r^2 := by linarith
    _ = _ := by linear_combination -6*r^2*ht

theorem face_bound {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    (∑ e ∈ directedEdges (positiveTriangle f), cross (c e.1) (c e.2)) ≤
      3 * Real.sqrt 3 / 2 * r^2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  have rod (i) (hi : i ∈ t.vertices) : sqDist f.witness (c i) ≤ r^2 :=
    cell_distance_le h.covering (f.witness_mem h.no_three_collinear i
      (by rw [← positiveTriangle_vertices f]; exact hi))
  change (∑ e ∈ directedEdges t, cross (c e.1) (c e.2)) ≤ _
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  simpa only [add_assoc] using triangle_bound (rod t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (rod t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (rod t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))

/-- Sum over the edges of the actual center polygon, with the same orientation
as the responsibility arcs. Interior edges cancel in the actual Voronoi faces. -/
theorem owner_eq_faces {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c r) (hr : r < 1/2) :
    (∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))) =
      ∑ f : VoronoiFace c, ∑ e ∈ directedEdges (positiveTriangle f), cross (c e.1) (c e.2) := by
  classical
  let v : Fin n × Fin n → ℝ := fun e => cross (c e.1) (c e.2)
  have cancel := sum_faces_eq_boundary (Finset.univ : Finset (VoronoiFace c))
    (fun f => directedEdges (positiveTriangle f)) v
    (fun f _ g _ e hf hg => directed_edge_unique h f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  rw [full_boundary_eq_outer C h hr, outerEdges, Finset.sum_image] at cancel
  · exact cancel.symm
  · intro i _ j _ hij
    exact C.owner_injective (congrArg Prod.fst hij)

theorem budget {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c r) (hr : r < 1/2) :
    (∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))) ≤
      ((voronoiFaces c).card : ℝ) * (3 * Real.sqrt 3 / 2 * r^2) := by
  classical
  rw [owner_eq_faces C h hr]
  calc
    _ ≤ ∑ _f : VoronoiFace c, 3 * Real.sqrt 3 / 2 * r^2 :=
      Finset.sum_le_sum (fun f _ => face_bound h f)
    _ = _ := by simp

end
end DiskCovering.N28.Lower.Classification.FaceBudget
