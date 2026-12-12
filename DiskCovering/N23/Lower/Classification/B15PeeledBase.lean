module

public import DiskCovering.N23.Lower.Classification.B15PeeledFans
public import DiskCovering.N23.Lower.Geometry.CapDualOrder

@[expose] public section

/-! The two original faces at the unique B15 ear base, with their real
four centers, satisfy both good-face polynomials, signed empty-circle
order, and the common-edge bridge energy. The tip is still one of the
fifteen original responsibility owners throughout. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B15Ear
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (face_dual_balance_pos face_radius_polynomial face_third_orientation shared_edge_energy)
open DiskCovering.Geometry.Basic (cross dot length sqDist_pos sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : D.B15Ear)

theorem base_tip_not_mem : P.original 1∉(P.face 0).val := by
  intro h
  rw [P.face_vertices] at h
  have hg₀ : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (0 : Fin 14) = 0 := by decide
  have hg₁ : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 0) = 2 := by decide
  rw [owner, owner, hg₀, hg₁] at h
  rcases (show P.original 1=P.original 0 ∨ P.original 1=P.original 2 ∨
      P.original 1=P.third 0 by simpa only [Finset.mem_insert,Finset.mem_singleton] using h) with h | h | h
  · exact P.original_injective.ne (by decide) h
  · exact P.original_injective.ne (by decide) h
  · have hi:=P.third_inner 0
    rw [←h] at hi
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi) (D.boundary.owner_boundary _)

theorem base_inner_orientation :
    0<orient (D.center (P.original 0)) (D.center (P.original 2))
      (D.center (P.third 0)) :=
  (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.face_third_orientation D) (P.face 0) (P.face_direction 0)
    (P.third_spec 0).1 (P.third_spec 0).2.1 (P.third_spec 0).2.2

theorem base_outer_orientation :
    orient (D.center (P.original 0)) (D.center (P.original 2))
      (D.center (P.original 1))<0 := by
  have ht : P.original 1∈P.cap.val := by rw [P.cap_vertices];simp
  have h:=(DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.face_third_orientation D) P.cap P.cap_base_direction ht
    (P.original_injective.ne (by decide)) (P.original_injective.ne (by decide))
  have he : orient (D.center (P.original 2)) (D.center (P.original 0))
      (D.center (P.original 1)) =
      -orient (D.center (P.original 0)) (D.center (P.original 2))
        (D.center (P.original 1)) := by
    dsimp [orient,vsub,cross]
    ring
  rw [he] at h
  linarith

theorem base_dual_balance_pos :
    0<DiskCovering.N23.Lower.Geometry.CapDualOrder.balance (D.center (P.original 0)) (D.center (P.original 2))
      (D.center (P.third 0)) (D.center (P.original 1)) :=
  (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.face_dual_balance_pos D) (P.face 0) (P.face_direction 0)
    (P.third_spec 0).1 (P.third_spec 0).2.1 (P.third_spec 0).2.2 P.base_tip_not_mem

theorem base_inner_radius_polynomial :
    sqDist (D.center (P.original 0)) (D.center (P.original 2))*
      sqDist (D.center (P.original 0)) (D.center (P.third 0))*
      sqDist (D.center (P.original 2)) (D.center (P.third 0))≤
    4*D.rho^2*(orient (D.center (P.original 0)) (D.center (P.original 2))
      (D.center (P.third 0)))^2 :=
  (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.face_radius_polynomial D) (P.face 0)
    (P.face_contains 0).1 (P.face_contains 0).2 (P.third_spec 0).1

theorem base_outer_radius_polynomial :
    sqDist (D.center (P.original 0)) (D.center (P.original 2))*
      sqDist (D.center (P.original 0)) (D.center (P.original 1))*
      sqDist (D.center (P.original 2)) (D.center (P.original 1))≤
    4*D.rho^2*(orient (D.center (P.original 0)) (D.center (P.original 2))
      (D.center (P.original 1)))^2 := by
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.face_radius_polynomial D) P.cap
  all_goals rw [P.cap_vertices];simp

/-- The determinant identity is applied to the literal original centers.
It is a necessary rank-two condition on every actual one-cap cover. -/
theorem base_projection_balance_pos :
    let a := D.center (P.original 0)
    let b := D.center (P.original 2)
    let s := D.center (P.third 0)
    let t := D.center (P.original 1)
    let d := vsub b a
    let m := edgeMidpoint a b
    let y := orient a b s
    let w := -orient a b t
    let p := dot d (vsub s m)
    let q := dot d (vsub t m)
    0<(y+w)*y*w+w*p^2+y*q^2-(y+w)*(sqDist a b)^2/4 := by
  dsimp only
  rw [←DiskCovering.N23.Lower.Geometry.CapDualOrder.balance_projection]
  exact mul_pos (sqDist_pos (D.distinct.ne (P.original_injective.ne (by decide))))
    P.base_dual_balance_pos

theorem base_shared_edge_energy :
    sqDist (D.center (P.original 0)) (D.center (P.original 2))+
      (max (length (vsub (D.center (P.original 1)) (D.center (P.third 0)))-
        2*D.rho) 0)^2≤4*D.rho^2 := by
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.shared_edge_energy D) P.cap (P.face 0)
  · rw [P.cap_vertices];simp
  · rw [P.cap_vertices];simp
  · rw [P.cap_vertices];simp
  · exact (P.face_contains 0).1
  · exact (P.face_contains 0).2
  · exact (P.third_spec 0).1

/-- An arbitrary nonnegative price and unit direction give a globally
valid support plane of the same-edge energy. No local angular box is used. -/
theorem base_direction_price (e : Point) (he : sqNorm e≤1)
    (price : ℝ) (hp : 0≤price) :
    sqDist (D.center (P.original 0)) (D.center (P.original 2))+
      2*price*dot e (vsub (D.center (P.original 1)) (D.center (P.third 0)))≤
      4*D.rho^2+4*price*D.rho+price^2 := by
  have h:=DiskCovering.N23.Lower.Geometry.SharedEdgeBridge.bridge_direction_price
    (s:=D.center (P.original 1)) (t:=D.center (P.third 0)) (r:=D.rho) he hp
  linarith [P.base_shared_edge_energy]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B15Ear
