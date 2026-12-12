module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Separation
public import DiskCovering.Geometry.Rod.ActualVoronoiRods

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior
open Root (radius_lt_quarter)
open DiskCovering.Geometry.Basic (dot dot_comm dot_le_length_mul dot_scale_right length length_nonneg length_sq length_vsub_swap length_vsub_triangle radialProjection sqDist_eq sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ)

private theorem switch_step (i : Fin C.boundary.count) :
    length (vsub (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))) ≤ 2*ρ := by
  let j := C.boundary.next i
  have h₁ := length_le_radius_of_sqDist_le C.cover.1 ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover i).2
  have h₂ := length_le_radius_of_sqDist_le C.cover.1 ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover j).1
  have ht := length_vsub_triangle (C.boundary.switch i) (C.center (C.boundary.owner j)) (C.boundary.switch j)
  rw [length_vsub_swap (C.center (C.boundary.owner j))] at ht
  change length (vsub (C.boundary.switch i) (C.boundary.switch j)) ≤ 2*ρ
  linarith

private theorem switch_shell (D : Data C.center C.centralBlock) (i : Fin D.size) :
    length (vsub (C.boundary.switch (C.centralSupporter D i)) (C.center (D.vertex i))) ≤ 3*ρ := by
  let a := C.boundary.switch (C.centralSupporter D i)
  let o := C.center (D.support i)
  obtain ⟨_,w,ho,hv⟩ := C.central_support_left_adj D i
  have h₁ : length (vsub a o) ≤ ρ := by
    apply length_le_radius_of_sqDist_le C.cover.1
    simpa only [a,o,C.centralSupporter_owner] using ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (C.centralSupporter D i)).1
  have h₂ := length_le_radius_of_sqDist_le C.cover.1 (cell_distance_le C.cover ho)
  have h₃ := length_le_radius_of_sqDist_le C.cover.1 (cell_distance_le C.cover hv)
  have ht := length_vsub_triangle a o (C.center (D.vertex i))
  have hw := length_vsub_triangle o w (C.center (D.vertex i))
  rw [length_vsub_swap o w] at hw
  change length (vsub a (C.center (D.vertex i))) ≤ 3*ρ
  linarith

/-- Five consecutive switches lie less than unit distance from the middle
switch. This bound pays for at most four genuine owner-to-switch rods. -/
private theorem switch_cluster (base k : Fin C.boundary.count) (hk : Arc.position base k ≤ 4) :
    length (vsub (C.boundary.switch (Arc.point base 2)) (C.boundary.switch k)) ≤ 4*ρ := by
  let a := fun t => C.boundary.switch (Arc.point base t)
  have step (t : Nat) : length (vsub (a t) (a (t+1))) ≤ 2*ρ := by
    have h := switch_step C (Arc.point base t)
    simpa only [a,owner_next_point C base t] using h
  have backwards (t : Nat) : length (vsub (a (t+1)) (a t)) ≤ 2*ρ := by
    rw [length_vsub_swap]
    exact step t
  let j := Arc.position base k
  have hj : j ≤ 4 := hk
  have he : k = Arc.point base j := (Arc.point_position base k).symm
  rw [he]
  change length (vsub (a 2) (a j)) ≤ 4*ρ
  have hρ := C.cover.1
  interval_cases j
  · linarith only [length_vsub_triangle (a 2) (a 1) (a 0),backwards 1,backwards 0]
  · linarith only [backwards 1,hρ]
  · simp [vsub,length,sqNorm,hρ]
  · linarith only [step 2,hρ]
  · linarith only [length_vsub_triangle (a 2) (a 3) (a 4),step 2,step 3]

private theorem projected_nonnegative (q : Point) (i : Fin C.m) (h : 0≤dot q (C.center i)) :
    0≤dot q (projectedSite C i) := by
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hs : 0≤ dot q (vsmul (1/(centralRadius : ℝ)) (C.center i)) := by
    rw [dot_scale_right]
    exact mul_nonneg (by positivity) h
  dsimp only [projectedSite,radialProjection]
  split_ifs with ht
  · rw [dot_scale_right]
    exact mul_nonneg (by positivity) hs
  · exact hs

/-- The shell projections cover the whole auxiliary circle. A four-gap arc
of genuine switch labels cannot contain all nine supports, even with equal
or nonconsecutive support labels. -/
theorem outside_four_steps (D : Data C.center C.centralBlock) (base : Fin C.boundary.count)
    (hall : ∀i, Arc.position base (C.centralSupporter D i)≤4) : False := by
  let b := C.boundary.switch (Arc.point base 2)
  let x := vsmul (-1) b
  have hb : sqNorm b=1 := C.boundary.switch_unit _
  have hx : sqNorm x=1 := by simp [x,sqNorm_scale,hb]
  obtain ⟨v,hv,hvx⟩ := C.block_projected_cover C.centralCutData x hx
  have hv' : v∈Finset.univ.image D.vertex := by rwa [D.vertex_image]
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
  let a := C.boundary.switch (C.centralSupporter D i)
  let y := C.center (D.vertex i)
  let z := projectedSite C (D.vertex i)
  have ha : sqNorm a=1 := C.boundary.switch_unit _
  have hala : length a=1 := by nlinarith only [length_sq a,length_nonneg a,ha]
  have hρ : 0 ≤ ρ := C.cover.1
  have hsmall : ρ < 1/4 := C.radius_lt.trans radius_lt_quarter
  have cmp {p q : Point} (h : length (vsub p q) ≤ 4*ρ) : sqDist p q < 1 := by
    have hs : length (vsub p q)<1 := by linarith
    have hpos := mul_pos (sub_pos.mpr hs) (show 0<1+length (vsub p q) by linarith [length_nonneg (vsub p q)])
    change sqNorm (vsub p q)<1
    nlinarith only [hpos,length_sq (vsub p q)]
  have near : sqDist b a<1 := cmp (switch_cluster C base _ (hall i))
  have ab : 1/2<dot a b := by
    rw [sqDist_eq,hb,ha,dot_comm b a] at near
    linarith
  have ya : 0≤dot a y := by
    have h := switch_shell C D i
    have hc : sqDist a y<1 := cmp (by linarith)
    rw [sqDist_eq,ha] at hc
    have hh : 0 ≤ sqNorm y := by dsimp [sqNorm]; positivity
    linarith
  have az : 0≤dot a z := projected_nonnegative C a _ ya
  have hz : length (vsub z x) ≤ (centralRatio : ℝ) := by
    apply length_le_radius_of_sqDist_le (by norm_num [centralRatio,centralRadius,Classification.AngularCaps.upper])
    rwa [sqDist_swap]
  have hratio : (centralRatio : ℝ)<1/2 := by norm_num [centralRatio,centralRadius,Classification.AngularCaps.upper]
  have dotBound := dot_le_length_mul a (vsub z x)
  rw [hala,one_mul] at dotBound
  have decomp : dot a (vsub z x)=dot a z+dot a b := by
    dsimp [x,dot,vsub,vsmul]
    ring
  rw [decomp] at dotBound
  linarith

end
end DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior
