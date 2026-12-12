module

public import DiskCovering.N17.Lower.Classification.B13EarCapacity

@[expose] public section

/-! The two-guard ear estimate bounds the net increment of both core
edges together.  The middle BBI face provides the exact rerouting
identity, and its own original witness gives the two one-rod angles.
No separate absolute core-edge estimate is substituted for this block.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.N17.Lower.Classification.ActualPrice ActualPriceInput.ActualPrice
open scoped BigOperators RealInnerProductSpace
open InnerProductGeometry

noncomputable section

theorem one_rod_owner_angle {x b : ℂ} {ρ : ℝ}
    (hρ0 : 0≤ρ) (hρ : ρ<(U:ℝ)) (hb : 2*(U:ℝ)<‖b‖)
    (hx : ‖x-b‖≤ρ) : angle x b<Real.arcsin ((U:ℝ)/‖b‖) := by
  let s : ℝ := (U:ℝ)/‖b‖
  have hU : (0:ℝ)<U := by norm_num [U]
  have hbn : 0<‖b‖ := by linarith
  have hs0 : 0<s := div_pos hU hbn
  have hs1 : s<1 := (div_lt_one hbn).mpr (by linarith)
  have hβ0 : 0≤Real.arcsin s := by
    have h := Real.arcsin_le_arcsin hs0.le
    simpa only [Real.arcsin_zero] using h
  have hβhalf := Real.arcsin_le_pi_div_two s
  have hsin : Real.sin (Real.arcsin s)=s := Real.sin_arcsin (by linarith) hs1.le
  have he : ‖b‖*Real.sin (Real.arcsin s)=(U:ℝ) := by
    rw [hsin]
    dsimp [s]
    field_simp [ne_of_gt hbn]
  have hmargin : ρ^2<‖b‖^2*(Real.sin (Real.arcsin s))^2 := by
    have he' := congrArg (fun r : ℝ => r^2) he
    nlinarith
  exact angle_lt_of_close_sine x b ρ (Real.arcsin s) hρ0 (by linarith)
    hx hβ0 hβhalf hmargin

namespace PreparedCover
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

variable {ρ : ℝ} (G : PreparedCover ρ)

def ownerRadius (j : Fin G.boundary.count) : ℝ :=
  ‖pointComplex (G.centers (G.boundary.owner j))‖

def twoGuardCapacity (j : Fin G.boundary.count) : ℝ :=
  (Real.arcsin (2*(U:ℝ)/G.ownerRadius j)+Real.arcsin ((U:ℝ)/G.ownerRadius j))/Real.pi

theorem ownerRadius_lower_U (j : Fin G.boundary.count) : 1-(U:ℝ)≤G.ownerRadius j := by
  have h := G.owner_norm_lower j
  have hρ : ρ<(U:ℝ) := by simpa only [cast_U] using G.radius_upper
  rw [←pointComplex_norm] at h
  change 1-ρ≤G.ownerRadius j at h
  linarith

theorem owner_complex_nonzero (j : Fin G.boundary.count) :
    pointComplex (G.centers (G.boundary.owner j))≠0 := by
  have h := G.owner_gt_two_U j
  intro he
  rw [he,norm_zero] at h
  norm_num [U] at h

theorem face_witness_sqRod (f : G.Face) (v : Fin 17) (hv : v∈f.val) :
    sqDist (G.centers v) f.witness≤ρ^2 := by
  have h := cell_distance_le G.covering (G.face_witness_cell f v hv)
  have he : sqDist (G.centers v) f.witness=sqDist f.witness (G.centers v) := by
    dsimp [sqDist]
    ring
  rwa [he]

theorem supported_face_witness_far (f : G.Face) (j : Fin G.boundary.count)
    (hj : G.boundary.owner j∈f.val) : ρ^2<sqNorm f.witness := by
  exact boundary_supported_witness_far (boundaryPoint_sqNorm _) G.radius_nonneg
    (by have := G.radius_upper.trans structuralUpper_lt_third; linarith)
    (G.cell_rod (G.boundary.arc_endpoints j).1) (G.face_witness_rods f _ hj)

theorem supported_face_route (f : G.Face) (j : Fin G.boundary.count)
    (hj : G.boundary.owner j∈f.val) (x y z : Fin 17)
    (hx : x∈f.val) (hy : y∈f.val) (hz : z∈f.val) :
    signedIncrement (G.centers x) (G.centers y)=
      signedIncrement (G.centers x) (G.centers z)+
      signedIncrement (G.centers z) (G.centers y) := by
  have hfar := G.supported_face_witness_far f j hj
  rw [signedIncrement_common_disk hfar (G.face_witness_sqRod f x hx) (G.face_witness_sqRod f y hy),
    signedIncrement_common_disk hfar (G.face_witness_sqRod f x hx) (G.face_witness_sqRod f z hz),
    signedIncrement_common_disk hfar (G.face_witness_sqRod f z hz) (G.face_witness_sqRod f y hy)]
  ring

theorem owner_core_increment_bounds {j : Fin G.boundary.count} {x : Point}
    (hx : G.OwnerClose j x) :
    |signedIncrement (G.centers (G.boundary.owner j)) x|<
      Real.arcsin (2*(U:ℝ)/G.ownerRadius j) ∧
    |signedIncrement x (G.centers (G.boundary.owner j))|<
      Real.arcsin (2*(U:ℝ)/G.ownerRadius j) := by
  have h := G.actual_owner_arg_bound hx
  have hdist : ‖pointComplex x-pointComplex (G.centers (G.boundary.owner j))‖≤2*ρ := by
    rw [pointComplex_sub,pointComplex_norm]
    exact hx
  have hρ : ρ<(U:ℝ) := by simpa only [cast_U] using G.radius_upper
  have hb := G.owner_gt_two_U j
  have hxne : pointComplex x≠0 := by
    intro he
    rw [he,zero_sub,norm_neg] at hdist
    linarith
  constructor
  · exact h
  · change |Complex.arg (pointComplex (G.centers (G.boundary.owner j))/pointComplex x)|<_
    rw [←Complex.angle_eq_abs_arg (G.owner_complex_nonzero j) hxne,angle_comm,
      Complex.angle_eq_abs_arg hxne (G.owner_complex_nonzero j)]
    exact h

/-- The middle chord uses one rod to each actual endpoint radius. -/
theorem two_owner_face_increment (f : G.Face) (b c : Fin G.boundary.count)
    (hb : G.boundary.owner b∈f.val) (hc : G.boundary.owner c∈f.val) :
    |signedIncrement (G.centers (G.boundary.owner b)) (G.centers (G.boundary.owner c))|<
      Real.arcsin ((U:ℝ)/G.ownerRadius b)+Real.arcsin ((U:ℝ)/G.ownerRadius c) := by
  let w := pointComplex f.witness
  let x := pointComplex (G.centers (G.boundary.owner b))
  let y := pointComplex (G.centers (G.boundary.owner c))
  have hρ : ρ<(U:ℝ) := by simpa only [cast_U] using G.radius_upper
  have hwx : ‖w-x‖≤ρ := by
    rw [pointComplex_sub,pointComplex_norm]
    exact G.face_witness_rods f _ hb
  have hwy : ‖w-y‖≤ρ := by
    rw [pointComplex_sub,pointComplex_norm]
    exact G.face_witness_rods f _ hc
  have hx := one_rod_owner_angle G.radius_nonneg hρ (G.owner_gt_two_U b) hwx
  have hy := one_rod_owner_angle G.radius_nonneg hρ (G.owner_gt_two_U c) hwy
  have htri := angle_le_angle_add_angle y w x
  rw [angle_comm y w] at htri
  have h : angle y x<Real.arcsin ((U:ℝ)/G.ownerRadius b)+
      Real.arcsin ((U:ℝ)/G.ownerRadius c) := by
    change angle w x<Real.arcsin ((U:ℝ)/G.ownerRadius b) at hx
    change angle w y<Real.arcsin ((U:ℝ)/G.ownerRadius c) at hy
    linarith
  rw [Complex.angle_eq_abs_arg (G.owner_complex_nonzero c) (G.owner_complex_nonzero b)] at h
  exact h

end PreparedCover

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem two_edge_ear_route (j : Fin S.cycle.length) (f : G.Face)
    (hb : G.boundary.owner (S.support j)∈f.val)
    (hc : G.boundary.owner (S.support (finRotate S.cycle.length j))∈f.val)
    (hv : S.cycle.vertex (finRotate S.cycle.length j)∈f.val) :
    S.toLocal.increment j+S.toLocal.increment (finRotate S.cycle.length j)=
      signedIncrement (S.point j) (G.centers (G.boundary.owner (S.support j)))+
      signedIncrement (G.centers (G.boundary.owner (S.support j)))
        (G.centers (G.boundary.owner (S.support (finRotate S.cycle.length j))))+
      signedIncrement (G.centers (G.boundary.owner (S.support (finRotate S.cycle.length j))))
        (S.point (finRotate S.cycle.length (finRotate S.cycle.length j))) := by
  have hfirst := G.supported_face_route (S.supportFace j) (S.support j) (S.owner_mem j)
    (S.cycle.vertex j) (S.cycle.vertex (finRotate S.cycle.length j))
    (G.boundary.owner (S.support j)) (S.first_mem j) (S.second_mem j) (S.owner_mem j)
  have hsecond := G.supported_face_route (S.supportFace (finRotate S.cycle.length j))
    (S.support (finRotate S.cycle.length j)) (S.owner_mem _)
    (S.cycle.vertex (finRotate S.cycle.length j))
    (S.cycle.vertex (finRotate S.cycle.length (finRotate S.cycle.length j)))
    (G.boundary.owner (S.support (finRotate S.cycle.length j)))
    (S.first_mem _) (S.second_mem _) (S.owner_mem _)
  have hmiddle := G.supported_face_route f (S.support j) hb
    (G.boundary.owner (S.support j)) (G.boundary.owner (S.support (finRotate S.cycle.length j)))
    (S.cycle.vertex (finRotate S.cycle.length j)) hb hc hv
  change signedIncrement (S.point j) (S.point (finRotate S.cycle.length j))+
      signedIncrement (S.point (finRotate S.cycle.length j))
        (S.point (finRotate S.cycle.length (finRotate S.cycle.length j)))=_
  dsimp only [point]
  linarith

theorem two_edge_ear_capacity (j : Fin S.cycle.length) (f : G.Face)
    (hb : G.boundary.owner (S.support j)∈f.val)
    (hc : G.boundary.owner (S.support (finRotate S.cycle.length j))∈f.val)
    (hv : S.cycle.vertex (finRotate S.cycle.length j)∈f.val) :
    |S.toLocal.increment j+S.toLocal.increment (finRotate S.cycle.length j)|≤
      Real.pi*(G.twoGuardCapacity (S.support j)+
        G.twoGuardCapacity (S.support (finRotate S.cycle.length j))) := by
  have hfirst := (G.owner_core_increment_bounds (S.toLocal.point_close j)).2
  have hlast := (G.owner_core_increment_bounds
    (S.toLocal.next_point_close (finRotate S.cycle.length j))).1
  have hmiddle := G.two_owner_face_increment f (S.support j)
    (S.support (finRotate S.cycle.length j)) hb hc
  rw [S.two_edge_ear_route j f hb hc hv]
  have htri : ∀ x y z : ℝ,|x+y+z|≤|x|+|y|+|z| := by
    intro x y z
    have hxy := abs_add_le x y
    have hxyz := abs_add_le (x+y) z
    linarith
  have h := htri
    (signedIncrement (S.point j) (G.centers (G.boundary.owner (S.support j))))
    (signedIncrement (G.centers (G.boundary.owner (S.support j)))
      (G.centers (G.boundary.owner (S.support (finRotate S.cycle.length j)))))
    (signedIncrement (G.centers (G.boundary.owner (S.support (finRotate S.cycle.length j))))
      (S.point (finRotate S.cycle.length (finRotate S.cycle.length j))))
  have hform (b c : Fin G.boundary.count) :
      Real.pi*(G.twoGuardCapacity b+G.twoGuardCapacity c)=
        Real.arcsin (2*(U:ℝ)/G.ownerRadius b)+Real.arcsin ((U:ℝ)/G.ownerRadius b)+
        Real.arcsin (2*(U:ℝ)/G.ownerRadius c)+Real.arcsin ((U:ℝ)/G.ownerRadius c) := by
    unfold DiskCovering.N17.Lower.Classification.PreparedCover.twoGuardCapacity
    field_simp [ne_of_gt Real.pi_pos]
    ring
  rw [hform]
  change |signedIncrement (S.point j) (G.centers (G.boundary.owner (S.support j)))| <
    Real.arcsin (2*(U:ℝ)/G.ownerRadius (S.support j)) at hfirst
  change |signedIncrement (G.centers (G.boundary.owner (S.support (finRotate S.cycle.length j))))
    (S.point (finRotate S.cycle.length (finRotate S.cycle.length j)))| <
    Real.arcsin (2*(U:ℝ)/G.ownerRadius (S.support (finRotate S.cycle.length j))) at hlast
  linarith

theorem two_guard_ear_price (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (j : Fin S.cycle.length)
    (hends : (S.support j=i ∧ S.support (finRotate S.cycle.length j)=G.next (G.next i)) ∨
      (S.support j=G.next (G.next i) ∧ S.support (finRotate S.cycle.length j)=i))
    (f : G.Face) (hb : G.boundary.owner (S.support j)∈f.val)
    (hc : G.boundary.owner (S.support (finRotate S.cycle.length j))∈f.val)
    (hv : S.cycle.vertex (finRotate S.cycle.length j)∈f.val) :
    |S.toLocal.increment j+S.toLocal.increment (finRotate S.cycle.length j)|≤
      2*Real.pi*(641/1000-G.earArc i) := by
  have hq := G.thirteen_ear_Q_conditions hB i hear
  have hh := G.thirteen_ear_arc_bounds hB i hear
  have hleft := DiskCovering.N17.Lower.Classification.B13RadialComparison.ear_route_price (G.ownerRadius_lower_U i) hh hq.1
  have hright := DiskCovering.N17.Lower.Classification.B13RadialComparison.ear_route_price
    (G.ownerRadius_lower_U (G.next (G.next i))) hh hq.2
  change G.twoGuardCapacity i+G.earArc i≤641/1000 at hleft
  change G.twoGuardCapacity (G.next (G.next i))+G.earArc i≤641/1000 at hright
  have hcapa := S.two_edge_ear_capacity j f hb hc hv
  rcases hends with ⟨hl,hr⟩ | ⟨hl,hr⟩
  all_goals
    rw [hl,hr] at hcapa
    nlinarith [mul_le_mul_of_nonneg_left hleft Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hright Real.pi_pos.le]

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
