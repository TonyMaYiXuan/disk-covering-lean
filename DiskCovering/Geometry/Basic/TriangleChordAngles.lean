module

public import DiskCovering.Geometry.Circle.ThreeNeighborDisks
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

@[expose] public section

/-!
Short chord angles of a real triangle with one actual circumcircle of
radius at most U.  All three triangle inequalities and the total-angle
bound are proved, including obtuse triangles.  The key scalar inequality
is subadditivity of `asin(t*sin a)` for `0≤t≤1`; it is proved directly from
sine addition and the genuine principal-arcsine branch.
-/

namespace DiskCovering.Geometry.Basic.TriangleChordAngles

open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization
noncomputable section

def scaledAngle (t a : ℝ) : ℝ := Real.arcsin (t*Real.sin a)

theorem scaledAngle_nonneg {t a : ℝ} (ht : 0≤t)
    (ha : a∈Set.Icc (0:ℝ) Real.pi) : 0≤scaledAngle t a := by
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
  simpa [scaledAngle,Real.arcsin_zero] using Real.arcsin_le_arcsin (mul_nonneg ht hs)

theorem scaledAngle_le {t a : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) Real.pi) : scaledAngle t a≤a := by
  by_cases hhalf : a≤Real.pi/2
  · have hs:=Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
    have hh:=Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_right ht.2 hs)
    rw [one_mul,Real.arcsin_sin (by linarith [ha.1,Real.pi_pos]) hhalf] at hh
    exact hh
  · exact (Real.arcsin_le_pi_div_two _).trans (le_of_not_ge hhalf)

theorem sin_scaledAngle {t a : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) Real.pi) :
    Real.sin (scaledAngle t a)=t*Real.sin a := by
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
  have hlo : 0≤t*Real.sin a := mul_nonneg ht.1 hs
  have hhi : t*Real.sin a≤1 :=
    (mul_le_mul_of_nonneg_left (Real.sin_le_one a) ht.1).trans (by simpa using ht.2)
  exact Real.sin_arcsin (by linarith) hhi

theorem cos_le_scaledAngle {t a : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) Real.pi) :
    Real.cos a≤Real.cos (scaledAngle t a) := by
  have hlo:=scaledAngle_nonneg ht.1 ha
  have hhi : scaledAngle t a≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hc : 0≤Real.cos (scaledAngle t a) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hhi⟩
  have hsquare : 0≤1-t^2 := by nlinarith [ht.1,ht.2]
  have hterm:=mul_nonneg hsquare (sq_nonneg (Real.sin a))
  have hcircle:=Real.sin_sq_add_cos_sq (scaledAngle t a)
  rw [sin_scaledAngle ht ha] at hcircle
  nlinarith [Real.sin_sq_add_cos_sq a]

/-- No acuteness of a or b is required.  If the two principal values
already sum to at least π/2, the global arcsine range closes the proof. -/
theorem scaledAngle_subadd {t a b : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) Real.pi) (hb : b∈Set.Icc (0:ℝ) Real.pi) :
    scaledAngle t (a+b)≤scaledAngle t a+scaledAngle t b := by
  by_cases hsum : Real.pi/2≤scaledAngle t a+scaledAngle t b
  · exact (Real.arcsin_le_pi_div_two _).trans hsum
  · have hA:=scaledAngle_nonneg ht.1 ha
    have hB:=scaledAngle_nonneg ht.1 hb
    have hsa:=mul_nonneg ht.1 (Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2)
    have hsb:=mul_nonneg ht.1 (Real.sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2)
    have hsin : t*Real.sin (a+b)≤Real.sin (scaledAngle t a+scaledAngle t b) := by
      calc
        _ = (t*Real.sin a)*Real.cos b+Real.cos a*(t*Real.sin b) := by
          rw [Real.sin_add]
          ring
        _ ≤ (t*Real.sin a)*Real.cos (scaledAngle t b)+
            Real.cos (scaledAngle t a)*(t*Real.sin b) :=
          add_le_add (mul_le_mul_of_nonneg_left (cos_le_scaledAngle ht hb) hsa)
            (mul_le_mul_of_nonneg_right (cos_le_scaledAngle ht ha) hsb)
        _ = _ := by rw [Real.sin_add,sin_scaledAngle ht ha,sin_scaledAngle ht hb]
    have hh:=Real.arcsin_le_arcsin hsin
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (le_of_not_ge hsum)] at hh
    exact hh

theorem scaled_triangle {t a b c : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) Real.pi) (hb : b∈Set.Icc (0:ℝ) Real.pi)
    (hc : c∈Set.Icc (0:ℝ) Real.pi) (hsum : a+b+c=Real.pi) :
    scaledAngle t a+scaledAngle t b+scaledAngle t c≤Real.pi ∧
    scaledAngle t a≤scaledAngle t b+scaledAngle t c ∧
    scaledAngle t b≤scaledAngle t c+scaledAngle t a ∧
    scaledAngle t c≤scaledAngle t a+scaledAngle t b := by
  have hex (x y z : ℝ) (hx : x+y+z=Real.pi) :
      scaledAngle t x=scaledAngle t (y+z) := by
    unfold scaledAngle
    rw [show x=Real.pi-(y+z) by linarith,Real.sin_pi_sub]
  refine ⟨?_,?_,?_,?_⟩
  · linarith [scaledAngle_le ht ha,scaledAngle_le ht hb,scaledAngle_le ht hc]
  · rw [hex a b c hsum]
    exact scaledAngle_subadd ht hb hc
  · rw [hex b c a (by linarith)]
    exact scaledAngle_subadd ht hc ha
  · rw [hex c a b (by linarith)]
    exact scaledAngle_subadd ht ha hb

theorem triangle_angle_sum {a b c : Point}
    (hne : cross (vsub b a) (vsub c a)≠0) :
    angle (vsub b a) (vsub c a)+angle (vsub c b) (vsub a b)+
      angle (vsub a c) (vsub b c)=Real.pi := by
  by_cases hp : 0<cross (vsub b a) (vsub c a)
  · exact Circle.ThreeNeighborDisks.triangle_angle_sum hp
  · have hs : cross (vsub c a) (vsub b a)= -cross (vsub b a) (vsub c a) := by
      dsimp [cross]
      ring
    have hh:=Circle.ThreeNeighborDisks.triangle_angle_sum (a:=a) (b:=c) (c:=b)
      (by rw [hs]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne))
    rw [angle_symm (vsub c a) (vsub b a),angle_symm (vsub b c) (vsub a c),
      angle_symm (vsub a b) (vsub c b)] at hh
    linarith

theorem actual_sine {a b c o : Point} {R : ℝ} (hR : 0≤R)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0) :
    length (vsub b c)=2*R*Real.sin (angle (vsub b a) (vsub c a)) := by
  by_cases hp : 0<cross (vsub b a) (vsub c a)
  · have hl:=lengths_pos_of_cross_pos hp
    exact Circle.CircleTriangleSine.chord_eq_two_radius_sine hR ha hb hc hl.1 hl.2
      (angle_mem_Icc _ _) (cross_eq_of_nonneg hp.le)
  · have hs : cross (vsub c a) (vsub b a)= -cross (vsub b a) (vsub c a) := by
      dsimp [cross]
      ring
    have hp' : 0<cross (vsub c a) (vsub b a) := by
      rw [hs]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne)
    have hl:=lengths_pos_of_cross_pos hp'
    have hh:=Circle.CircleTriangleSine.chord_eq_two_radius_sine hR ha hc hb hl.1 hl.2
      (angle_mem_Icc _ _) (cross_eq_of_nonneg hp'.le)
    simpa only [length_vsub_swap,angle_symm] using hh

def phase (U : ℝ) (a b : Point) : ℝ :=
  Real.arcsin (length (vsub a b)/(2*U))/Real.pi

theorem phase_symm (U : ℝ) (a b : Point) : phase U a b=phase U b a := by
  unfold phase
  rw [length_vsub_swap]

theorem phase_mem {U : ℝ} (hU : 0<U) (a b : Point) :
    phase U a b∈Set.Icc (0:ℝ) (1/2) := by
  have hlo : 0≤Real.arcsin (length (vsub a b)/(2*U)) := by
    simpa using Real.arcsin_le_arcsin (div_nonneg (length_nonneg _) (by positivity : 0≤2*U))
  exact ⟨div_nonneg hlo Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).mpr
      (by linarith [(Real.arcsin_le_pi_div_two (length (vsub a b)/(2*U)))])⟩

def Constraints (U : ℝ) (a b c : Point) : Prop :=
  phase U a b+phase U b c+phase U c a≤1 ∧
  phase U a b≤phase U b c+phase U c a ∧
  phase U b c≤phase U c a+phase U a b ∧
  phase U c a≤phase U a b+phase U b c

theorem circle_constraints {a b c o : Point} {R U : ℝ}
    (hR : 0≤R) (hU : 0<U) (hRU : R≤U)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0) : Constraints U a b c := by
  have hnB : cross (vsub c b) (vsub a b)≠0 := by
    have he : cross (vsub c b) (vsub a b)=cross (vsub b a) (vsub c a) := by
      dsimp [cross,vsub]
      ring
    rwa [he]
  have hnC : cross (vsub a c) (vsub b c)≠0 := by
    have he : cross (vsub a c) (vsub b c)=cross (vsub b a) (vsub c a) := by
      dsimp [cross,vsub]
      ring
    rwa [he]
  let A:=angle (vsub b a) (vsub c a)
  let B:=angle (vsub c b) (vsub a b)
  let C:=angle (vsub a c) (vsub b c)
  have hs:=scaled_triangle
    (show R/U∈Set.Icc (0:ℝ) 1 from ⟨div_nonneg hR hU.le,(div_le_one hU).mpr hRU⟩)
    (angle_mem_Icc (vsub b a) (vsub c a))
    (angle_mem_Icc (vsub c b) (vsub a b))
    (angle_mem_Icc (vsub a c) (vsub b c)) (triangle_angle_sum hne)
  have hA : phase U b c=scaledAngle (R/U) A/Real.pi := by
    unfold phase scaledAngle
    rw [actual_sine hR ha hb hc hne]
    congr 2
    dsimp [A]
    field_simp [hU.ne']
  have hB : phase U c a=scaledAngle (R/U) B/Real.pi := by
    unfold phase scaledAngle
    rw [actual_sine hR hb hc ha hnB]
    congr 2
    dsimp [B]
    field_simp [hU.ne']
  have hC : phase U a b=scaledAngle (R/U) C/Real.pi := by
    unfold phase scaledAngle
    rw [actual_sine hR hc ha hb hnC]
    congr 2
    dsimp [C]
    field_simp [hU.ne']
  change scaledAngle (R/U) A+scaledAngle (R/U) B+scaledAngle (R/U) C≤Real.pi ∧ _ at hs
  unfold Constraints
  rw [hA,hB,hC]
  refine ⟨?_,?_,?_,?_⟩
  · rw [←add_div,←add_div]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [hs.1]
  · simpa only [add_div] using div_le_div_of_nonneg_right hs.2.2.2 Real.pi_pos.le
  · simpa only [add_div] using div_le_div_of_nonneg_right hs.2.1 Real.pi_pos.le
  · simpa only [add_div] using div_le_div_of_nonneg_right hs.2.2.1 Real.pi_pos.le

theorem phase_le_opposite {a b c o : Point} {R U : ℝ}
    (hR : 0≤R) (hU : 0<U) (hRU : R≤U)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0) :
    phase U b c≤angle (vsub b a) (vsub c a)/Real.pi := by
  have ht : R/U∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hR hU.le,(div_le_one hU).mpr hRU⟩
  have harg : length (vsub b c)/(2*U)=
      (R/U)*Real.sin (angle (vsub b a) (vsub c a)) := by
    rw [actual_sine hR ha hb hc hne]
    field_simp [hU.ne']
  unfold phase
  rw [harg]
  exact div_le_div_of_nonneg_right (scaledAngle_le ht (angle_mem_Icc _ _)) Real.pi_pos.le

/-- The two spokes of a real face consume at most the complement of its
actual central angle. This is stronger than substituting the opposite
short chord angle, and is the inequality needed for the spoke budget. -/
theorem spoke_pair_le {a b c o : Point} {R U : ℝ}
    (hR : 0≤R) (hU : 0<U) (hRU : R≤U)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0) :
    phase U a b+phase U a c≤1-angle (vsub b a) (vsub c a)/Real.pi := by
  have hnB : cross (vsub c b) (vsub a b)≠0 := by
    have he : cross (vsub c b) (vsub a b)=cross (vsub b a) (vsub c a) := by
      dsimp [cross,vsub]; ring
    rwa [he]
  have hnC : cross (vsub a c) (vsub b c)≠0 := by
    have he : cross (vsub a c) (vsub b c)=cross (vsub b a) (vsub c a) := by
      dsimp [cross,vsub]; ring
    rwa [he]
  have hB:=phase_le_opposite hR hU hRU hb hc ha hnB
  have hC:=phase_le_opposite hR hU hRU hc ha hb hnC
  rw [phase_symm U c a] at hB
  have hsum:=triangle_angle_sum hne
  have hdiv : angle (vsub b a) (vsub c a)/Real.pi+
      angle (vsub c b) (vsub a b)/Real.pi+
      angle (vsub a c) (vsub b c)/Real.pi=1 := by
    rw [←add_div,←add_div,hsum,div_self Real.pi_ne_zero]
  linarith

/-- Direct instantiation on every actual Voronoi face. The three equal
distances and their radius bound come from its original common witness. -/
theorem actual_face_constraints {n : ℕ} {c : Fin n→Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : UnitDiskVoronoi.VoronoiStarBudget.IncidentFace c z) :
    Constraints U (c z) (c (UnitDiskVoronoi.VoronoiStarBudget.other f 0))
      (c (UnitDiskVoronoi.VoronoiStarBudget.other f 1)) := by
  obtain ⟨hz,ha,hb⟩:=UnitDiskVoronoi.VoronoiStarBudget.face_equidistances h f
  exact circle_constraints (UnitDiskVoronoi.VoronoiStarBudget.radius_bound h f).1 hU
    ((UnitDiskVoronoi.VoronoiStarBudget.radius_bound h f).2.trans hrU) hz ha hb
    (UnitDiskVoronoi.VoronoiStarBudget.face_cross_ne h f)

theorem actual_spoke_pair_le {n : ℕ} {c : Fin n→Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : UnitDiskVoronoi.VoronoiStarBudget.IncidentFace c z) :
    phase U (c z) (c (UnitDiskVoronoi.VoronoiStarBudget.other f 0))+
      phase U (c z) (c (UnitDiskVoronoi.VoronoiStarBudget.other f 1))≤
      1-UnitDiskVoronoi.VoronoiStarBudget.faceAngle f/Real.pi := by
  obtain ⟨hz,ha,hb⟩:=UnitDiskVoronoi.VoronoiStarBudget.face_equidistances h f
  exact spoke_pair_le (UnitDiskVoronoi.VoronoiStarBudget.radius_bound h f).1 hU
    ((UnitDiskVoronoi.VoronoiStarBudget.radius_bound h f).2.trans hrU) hz ha hb
    (UnitDiskVoronoi.VoronoiStarBudget.face_cross_ne h f)


end
end DiskCovering.Geometry.Basic.TriangleChordAngles
