module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ShadowBudget
public import DiskCovering.N20.Lower.Classification.CapacityGeometry
public import DiskCovering.N20.Lower.Classification.SupportLineActual

@[expose] public section

/-!
Actual supported cycles and actual owner responsibilities.  All vertices
are original prepared-cover labels; every guard is indexed by the original
boundary cycle and every edge uses one genuine Voronoi face witness.  The
existence theorem constructs these data from the covering itself.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (blend length sqNorm vsmul)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.CapacityPoints DiskCovering.N20.Lower.Classification.RepeatGap
open DiskCovering.N20.Lower.Classification.CapacityGeometry Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

variable {R : ℝ} (D : Data R)

def responsibility (b : Fin D.cycle.count) : ℝ := D.cycle.halfArc b/Real.pi

theorem responsibility_pos (b : Fin D.cycle.count) : 0 < responsibility D b :=
  div_pos (D.cycle.halfArc_pos b) Real.pi_pos

theorem responsibility_sum : (∑ b, responsibility D b)=1 := by
  unfold responsibility
  rw [← Finset.sum_div,D.cycle.halfArc_sum,div_self Real.pi_pos.ne']

theorem responsibility_physical (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count) :
    responsibility D b ≤ Real.arcsin radiusUpper/Real.pi := by
  have hrU := D.below_ceiling.trans_le hRU
  have hrhalf := hrU.trans radiusUpper_lt_half
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  exact (D.cycle.halfArc_le_arcsin D.prepared.normalizedCover hrhalf b).trans
    (Real.arcsin_le_arcsin hrU.le)

theorem working_sq_le (hRU : R ≤ radiusUpper) : D.workingRadius^2 ≤ radiusUpper^2 :=
  (sq_le_sq₀ D.workingRadius_pos.le radiusUpper_pos.le).2
    (D.below_ceiling.trans_le hRU).le

theorem owner_radial (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count) :
    radiusUpper*radialT radiusUpper (responsibility D b) ≤
      length (D.prepared.center (D.cycle.owner b)) := by
  have he (u : ℝ) : Geometry.Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*u)=boundaryPoint u := by
    simp [Geometry.Wheel.RelativeBoundaryAngle.unitPoint, Geometry.Wheel.PolarChordDistance.polarPoint, boundaryPoint]
  apply responsibility_radial_lower radiusUpper_pos radiusUpper_lt_third
    (responsibility_pos D b).le (responsibility_physical D hRU b)
    (lo := 2*Real.pi*D.cycle.turns b.castSucc)
    (hi := 2*Real.pi*D.cycle.turns b.succ)
  · unfold responsibility Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc
    field_simp [Real.pi_pos.ne']
  · rw [he]
    exact (cell_distance_le D.prepared.cover (D.cycle.arc_endpoints b).1).trans
      (working_sq_le D hRU)
  · rw [he]
    exact (cell_distance_le D.prepared.cover (D.cycle.arc_endpoints b).2).trans
      (working_sq_le D hRU)

theorem owner_unit_radial (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count) :
    1-radiusUpper ≤ length (D.prepared.center (D.cycle.owner b)) := by
  have hb : D.cycle.owner b ∈ unitBoundaryCells D.prepared.center :=
    (D.cycle.owner_range _).2 ⟨b,rfl⟩
  have h := boundary_center_far D.prepared.cover hb
  have hrU := D.below_ceiling.trans_le hRU
  linarith

/-- A geometric object, constructed below.  In particular it contains no
preselected core, discrete orbit, capacity inequality, or classification. -/
structure GuardedCycle where
  cycle : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle (innerBoundary D.prepared.center)
  nonzero_angle : (∑ i, AngularStep.step (D.prepared.center (cycle.vertex i))
    (D.prepared.center (cycle.vertex (finRotate cycle.length i)))) ≠ 0
  guard : Fin cycle.length → Fin D.cycle.count
  face : Fin cycle.length → D.Face
  left_mem : ∀ i, cycle.vertex i ∈ (face i).val
  right_mem : ∀ i, cycle.vertex (finRotate cycle.length i) ∈ (face i).val
  guard_mem : ∀ i, D.cycle.owner (guard i) ∈ (face i).val

theorem guardedCycle_exists (hRU : R ≤ radiusUpper) : Nonempty (GuardedCycle D) := by
  classical
  have hrthird := (D.below_ceiling.trans_le hRU).trans radiusUpper_lt_third
  obtain ⟨cycle,hk,hkI,hangle⟩ := exists_actual_angular_cycle D.prepared.toPreparedCover hrthird
  have hguard (i : Fin cycle.length) : ∃ b : Fin D.cycle.count, ∃ f : D.Face,
      cycle.vertex i ∈ f.val ∧ cycle.vertex (finRotate cycle.length i) ∈ f.val ∧
        D.cycle.owner b ∈ f.val := by
    obtain ⟨b,hb,f,hi,hj,hbf,_⟩ :=
      innerBoundary_actual_guard D.prepared.toPreparedCover (cycle.edge_mem i)
    obtain ⟨j,hjowner⟩ := (D.cycle.owner_range b).1 hb
    exact ⟨j,f,hi,hj,by rwa [hjowner]⟩
  choose guard face hleft hright howner using hguard
  exact ⟨⟨cycle,hangle,guard,face,hleft,hright,howner⟩⟩

namespace GuardedCycle
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (blend length sqNorm vsmul)

variable {D} (E : GuardedCycle D)

abbrev k := E.cycle.length
abbrev vertex (i : Fin E.k) : Fin D.prepared.m := E.cycle.vertex i
abbrev point (i : Fin E.k) : Point := D.prepared.center (E.vertex i)
abbrev next : Fin E.k ≃ Fin E.k := finRotate E.k

theorem k_lower : 3 ≤ E.k :=
  E.cycle.length_ge_three (innerBoundary_simple D.prepared.toPreparedCover).1
    (innerBoundary_simple D.prepared.toPreparedCover).2

theorem vertex_inner (i : Fin E.k) : E.vertex i ∈ interiorSites D.prepared.center :=
  (innerBoundary_labels D.prepared.toPreparedCover (E.cycle.edge_mem i)).1

theorem k_upper : E.k ≤ (interiorSites D.prepared.center).card := by
  classical
  have hsub : Finset.univ.image E.vertex ⊆ interiorSites D.prepared.center := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact E.vertex_inner i
  have h := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ E.cycle.vertex_injective,
    Finset.card_univ,Fintype.card_fin] using h

theorem total_budget : D.cycle.count+E.k ≤ 20 := by
  have h := boundary_card_add_interior_card D.prepared.center
  rw [← D.cycle.count_eq_boundary_card] at h
  have hk := E.k_upper
  have hm := D.prepared.within_budget
  omega

theorem edge_avoids_origin (hRU : R ≤ radiusUpper) (i : Fin E.k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (E.point i) (E.point (E.next i)) ≠ (0,0) :=
  innerBoundary_avoids_origin D.prepared.toPreparedCover
    ((D.below_ceiling.trans_le hRU).trans radiusUpper_lt_third)
    (E.cycle.edge_mem i) ht0 ht1

def shadow (i : Fin E.k) : Set Point := {d | ∃ t s : ℝ,
  0 ≤ t ∧ t ≤ 1 ∧ 0 < s ∧ d = vsmul s (blend t (E.point i) (E.point (E.next i)))}

theorem shadows_cover (hRU : R ≤ radiusUpper) (d : Point) (hd : sqNorm d=1) :
    ∃ i, d ∈ E.shadow i := by
  have hdne : d ≠ (0,0) := by intro he; simp [he,sqNorm] at hd
  obtain ⟨i,hi⟩ := DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover.cycle_covers_all_directions E.point
    (fun i t ht ht1 => E.edge_avoids_origin hRU i ht ht1) E.nonzero_angle d
  exact ⟨i,DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover.cone_positive_ray hdne hi⟩

theorem face_rods (hRU : R ≤ radiusUpper) (i : Fin E.k) :
    sqDist (E.point i) (E.face i).witness ≤ radiusUpper^2 ∧
    sqDist (E.point (E.next i)) (E.face i).witness ≤ radiusUpper^2 ∧
    sqDist (D.prepared.center (D.cycle.owner (E.guard i))) (E.face i).witness ≤
      radiusUpper^2 := by
  have h1 := (D.faceWitness_rods (E.face i) (E.left_mem i)).trans (working_sq_le D hRU)
  have h2 := (D.faceWitness_rods (E.face i) (E.right_mem i)).trans (working_sq_le D hRU)
  have h3 := (D.faceWitness_rods (E.face i) (E.guard_mem i)).trans (working_sq_le D hRU)
  exact ⟨by simpa only [DiskCovering.N20.Lower.Classification.Data.faceWitness,sqDist_swap] using h1,
    by simpa only [DiskCovering.N20.Lower.Classification.Data.faceWitness,sqDist_swap] using h2,
    by simpa only [DiskCovering.N20.Lower.Classification.Data.faceWitness,sqDist_swap] using h3⟩

theorem shadow_diameter (hRU : R ≤ radiusUpper) (i : Fin E.k)
    {p q : Point} (hp : p ∈ E.shadow i) (hq : q ∈ E.shadow i) :
    angle p q ≤ 2*Real.pi*F radiusUpper (responsibility D (E.guard i)) := by
  obtain ⟨t,s,ht0,ht1,hs,rfl⟩ := hp
  obtain ⟨u,v,hu0,hu1,hv,rfl⟩ := hq
  rw [angle_pos_smul hs hv]
  have hr := E.face_rods hRU i
  exact same_witness_direction_diameter radiusUpper_pos radiusUpper_lt_third
    (responsibility_pos D _).le (responsibility_physical D hRU _)
    (owner_radial D hRU _) hr.2.2
    (blend_sqDist_le ht0 ht1 hr.1 hr.2.1)
    (blend_sqDist_le hu0 hu1 hr.1 hr.2.1)

def usedOwners : Finset (Fin D.cycle.count) := by
  classical
  exact Finset.univ.image E.guard

theorem guard_used (i : Fin E.k) : E.guard i ∈ E.usedOwners := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem used_positive : 1 ≤ E.usedOwners.card := by
  classical
  have hi : 0 < E.k := E.cycle.length_pos
  have h : E.usedOwners.Nonempty := ⟨E.guard ⟨0,hi⟩,E.guard_used _⟩
  have := Finset.card_pos.mpr h
  omega

theorem used_le_k : E.usedOwners.card ≤ E.k := by
  classical
  have h : (Finset.univ.image E.guard).card ≤ (Finset.univ : Finset (Fin E.k)).card :=
    Finset.card_image_le
  simpa only [usedOwners,Finset.card_univ,Fintype.card_fin] using h

def fiber (b : Fin D.cycle.count) : Finset (Fin E.k) := by
  classical
  exact Finset.univ.filter (fun i => E.guard i=b)

theorem mem_fiber {b : Fin D.cycle.count} {i : Fin E.k} :
    i ∈ E.fiber b ↔ E.guard i=b := by
  classical
  simp [fiber]

theorem fiber_positive {b : Fin D.cycle.count} (hb : b ∈ E.usedOwners) :
    1 ≤ (E.fiber b).card := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
  have h : (E.fiber b).Nonempty := ⟨i,E.mem_fiber.mpr hi⟩
  have := Finset.card_pos.mpr h
  omega

def ownerShadow (b : Fin D.cycle.count) : Set Point :=
  {p | ∃ i, E.guard i=b ∧ p ∈ E.shadow i}

theorem owner_shadows_cover (hRU : R ≤ radiusUpper) (p : Point) (hp : sqNorm p=1) :
    ∃ b : E.usedOwners, p ∈ E.ownerShadow b.val := by
  obtain ⟨i,hi⟩ := E.shadows_cover hRU p hp
  exact ⟨⟨E.guard i,E.guard_used i⟩,i,rfl,hi⟩

theorem owner_shadow_diameter (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count)
    {p q : Point} (hp : p ∈ E.ownerShadow b) (hq : q ∈ E.ownerShadow b) :
    angle p q ≤ 2*Real.pi*G radiusUpper (responsibility D b) := by
  obtain ⟨i,hi,t,s,ht0,ht1,hs,rfl⟩ := hp
  obtain ⟨j,hj,u,v,hu0,hu1,hv,rfl⟩ := hq
  rw [angle_pos_smul hs hv]
  have hri := E.face_rods hRU i
  have hrj := E.face_rods hRU j
  apply same_owner_direction_diameter radiusUpper_pos radiusUpper_lt_third
    (responsibility_pos D b).le (responsibility_physical D hRU b) (owner_radial D hRU b)
  · rw [← hi]
    exact supported_edge_in_owner_disk ht0 ht1 hri.2.2 hri.1 hri.2.1
  · rw [← hj]
    exact supported_edge_in_owner_disk hu0 hu1 hrj.2.2 hrj.1 hrj.2.1

theorem single_owner_shadow_diameter (hRU : R ≤ radiusUpper) (b : Fin D.cycle.count)
    (hsingle : (E.fiber b).card=1)
    {p q : Point} (hp : p ∈ E.ownerShadow b) (hq : q ∈ E.ownerShadow b) :
    angle p q ≤ 2*Real.pi*F radiusUpper (responsibility D b) := by
  classical
  obtain ⟨i,hi,hp⟩ := hp
  obtain ⟨j,hj,hq⟩ := hq
  obtain ⟨i₀,he⟩ := Finset.card_eq_one.mp hsingle
  have hii : i=i₀ := by
    have h := E.mem_fiber.mpr hi
    rw [he] at h
    exact Finset.mem_singleton.mp h
  have hjj : j=i₀ := by
    have h := E.mem_fiber.mpr hj
    rw [he] at h
    exact Finset.mem_singleton.mp h
  have hij : i=j := hii.trans hjj.symm
  rw [← hij] at hq
  simpa only [hi] using E.shadow_diameter hRU i hp hq

end GuardedCycle

theorem F_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    0 ≤ F radiusUpper a := by
  have hT := radialT_gt_two radiusUpper_pos radiusUpper_lt_third ha0 ha
  exact div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg (by norm_num) (by linarith))) Real.pi_pos.le

theorem G_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    0 ≤ G radiusUpper a := by
  have hT := radialT_gt_two radiusUpper_pos radiusUpper_lt_third ha0 ha
  exact div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg (by norm_num) (by linarith))) Real.pi_pos.le

theorem F_le_G {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    F radiusUpper a ≤ G radiusUpper a := by
  have h := (physical_repeat_gap radiusUpper_pos radiusUpper_lt_third ha0 ha).1
  exact sub_nonneg.mp h

theorem G_le_zero {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin radiusUpper/Real.pi) :
    G radiusUpper a ≤ G radiusUpper 0 :=
  DiskCovering.N20.Lower.Classification.SupportLines.G_antitone radiusUpper_pos radiusUpper_lt_third (by norm_num) ha0 ha

theorem G_lt_three_tenths {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi) : G radiusUpper a < 3/10 := by
  have h := (G_le_zero ha0 ha).trans_lt actual_zeroG
  have hq : (gZeroUpper : ℝ) < 3/10 := by norm_num [gZeroUpper]
  exact h.trans hq

theorem F_lt_three_tenths {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin radiusUpper/Real.pi) : F radiusUpper a < 3/10 :=
  (F_le_G ha0 ha).trans_lt (G_lt_three_tenths ha0 ha)

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
