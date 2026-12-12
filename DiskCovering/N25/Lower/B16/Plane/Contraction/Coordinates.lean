module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Owner
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Replay

@[expose] public section

/-! Common physical coordinates for every priced column in the advanced
programs. Exterior witness radii use a real adjacent deep neighbour. -/

namespace DiskCovering.N25.Lower.B16.Plane.Contraction
open DiskCovering.Geometry.Basic (dot length length_nonneg length_vsub_triangle sqNorm unitDisk_iff vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

def ringPoint (i : Fin 16) : Knot :=
  if i.val%2=0 then .site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (shellSlot i.val)) else .witness (.outer (shellSlot i.val))

theorem ring_original (i : Fin 16) : point H (ringPoint i)=place P H.frame.phase (node P i.val) := by
  by_cases even : i.val%2=0
  · simp only [ringPoint,even,ite_true,point,DiskCovering.N25.Lower.B16.Plane.Faces.point,DiskCovering.N25.Lower.B16.Plane.Faces.shell_label,node]
  · simp only [ringPoint,even,ite_false,point,original,node]

theorem center_box (v : Fin 10) : |(point H (.site v)).1|≤5 ∧ |(point H (.site v)).2|≤5 :=
  H.frame.frameBox _ ((unitDisk_iff _).mpr (by
    dsimp only [DiskCovering.N25.Lower.B16.Plane.Faces.point]
    nlinarith only [C.normalizedCover.radial_wall (DiskCovering.N25.Lower.B16.Plane.Faces.label P v), sq_nonneg ρ]))

theorem coord_box (k : Knot) : |(point H k).1|≤5 ∧ |(point H k).2|≤5 := by
  cases k with
  | site v => exact center_box H v
  | origin => norm_num [point]
  | witness f => exact H.frame.frameBox _ (DiskCovering.N25.Lower.B16.Plane.Short.face_mem (original H f))

def spoke (g : Family) (i : Fin 8) : Prop :=
  ∃ j : Fin 8,i.val∈coreSites g j ∧ 8∈coreSites g j

instance (g : Family) (i : Fin 8) : Decidable (spoke g i) := by
  dsimp only [spoke]
  infer_instance

theorem radial_triangle (p q : Point) : length p≤length (vsub p q)+length q := by
  have h:=length_vsub_triangle p q (0,0)
  simpa only [length_vsub_zero] using h

theorem spoke_radius (i : Fin 8) (hi : spoke g i) :
    length (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i)))≤3 := by
  obtain ⟨f,hs,hd⟩:=hi
  have edge:=chord_box H (.central f) (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i) 8 hs hd
  have tri:=radial_triangle (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i))) (point H (.site 8))
  rw [←scaled_chord H] at edge
  have hub:=hub_placement H
  have q : (4:ℝ)≤1/U := by norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper]
  dsimp only [halfLength] at edge
  linarith only [edge.2,tri,hub,q]

theorem witness_radius (i : Fin 8) : length (point H (.witness (.outer i)))≤4 := by
  have cover : ∀ f : Family,∀ j : Fin 8,spoke f j ∨ spoke f (nextShell j) := by
    intro f; cases f <;> decide +kernel
  have close (j : Fin 8) (hj : (.outer i : FaceId).sees g (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j)) (sp : spoke g j) :
      length (point H (.witness (.outer i)))≤4 := by
    have step:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) (by simpa only [one_pow] using rod H (.outer i) (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j) hj)
    have tri:=radial_triangle (point H (.witness (.outer i))) (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j)))
    linarith only [step,tri,spoke_radius H j sp]
  rcases cover g i with l|r
  · exact close i (Or.inl rfl) l
  · exact close (nextShell i) (Or.inr (Or.inl rfl)) r

def radiusUpper (g : Family) (i : Fin 16) : ℚ :=
  if i.val%2=1 then 4 else if spoke g (shellSlot i.val) then 3 else 5

include H in
theorem radius_upper (i : Fin 16) : DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P i.val≤(radiusUpper g i:ℝ) := by
  have near : length (point H (ringPoint i))=DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P i.val := by
    rw [ring_original,place_length]; rfl
  by_cases e : i.val%2=0
  · have en : i.val%2≠1 := by omega
    by_cases h : spoke g (shellSlot i.val)
    · rw [radiusUpper,ite_eq_right en,ite_eq_left h,←near,ringPoint,ite_eq_left e]
      exact spoke_radius H _ h
    · rw [radiusUpper,ite_eq_right en,ite_eq_right h]
      exact (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt_bounds P _).2
  · have en : i.val%2=1 := by omega
    rw [radiusUpper,ite_eq_left en,←near,ringPoint,ite_eq_right e]
    exact witness_radius H _

inductive Ray where
  | inner (i : Fin 16)
  | outer
  deriving DecidableEq, Repr

def Ray.knot : Ray → Knot
  | .inner i => ringPoint i
  | .outer => .site 9

noncomputable def Ray.rad : Ray → ℝ
  | .inner i => DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P i.val
  | .outer => Owner.radial (P:=P)

noncomputable def Ray.phase : Ray → ℝ
  | .inner i => theta P g.gauge i.val
  | .outer => Owner.zeta H

theorem Ray.polar (v : Ray) : point H v.knot=polarPoint (v.rad (P:=P)) (2*Real.pi*(v.phase H)) := by
  cases v with
  | inner i => exact (ring_original H i).trans (H.frame.polar i)
  | outer => exact Owner.polar H

theorem Ray.rad_nonnegative (v : Ray) : 0≤v.rad (P:=P) := by
  cases v <;> exact div_nonneg (length_nonneg _) Residual.Capacity.upper_pos.le

theorem Ray.rad_le_five (v : Ray) : v.rad (P:=P)≤5 := by
  cases v with
  | inner i => exact (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt_bounds P _).2
  | outer =>
    have q : (1:ℝ)/U≤5 := by norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper]
    exact (Owner.radial_window (P:=P)).2.2.trans q

theorem ray_length (v : Ray) : length (point H v.knot)=v.rad (P:=P) := by
  cases v with
  | inner i => rw [Ray.knot,ring_original,place_length]; rfl
  | outer => exact Owner.located_length H

theorem direction_radius (v : Ray) (m : Point) (unit : sqNorm m≤1) :
    dot m (point H v.knot)≤v.rad (P:=P) := by
  calc
    _ ≤ length (point H v.knot) := DiskCovering.N25.Lower.Geometry.MidpointLensPlane.unit_projection_le unit
    _ = v.rad (P:=P) := by
      cases v with
      | inner j => rw [Ray.knot,ring_original,place_length]; rfl
      | outer => exact Owner.located_length H

include H in
theorem closed_triangle {a b c : Fin 10} (listed : DiskCovering.N25.Lower.B16.Plane.Faces.Listed g.core (decide (g≠.distinct)) a b c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    DiskCovering.N25.Lower.B16.Plane.Faces.angle P a b+DiskCovering.N25.Lower.B16.Plane.Faces.angle P b c+DiskCovering.N25.Lower.B16.Plane.Faces.angle P c a≤1 := by
  have marked : decide (g≠Family.distinct)=true → (0:Fin 8)∈P.repeats := by
    rw [H.marked]; cases g <;> decide
  exact (DiskCovering.N25.Lower.B16.Plane.Faces.triangle P marked (H.core.symm ▸ listed) hab hac hbc).1.1

end DiskCovering.N25.Lower.B16.Plane.Contraction
