module

public import DiskCovering.N25.Lower.B15.ShellChord.Prices
public import DiskCovering.N25.Lower.B16.Plane.Short.Model

@[expose] public section

/-! A single polar lift for the actual eight shell sites alternating with
their original exterior witnesses. Every coordinate uses the same rotation. -/
namespace DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg length_sq sqNorm vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Classification.B16CandidateSource DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)

abbrev U : ℝ := Residual.Capacity.upper

def shellSlot (k : Nat) : Fin 8 := ⟨(k/2)%8,by omega⟩

/-- The sixteen points alternate the actual shell centers and their own
exterior face witnesses. Index sixteen is the original first shell center. -/
noncomputable def node (k : Nat) : Point :=
  if k%2=0 then C.center (P.shell (shellSlot k)) else (P.outside (shellSlot k)).witness

noncomputable def half (k : Nat) : ℝ :=
  if k%2=0 then P.X (shellSlot k) else P.Y (shellSlot k)

private theorem slot_even (k : Nat) (h : k%2=0) : shellSlot (k+1)=shellSlot k := by
  apply Fin.ext
  change ((k+1)/2)%8=(k/2)%8
  omega

private theorem slot_odd (k : Nat) (h : k%2≠0) : shellSlot (k+1)=nextShell (shellSlot k) := by
  apply Fin.ext
  change ((k+1)/2)%8=((k/2)%8+1)%8
  omega

theorem node_turn (k : Nat) :
    P.orientation*DiskCovering.Geometry.Basic.SignedAngle.turn (node P k) (node P (k+1))=half P k := by
  by_cases h : k%2=0
  · have hn : (k+1)%2≠0 := by omega
    simp only [node,half,ite_eq_left h,ite_eq_right hn,slot_even k h]
    rfl
  · have hn : (k+1)%2=0 := by omega
    simp only [node,half,ite_eq_right h,ite_eq_left hn,slot_odd k h]
    rfl

theorem node_positive (k : Nat) : 0<length (node P k) := by
  by_cases h : k%2=0
  · rw [node,ite_eq_left h]
    have hs := (P.endpoint_facts (shellSlot k) false).2.2.1
    change 1<length (C.center (P.shell (shellSlot k)))/U at hs
    have hu : 0<U := Residual.Capacity.upper_pos
    exact hu.trans (by simpa using (lt_div_iff₀ hu).mp hs)
  · rw [node,ite_eq_right h]
    have ht := DiskCovering.Energy.SupportCapacity.radial_bounds Residual.Capacity.upper_pos
      Residual.Capacity.upper_sq ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover
        (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C) (P.ownerIndex (shellSlot k)))
    have hw := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_witness_radial C.boundary
      (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
      (P.ownerIndex (shellSlot k)) (P.outside (shellSlot k)) (by rw [P.outside_vertices]; simp)
    exact (mul_pos Residual.Capacity.upper_pos (show 0<DiskCovering.Energy.SupportCapacity.radialT U
      ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex (shellSlot k)))-1 by linarith [ht.2.2.2.2])).trans_le hw

/-- One similarity carries every source point, including all shared face
witnesses and boundary switches. The normalization is by the rational cap. -/
noncomputable def place (t : ℝ) (p : Point) : Point :=
  vsmul (1/U) ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t).apply (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed p))

theorem place_distance (t : ℝ) (p q : Point) :
    sqDist (place P t p) (place P t q)=sqDist p q/U^2 := by
  rw [place,place,sqDist_scale,DiskCovering.Geometry.Basic.Rotation.sqDist_apply,DiskCovering.Geometry.Basic.OrthogonalPhase.reflected_distance]
  field_simp [ne_of_gt (show 0<U from Residual.Capacity.upper_pos)]

theorem place_length (t : ℝ) (p : Point) : length (place P t p)=length p/U := by
  have hs : 0≤1/U := one_div_nonneg.mpr Residual.Capacity.upper_pos.le
  rw [place,DiskCovering.Geometry.Basic.OrthogonalPhase.scale_length hs,DiskCovering.Energy.SupportCapacity.PolarFrame.rotation_length,
    DiskCovering.Geometry.Basic.OrthogonalPhase.reflected_length]
  ring

noncomputable def turnSum (h : Nat) : ℝ := ∑ j∈Finset.range h,half P j

noncomputable def meanShift (marks : Finset (Fin 16)) : ℝ :=
  (∑ j∈marks,((j.val:ℝ)/16-turnSum P j.val))/(marks.card:ℝ)

noncomputable def theta (marks : Finset (Fin 16)) (h : Nat) : ℝ :=
  turnSum P h+meanShift P marks

theorem theta_succ (marks : Finset (Fin 16)) (h : Nat) :
    theta P marks (h+1)=theta P marks h+half P h := by
  rw [theta,theta,turnSum,Finset.sum_range_succ]
  dsimp only [turnSum]
  ring

theorem theta_zero :
    theta P Finset.univ 0=15/32-(
      15*half P 0+
      14*half P 1+
      13*half P 2+
      12*half P 3+
      11*half P 4+
      10*half P 5+
      9*half P 6+
      8*half P 7+
      7*half P 8+
      6*half P 9+
      5*half P 10+
      4*half P 11+
      3*half P 12+
      2*half P 13+
      1*half P 14)/16 := by
  norm_num [theta,meanShift,turnSum,Fin.sum_univ_succ,Finset.sum_range_succ]; ring

/-- The initial phase cancels out of the actual coordinate formula. The
same expression covers the sixteen-point and deep-neighbor mean gauges. -/
theorem common_gauge (marks : Finset (Fin 16)) :
    ∃ t : ℝ,∀ h : Fin 16,place P t (node P h.val)=
      polarPoint (length (node P h.val)/U) (2*Real.pi*theta P marks h.val) := by
  let L := DiskCovering.Geometry.Basic.PrincipalAngleLift.actual (n:=16) (node P) (fun i _ => node_positive P i)
  have prefix_eq (n : Nat) (hn : n≤16) :
      P.orientation*(L.angle n-L.angle 0)=turnSum P n := by
    induction n with
    | zero => simp [turnSum]
    | succ n ih =>
      have hprev := ih (by omega)
      have hstep := L.principal n (by omega)
      have hscaled := congrArg (fun v : ℝ => P.orientation*v) hstep
      rw [node_turn P] at hscaled
      rw [turnSum,Finset.sum_range_succ]
      change _=turnSum P n+half P n
      nlinarith only [hscaled,hprev]
  let t := meanShift P marks-P.orientation*L.angle 0
  refine ⟨t,?_⟩
  intro h
  let p := node P h.val
  have orig : p=polarPoint (length p) (2*Real.pi*L.angle h.val) := L.polar h.val h.isLt.le
  have ref : DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed p=
      polarPoint (length p) (2*Real.pi*(P.orientation*L.angle h.val)) := by
    conv_lhs => rw [orig]
    cases hb : P.reversed <;>
      simp [DiskCovering.Geometry.Basic.OrthogonalPhase.reflected,DiskCovering.Geometry.Basic.OrthogonalPhase.reflect,DiskCovering.N25.Lower.B15.ShellChord.Frame.orientation,hb,
        polarPoint,mul_neg,Real.cos_neg,Real.sin_neg]
  have phase : P.orientation*L.angle h.val+t=theta P marks h.val := by
    have hs := prefix_eq h.val h.isLt.le
    dsimp only [t,theta]
    linarith only [hs]
  change vsmul _ ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation _).apply (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected _ p))=_
  rw [ref,DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation_polar,phase]
  apply Prod.ext <;> dsimp [vsmul,polarPoint,p] <;> ring

theorem exterior_rod (t : ℝ) (i : Fin 8) (v : Fin C.m) (hv : v∈(P.outside i).val) :
    sqDist (place P t (P.outside i).witness) (place P t (C.center v))≤1 := by
  have hw := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three hv
  rw [place_distance]
  exact (div_le_iff₀ (sq_pos_of_pos (show 0<U from Residual.Capacity.upper_pos))).mpr (by simpa using hw)

theorem box_of_inUnitDisk (t : ℝ) (p : Point) (hp : inUnitDisk p) :
    |(place P t p).1|≤5 ∧ |(place P t p).2|≤5 := by
  let q := place P t p
  have hr : length p≤1 := length_le_of_sq_le (by norm_num) (by
    simpa [inUnitDisk,sqNorm,sqDist] using hp)
  have hu : 0<U := Residual.Capacity.upper_pos
  have ul : 1≤5*U := by norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper]
  have hq : length q≤5 := by
    rw [show q=place P t p from rfl,place_length]
    exact (div_le_iff₀ hu).mpr (hr.trans ul)
  have hsq := length_sq q
  change (length q)^2=q.1^2+q.2^2 at hsq
  change |q.1|≤5 ∧ |q.2|≤5
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [hsq,hq,length_nonneg q,sq_nonneg q.1,sq_nonneg q.2]
end
end DiskCovering.N25.Lower.B15.ShellChord.Chart
