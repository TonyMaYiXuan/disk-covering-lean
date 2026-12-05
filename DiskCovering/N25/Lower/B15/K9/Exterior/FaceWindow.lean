module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SwitchPaths
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
public import DiskCovering.Geometry.Radial.DiskRadialShadow

@[expose] public section

/-! A single circular arc for all shoulders of the same actual Voronoi face. -/

namespace DiskCovering.N25.B15.NineExterior.FaceWindow

open Classification CentralPatchBoundary TwoLayerBoundaryCount UnitDiskVoronoi SwitchPaths
open scoped BigOperators
noncomputable section

private theorem radial_range {p q : Point} {u : ℝ} (hu : 0≤u) (hs : u<1)
    (hq : sqNorm q=1) (hd : sqDist q p≤u^2) : 0<length p ∧ |length p-1|≤u := by
  have hl : length q=1 := by simp [length,hq]
  have dot := dot_le_length_mul q p
  rw [hl,one_mul] at dot
  rw [sqDist_eq,hq,←length_sq p] at hd
  have sq : (length p-1)^2≤u^2 := by nlinarith only [dot,hd]
  have dist : |length p-1|≤u :=
    SupportCapacity.nonneg_le_of_sq_le (abs_nonneg _) hu (by simpa only [sq_abs] using sq)
  exact ⟨by linarith [(abs_le.mp dist).1],dist⟩

theorem sine_cap {ρ : ℝ} (C : Prepared25 ρ) :
    Real.arcsin (4*ρ)/Real.pi < (AngularCaps.cap 3 : ℝ) := by
  have h₀ := C.cover.1
  have h₁ : ρ<1/4 := C.radius_lt.trans radius_lt_quarter
  have hA : (AngularCaps.cap 3 : ℝ)∈Set.Ioo 0 (1/2) :=
    ⟨by norm_num [AngularCaps.cap],by norm_num [AngularCaps.cap]⟩
  have hs := AngularCaps.radius_lt_sine_cap 3
  change (4 : ℝ)*radius < Real.sin (Real.pi*(AngularCaps.cap 3 : ℝ)) at hs
  apply (div_lt_iff₀ Real.pi_pos).mpr
  rw [mul_comm (AngularCaps.cap 3 : ℝ) Real.pi]
  apply (Real.arcsin_lt_iff_lt_sin (show 4*ρ∈Set.Icc (-1 : ℝ) 1 by constructor <;> linarith)
    (show Real.pi*(AngularCaps.cap 3 : ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      have hh := mul_lt_mul_of_pos_left hA.2 Real.pi_pos
      have hp := mul_pos Real.pi_pos hA.1
      constructor <;> linarith [Real.pi_pos])).mpr
  linarith [C.radius_lt]

/-- Every member of the union gets a representative in the SAME short
interval. The common direction is taken from the original face witness. -/
theorem common_arc {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (step : TwoSteps C)
    (f : VoronoiFace C.center) (s : ∀ i : Fin D.size, Sector C D i) :
    ∃ center : ℝ, ∀ i z, D.vertex i∈f.val → Sector.sees C D (s i) z →
      ∃ u : ℝ, boundaryPoint u=C.boundary.switch z ∧
        |u-center|<(AngularCaps.cap 3 : ℝ)/2 := by
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  let p := f.witness
  have h₀ : 0≤4*ρ := mul_nonneg (by norm_num) C.cover.1
  have h₁ : 4*ρ<1 := by linarith [C.radius_lt.trans radius_lt_quarter]
  have dist (i : Fin D.size) (z : Fin C.boundary.count) (hi : D.vertex i∈f.val)
      (seen : Sector.sees C D (s i) z) : sqDist (C.boundary.switch z) p ≤ (4*ρ)^2 := by
    have a := switch_to_shell C D hB full step (s i) seen
    have b := length_le_radius_of_sqDist_le C.cover.1 (f.witness_rod C.cover C.general_position.no_three hi)
    have t := length_vsub_triangle (C.boundary.switch z) (C.center (D.vertex i)) p
    rw [length_vsub_swap (C.center (D.vertex i)) p] at t
    have le : length (vsub (C.boundary.switch z) p)≤4*ρ := by linarith
    simpa only [sqDist,sqNorm,vsub,length_sq] using pow_le_pow_left₀ (length_nonneg _) le 2
  by_cases atLeast : ∃ i z, D.vertex i∈f.val ∧ Sector.sees C D (s i) z
  · obtain ⟨i,z,hi,hz⟩ := atLeast
    obtain ⟨pl,absle⟩ := radial_range h₀ h₁ (C.boundary.switch_unit _) (dist i z hi hz)
    obtain ⟨φ,_,phase⟩ := DiskRadialShadow.polar_turn pl
    refine ⟨φ,?_⟩
    intro j b hj hb
    let v := C.boundary.switch b
    have unit : sqNorm v=1 := C.boundary.switch_unit _
    have len : length v=1 := by simp [length,unit]
    have ht := UnitCircleFootprint.covered_turn h₀ h₁ pl absle unit (dist j b hj hb)
    have cap := (UnitCircleFootprint.physical h₀ h₁ pl absle).2
    change UnitCircleFootprint.share (4*ρ) p≤Real.arcsin (4*ρ)/Real.pi at cap
    let t := SignedAngle.turn p v
    refine ⟨φ+t,?_,?_⟩
    · have pp : p=PolarChordDistance.polarPoint (length p) (2*Real.pi*φ) := by
        simpa only [vsmul,boundaryPoint,PolarChordDistance.polarPoint] using phase
      have repr := SignedAngle.second_endpoint_phase (q:=v) pl pp
      rw [len] at repr
      have eqn : 2*Real.pi*(φ+t)=2*Real.pi*φ+SignedAngle.value p v := by
        dsimp only [t,SignedAngle.turn]
        field_simp [Real.pi_ne_zero]
      have zrep : boundaryPoint (φ+t)=PolarChordDistance.polarPoint 1 (2*Real.pi*(φ+t)) := by
        simp [boundaryPoint,PolarChordDistance.polarPoint]
      rw [zrep,eqn]
      exact repr.symm
    · rw [add_sub_cancel_left]
      have strict := sine_cap C
      change |t|≤UnitCircleFootprint.share (4*ρ) p/2 at ht
      linarith
  · exact ⟨0,fun i z hi hz => False.elim (atLeast ⟨i,z,hi,hz⟩)⟩

end
end DiskCovering.N25.B15.NineExterior.FaceWindow
