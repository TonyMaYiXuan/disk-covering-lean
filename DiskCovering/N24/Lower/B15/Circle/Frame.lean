module

public import DiskCovering.N24.Lower.B15.Circle.Physical

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (length vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
open scoped BigOperators Classical
noncomputable section

def phases (a : ℝ) (g : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![a,a+g 0,a+g 0+g 1,a+g 0+g 1+g 2,a+g 0+g 1+g 2+g 3,a+g 0+g 1+g 2+g 3+g 4,a+g 0+g 1+g 2+g 3+g 4+g 5,a+g 0+g 1+g 2+g 3+g 4+g 5+g 6]

/-- The phase at each original shell label is lifted from the first label
using its real principal signed edge angles. -/
theorem lift_anchors (S : Fin 8 → Point) (hp : ∀ i,0<length (S i))
    (g : Fin 8 → ℝ) (hg : ∀ i,g i=value (S i) (S (finRotate 8 i))) :
    ∃ a, ∀ i,S i=polarPoint (length (S i)) (phases a g i) := by
  obtain ⟨φ,_,hφ⟩ := DiskCovering.Geometry.Radial.DiskRadialShadow.polar_turn (hp 0)
  let a := 2*Real.pi*φ
  have h0 : S 0=polarPoint (length (S 0)) (phases a g 0) := by
    simpa only [a,phases,polarPoint,boundaryPoint,vsmul,Matrix.cons_val_zero] using hφ
  have h1 : S 1=polarPoint (length (S 1)) (phases a g 1) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 0)) (hp 0) h0
    rw [← hg] at hv
    exact hv
  have h2 : S 2=polarPoint (length (S 2)) (phases a g 2) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 1)) (hp 1) h1
    rw [← hg] at hv
    exact hv
  have h3 : S 3=polarPoint (length (S 3)) (phases a g 3) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 2)) (hp 2) h2
    rw [← hg] at hv
    exact hv
  have h4 : S 4=polarPoint (length (S 4)) (phases a g 4) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 3)) (hp 3) h3
    rw [← hg] at hv
    exact hv
  have h5 : S 5=polarPoint (length (S 5)) (phases a g 5) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 4)) (hp 4) h4
    rw [← hg] at hv
    exact hv
  have h6 : S 6=polarPoint (length (S 6)) (phases a g 6) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 5)) (hp 5) h5
    rw [← hg] at hv
    exact hv
  have h7 : S 7=polarPoint (length (S 7)) (phases a g 7) := by
    have hv := second_endpoint_phase (q:=S (finRotate 8 6)) (hp 6) h6
    rw [← hg] at hv
    exact hv
  exact ⟨a,fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7⟩

theorem perm_site (a : Action) : Function.Injective (sitePort a) := by
  intro i j hij
  have h:=congrArg Fin.val hij
  apply Fin.ext
  by_cases dir : a.val<8 <;> simp [sitePort,dir] at h <;> omega

theorem perm_gap (a : Action) : Function.Injective (gapPort a) := by
  intro i j h
  by_cases dir : a.val<8
  · simp only [gapPort,edgePort,ite_eq_left dir] at h
    exact perm_site a h
  · simp only [gapPort,edgePort,ite_eq_right dir] at h
    exact (finRotate 8).injective ((finRotate 8).injective (perm_site a h))

theorem edge_steps (a : Action) (i : Port) :
    if a.val<8 then edgePort a (finRotate 8 i)=finRotate 8 (edgePort a i)
    else edgePort a i=finRotate 8 (edgePort a (finRotate 8 i)) := by
  by_cases dir : a.val<8
  · simpa only [edgePort,ite_eq_left dir] using forward_step a dir i
  · simpa only [edgePort,ite_eq_right dir] using backward_step a dir (finRotate 8 i)

structure Frame (z : V → Point) where
  x : Port → ℝ
  nonneg : ∀ i,0≤x i
  total : ∑ i,x i=1
  base : ℝ
  forwards : Bool
  polar : ∀ j,z (anchor j)=polarPoint 1 (phases base
    (fun k => (if forwards then 1 else -1)*(2*Real.pi*(4/25-(7/25)*x k))) j)

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
variable (H : ActualLayer D C) (L : Labels D C) (a : Action)

theorem angular_frame (hu : D.rho≤comparisonRadius) (F : Port → VoronoiFace D.center) :
    Nonempty (Frame (position D C H L a F)) := by
  let W := fun i : Fin C.rim.size => DiskCovering.N24.Lower.B15.Radial.witness D C.rim i
  let edge := fun i => Fin.cast H.shells.symm (edgePort a i)
  let e : Port ≃ Fin C.rim.size :=
    (Equiv.ofBijective (gapPort a) (Finite.injective_iff_bijective.mp (perm_gap a))).trans (finCongr H.shells.symm)
  obtain ⟨coords,hn,hs,he⟩:=H.eight_coords
  let x := fun i => coords (e i)
  let dir := decide (a.val<8)
  let g := fun i => (if dir then (1:ℝ) else -1)*(2*Real.pi*(4/25-(7/25)*x i))
  have pos (i : Fin C.rim.size) : D.rho<length (W i) := by
    have := (DiskCovering.N24.Lower.B15.Radial.lengths D C.rim i).1
    have := comparison_lt_quarter
    change D.rho<length (DiskCovering.N24.Lower.B15.Radial.witness D C.rim i)
    linarith
  have rev (j : Fin C.rim.size) :
      turn (W (finRotate C.rim.size j)) (W j) = -DiskCovering.N24.Lower.B15.Radial.gap D C.rim j := by
    apply turn_antisymm_of_common_witness (w:=DiskCovering.N24.Lower.B15.Radial.shell D C.rim (finRotate C.rim.size j))
      D.radius_nonneg (pos _) (pos _)
    · rw [sqDist_swap]; exact (DiskCovering.N24.Lower.B15.Radial.outside_rods D C.rim _).1
    · rw [sqDist_swap]; exact (DiskCovering.N24.Lower.B15.Radial.outside_rods D C.rim j).2.1
  have step (j : Port) : g j=value (W (edge j)) (W (edge (finRotate 8 j))) := by
    have h:=edge_steps a j
    have raw : 2*Real.pi*turn (W (edge j)) (W (edge (finRotate 8 j))) =
        value (W (edge j)) (W (edge (finRotate 8 j))) := by
      unfold turn
      field_simp [Real.pi_ne_zero]
    rw [←raw]
    by_cases fwd : a.val<8
    · simp only [ite_eq_left fwd] at h
      have ce : edge (finRotate 8 j)=finRotate C.rim.size (edge j) := by
        dsimp [edge]; rw [h,transport_step D C H.shells]
      have same : e j=edge j := by simp [e,edge,gapPort,fwd]
      rw [ce]
      change g j=2*Real.pi*DiskCovering.N24.Lower.B15.Radial.gap D C.rim (edge j)
      simp [g,dir,fwd,x,he,same]
    · simp only [ite_eq_right fwd] at h
      have ce : edge j=finRotate C.rim.size (edge (finRotate 8 j)) := by
        dsimp [edge]; rw [h,transport_step D C H.shells]
      have same : e j=edge (finRotate 8 j) := by simp [e,edge,gapPort,fwd]
      rw [ce,rev]
      simp [g,dir,fwd,x,he,same]
      ring
  obtain ⟨b,hh⟩:=lift_anchors (fun i=>W (edge i)) (fun i=>D.radius_nonneg.trans_lt (pos _)) g step
  refine ⟨⟨x,(fun i=>hn _),(Equiv.sum_comp e coords).trans hs,b,dir,?_⟩⟩
  intro j
  rw [position_anchor]
  exact DiskCovering.N24.Lower.B15.Radial.project_witness D C.rim hu _ _ (hh j)

end
end DiskCovering.N24.Lower.B15.Circle
