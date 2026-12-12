module

public import DiskCovering.N26.Lower.Classification.ShellCounts
public import DiskCovering.N26.Lower.Exact.Kernels.TurnPrice
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.ShellTurns
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross dot dot_comm dot_self length length_sq sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.AngularHolonomy Geometry.Basic.VectorAngle
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def site (i : Fin C.cycle.length) : Point := D.center (C.cycle.vertex i)
def witness (i : Fin C.cycle.length) : Point := (C.support i).outside.witness
def share (i : Fin C.cycle.length) : ℝ := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) (C.support i).owner
def first (i : Fin C.cycle.length) : ℝ := Geometry.Basic.SignedAngle.turn (site C i) (witness C i)
def second (i : Fin C.cycle.length) : ℝ := Geometry.Basic.SignedAngle.turn (witness C i)
  (site C (finRotate C.cycle.length i))

private theorem rods (i : Fin C.cycle.length) :
    sqDist (witness C i) (site C i) ≤ workingUpper^2 ∧
    sqDist (witness C i) (site C (finRotate C.cycle.length i)) ≤ workingUpper^2 := by
  let cov := Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le
  constructor <;> apply cell_distance_le cov <;>
    apply (C.support i).outside.witness_mem D.normalizedCover.no_three_collinear <;>
    rw [(C.support i).outside_eq] <;> simp

theorem radial_lower (i : Fin C.cycle.length) :
    workingUpper*(radialT workingUpper (share C i)-1) ≤ length (witness C i) := by
  let cov := Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le
  apply boundary_face_witness_radial D.boundary cov workingUpper_pos D.normalizedCover.no_three_collinear
    (C.support i).owner (C.support i).outside
  rw [(C.support i).outside_eq]
  simp

theorem physical (i : Fin C.cycle.length) : share C i ∈ physicalDomain workingUpper :=
  (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
    (Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le) _

private theorem scaled (i : Fin C.cycle.length) : 3 < radialT workingUpper (share C i) :=
  (radial_bounds workingUpper_pos (by norm_num [workingUpper]) (physical C i)).2.2.2.2

private theorem far (i : Fin C.cycle.length) : workingUpper < length (witness C i) := by
  apply lt_of_lt_of_le _ (radial_lower C i)
  nlinarith only [workingUpper_pos,mul_pos workingUpper_pos (sub_pos.mpr (scaled C i))]

theorem adds (i : Fin C.cycle.length) : first C i + second C i =
    Geometry.Basic.SignedAngle.turn (site C i) (site C (finRotate C.cycle.length i)) := by
  let w := witness C i
  have positive {p : Point} (h : sqDist w p ≤ workingUpper^2) : 0 < dot w p := by
    have swap : sqDist p w = sqDist w p := by dsimp [sqDist]; ring
    rw [dot_comm]
    exact Geometry.Basic.SignedAngle.dot_pos_of_common_disk workingUpper_pos.le (far C i) (swap.symm ▸ h)
  have ww : 0 < dot w w := by
    rw [dot_self, ←length_sq]
    exact sq_pos_of_pos (workingUpper_pos.trans (far C i))
  exact Geometry.Basic.SignedAngle.turn_add_of_halfPlane (positive (rods C i).1) ww (positive (rods C i).2)

theorem winding :
    1 ≤ ∑ i, (first C i + second C i) := by
  have hthird : D.rho < 1/3 := D.rho_lt.trans (by norm_num [workingUpper])
  have hz : length (0,0) < 1-3*D.rho := by
    simpa only [length,sqNorm,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_zero] using
      (show 0 < 1-3*D.rho by linarith)
  have heq (i : Fin C.cycle.length) :
      Geometry.Basic.SignedAngle.value (site C i) (site C (finRotate C.cycle.length i)) =
      signedAngle (site C i) (site C (finRotate C.cycle.length i)) := by
    let p := site C i
    let q := site C (finRotate C.cycle.length i)
    rcases lt_trichotomy (cross p q) 0 with hn | he | hp
    · change Geometry.Basic.SignedAngle.value p q = signedAngle p q
      unfold Geometry.Basic.SignedAngle.value signedAngle
      rw [ite_eq_right (not_le_of_gt hn),ite_eq_right (not_lt_of_ge hn.le),ite_eq_left hn]
    · have hh := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz i (by simpa [site,p,q,vsub] using he)
      change Geometry.Basic.SignedAngle.value p q=signedAngle p q
      simp [Geometry.Basic.SignedAngle.value,signedAngle,he,show angle p q=0 by simpa [site,p,q,vsub] using hh]
    · change Geometry.Basic.SignedAngle.value p q=signedAngle p q
      simp [Geometry.Basic.SignedAngle.value,signedAngle,hp,hp.le]
  simp_rw [adds,Geometry.Basic.SignedAngle.turn,heq]
  rw [←Finset.sum_div]
  exact (le_div_iff₀ (by positivity)).2 (by
    simpa only [one_mul,site] using C.origin_angular_lower_explicit_of_third hthird)

theorem abs_bounds (i : Fin C.cycle.length) :
    |first C i| ≤ F workingUpper (share C i)/2 ∧
    |second C i| ≤ F workingUpper (share C i)/2 := by
  let w := witness C i
  let T := radialT workingUpper (share C i)
  have ht : 3<T := scaled C i
  have hu := workingUpper_pos
  have den : 0<workingUpper*(T-1) := mul_pos hu (by linarith)
  have ratio : workingUpper/length w ≤ 1/(T-1) := by
    calc
      _ ≤ workingUpper/(workingUpper*(T-1)) := div_le_div_of_nonneg_left hu.le den (radial_lower C i)
      _ = _ := by field_simp [hu.ne',show T-1≠0 by linarith]
  have bound (p : Point) (h : sqDist w p ≤ workingUpper^2) :
      angle w p/(2*Real.pi) ≤ F workingUpper (share C i)/2 := by
    have hpw : sqDist p w ≤ workingUpper^2 := by
      convert h using 1
      dsimp [sqDist]
      ring
    have ha := (Energy.Analytic.RadialEndpointCapacity.rod_angle_cap hu.le (far C i) hpw).trans
      (Real.arcsin_le_arcsin ratio)
    have hF : F workingUpper (share C i) = Real.arcsin (1/(T-1))/Real.pi := by
      norm_num [F,basicCapacity,profile,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,T]
    rw [hF,div_div]
    rw [mul_comm Real.pi]
    exact div_le_div_of_nonneg_right ha (by positivity)
  unfold first second
  rw [Geometry.Basic.SignedAngle.abs_turn,Geometry.Basic.SignedAngle.abs_turn,angle_symm (site C i)]
  exact ⟨bound _ (rods C i).1,bound _ (rods C i).2⟩

/-- Every signed half-step of the sixteen-coordinate price program receives
all eight original affine upper lines, on the same actual responsibility arc. -/
theorem priced_halves (i : Fin C.cycle.length) (k : Fin 8) :
    2*|first C i|+((Classification.SupportTangents.linesF k).price:ℝ)*share C i ≤
      ((Classification.SupportTangents.linesF k).intercept:ℝ) ∧
    2*|second C i|+((Classification.SupportTangents.linesF k).price:ℝ)*share C i ≤
      ((Classification.SupportTangents.linesF k).intercept:ℝ) := by
  have h := (Classification.SupportTangents.physical_lines k (physical C i)).1
  constructor <;> linarith [(abs_bounds C i).1,(abs_bounds C i).2]

end
end DiskCovering.N26.Lower.Residual.ShellTurns
