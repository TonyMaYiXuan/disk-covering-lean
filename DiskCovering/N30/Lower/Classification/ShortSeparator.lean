module

public import DiskCovering.N30.Lower.Classification.SwitchAngle
public import DiskCovering.N30.Lower.Classification.EightRimAngles
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortSeparator
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def path (i : Fin D.B) (k : ℕ) : Fin D.B := (finRotate D.B)^[k] i

def point (i : Fin D.B) (k : ℕ) : Point := D.center (D.boundary.owner (path D i k))

private theorem path_next (i : Fin D.B) (k : ℕ) :
    path D i (k+1) = D.boundary.next (path D i k) := by
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]
  exact Function.iterate_succ_apply' _ _ _

/-- A two-edge separator follows two actual Voronoi adjacencies through the given nonowner. -/
structure Bridge (a b : Fin D.B) where
  middle : Fin D.m
  inside : middle ∈ D.interiorSites
  left : VoronoiAdjacent D.center (D.boundary.owner a) middle
  right : VoronoiAdjacent D.center middle (D.boundary.owner b)

theorem endpoint_angle {a b : Fin D.B} (P : Bridge D a b) (hU : D.rho < upperRadius) :
    |DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b))| < 6/5 := by
  let x := D.center (D.boundary.owner a)
  let y := D.center (D.boundary.owner b)
  let p := D.center P.middle
  have dist {j k : Fin D.m} (h : VoronoiAdjacent D.center j k) :
      length (vsub (D.center j) (D.center k)) ≤ 2*D.rho := by
    obtain ⟨_,w,hj,hk⟩ := h
    exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (cell_distance_le D.covering hj) (cell_distance_le D.covering hk)
  have tr := length_vsub_triangle x p y
  have e₁ : length (vsub x p) ≤ 2*D.rho := dist P.left
  have e₂ : length (vsub p y) ≤ 2*D.rho := dist P.right
  have hcap := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  have ha : 1-D.rho ≤ length x := boundary_center_far D.covering (D.boundary.owner_boundary a)
  have hb : 1-D.rho ≤ length y := boundary_center_far D.covering (D.boundary.owner_boundary b)
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hcap
  have hc := DiskCovering.N30.Lower.Classification.EightRim.chord (p:=x) (q:=y) (by linarith)
  change |DiskCovering.Geometry.Basic.SignedAngle.value x y| < 6/5
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  by_contra! h
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ 3/5 by linarith [Real.pi_pos])
    (show DiskCovering.Geometry.Basic.VectorAngle.angle x y/2 ≤ Real.pi/2 by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc x y).2])
    (show 3/5 ≤ DiskCovering.Geometry.Basic.VectorAngle.angle x y/2 by linarith)
  have h₀ := Real.sin_gt_sub_cube (show 0 < (3/5 : ℝ) by norm_num)
  have cost := mul_le_mul (show 2*(1-0.21804) ≤ length x + length y by linarith)
    (h₀.le.trans hs) (by norm_num) (add_nonneg (length_nonneg x) (length_nonneg y))
  linarith only [tr,e₁,e₂,hcap,hc,cost]

/-- Any original outer arc of at most eleven edges closed by a genuine two-edge
separator takes its principal endpoint turn, even when its indices cross the seam. -/
theorem no_jump {i : Fin D.B} {k : ℕ} (hU : D.rho < upperRadius) (hsteps : k ≤ 11)
    (P : Bridge D i (path D i k)) :
    DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) k =
      DiskCovering.Geometry.Basic.SignedAngle.turn (point D i 0) (point D i k) := by
  let d := 2*Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  have hu := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hu
  apply DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (F:=(11/25)/d) (G:=(6/5)/d)
  · intro j _
    have h := boundary_center_far D.covering (D.boundary.owner_boundary (path D i j))
    change 0 < length (D.center (D.boundary.owner (path D i j)))
    linarith
  · intro j _
    simp only [point, path_next, DiskCovering.Geometry.Basic.SignedAngle.turn, abs_div]
    rw [abs_of_pos (show 0 < 2 * Real.pi from hd)]
    exact div_le_div_of_nonneg_right (switch_angle_budget_sharp D hU _).1 hd.le
  · have h := (endpoint_angle D P hU).le
    have e : point D i 0 = D.center (D.boundary.owner i) := rfl
    rw [DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div,abs_of_pos hd,e]
    exact div_le_div_of_nonneg_right h hd.le
  · have hk : (k : ℝ) ≤ 11 := by exact_mod_cast hsteps
    rw [←mul_div_assoc,←add_div,div_lt_one hd]
    dsimp [d]
    linarith [Real.pi_gt_d2]

theorem full_turn (i : Fin D.B) :
    DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) D.B = 1 := by
  let _ := i.neZero
  let w := fun j : Fin D.B => DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.boundary.owner j))
    (D.center (D.boundary.owner (D.boundary.next j)))
  have shift (j : Fin D.B) : path D i j.val = j+i := by
    apply Fin.ext
    rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Nat.add_comm i.val]
  have sum := Equiv.sum_comp (Equiv.addRight i) w
  calc
    _ = ∑ j : Fin D.B, w (path D i j.val) := by
      unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
      simp only [point,path_next]
      exact (Fin.sum_univ_eq_sum_range (fun j => w (path D i j)) D.B).symm
    _ = ∑ j : Fin D.B, w j := by
      simp_rw [shift]
      exact sum
    _ = 1 := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half

/-- At least twelve outer edges belong to one of the two arcs cut out by
these actual owners. In particular their shorter cyclic span is at most B−12. -/
theorem twelve_edges {i : Fin D.B} {a b : ℕ} (hs : a+b=D.B) (hU : D.rho < upperRadius)
    (P : Bridge D i (path D i a)) : 12≤a ∨ 12≤b := by
  classical
  by_contra! h
  have ha : a≤11 := by omega
  have hb : (b:ℝ)≤11 := by exact_mod_cast (show b≤11 by omega)
  let w := fun j : ℕ => DiskCovering.Geometry.Basic.SignedAngle.turn (point D i j) (point D i (j+1))
  let d := 2*Real.pi
  have hd : 0<d := by dsimp [d]; positivity
  have left : (∑ j∈Finset.range a, w j) ≤ (6/5)/d := by
    change DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) a ≤ _
    rw [no_jump D hU ha P]
    have z := (endpoint_angle D P hU).le
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans z) hd.le
  have right : (∑ j∈Finset.range b,w (a+j)) ≤ b*((11/25)/d) := by
    calc
      _ ≤ ∑ _j∈Finset.range b,(11/25)/d := by
        apply Finset.sum_le_sum
        intro j _
        dsimp only [w,point,DiskCovering.Geometry.Basic.SignedAngle.turn]
        rw [path_next]
        exact div_le_div_of_nonneg_right ((le_abs_self _).trans (switch_angle_budget_sharp D hU _).1) hd.le
      _ = _ := by simp
  have tot : (∑ j∈Finset.range (a+b), w j) = 1 := by
    rw [hs]
    exact full_turn D i
  rw [Finset.sum_range_add] at tot
  have upper : (1:ℝ) ≤ ((6/5)+(b:ℝ)*(11/25))/d := by
    rw [add_div,mul_div_assoc,←tot]
    exact add_le_add left right
  have bad := (le_div_iff₀ hd).mp upper
  dsimp [d] at bad
  linarith [Real.pi_gt_d2]

theorem short_span {i : Fin D.B} {s : ℕ} (hs : s≤D.B) (hU : D.rho < upperRadius)
    (P : Bridge D i (path D i s)) : min s (D.B-s) ≤ D.B-12 := by
  have h := twelve_edges D (b:=D.B-s) (by omega) hU P
  omega

end
end DiskCovering.N30.Lower.Classification.ShortSeparator
