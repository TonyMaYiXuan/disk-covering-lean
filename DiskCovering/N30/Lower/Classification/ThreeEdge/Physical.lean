module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Area
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Area
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.ShortSeparator hiding Bridge no_jump short_span endpoint_angle
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Chain (a b : Fin D.B) where
  p : Fin D.m
  s : Fin D.m
  left : VoronoiAdjacent D.center (D.boundary.owner a) p
  middle : VoronoiAdjacent D.center p s
  right : VoronoiAdjacent D.center s (D.boundary.owner b)

theorem price {i j : Fin D.B} (P : Chain D i j) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner j)
    let x:=length (vsub b a)
    let K:=cutArea a (D.center P.p) (D.center P.s) b
    (2*D.rho≤x → 16*K^2≤(x+2*D.rho)^3*(6*D.rho-x)) ∧ K^2≤27*D.rho^4 :=
  envelope D.radius_nonneg (DiskCovering.N30.Lower.Classification.ShortCaps.rod D P.left) (DiskCovering.N30.Lower.Classification.ShortCaps.rod D P.middle) (DiskCovering.N30.Lower.Classification.ShortCaps.rod D P.right)

theorem endpoint_angle {i j : Fin D.B} (P : Chain D i j) (hU : D.rho<upperRadius) :
    |DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner i)) (D.center (D.boundary.owner j))|<2 := by
  let x:=D.center (D.boundary.owner i)
  let y:=D.center (D.boundary.owner j)
  have dist {a b : Fin D.m} (h : VoronoiAdjacent D.center a b) :
      length (vsub (D.center a) (D.center b))≤2*D.rho:=by
    obtain ⟨_,w,ha,hb⟩:=h
    exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (cell_distance_le D.covering ha) (cell_distance_le D.covering hb)
  have t:=length_vsub_triangle x (D.center P.p) y
  have v:=length_vsub_triangle (D.center P.p) (D.center P.s) y
  have u : length (vsub x y)≤6*D.rho:=by linarith only [t,v,dist P.left,dist P.middle,dist P.right]
  have r:=DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at r
  have lo : 1-D.rho≤length x:=boundary_center_far D.covering (D.boundary.owner_boundary i)
  have hi : 1-D.rho≤length y:=boundary_center_far D.covering (D.boundary.owner_boundary j)
  have chord:=DiskCovering.N30.Lower.Classification.EightRim.chord (p:=x) (q:=y) (by linarith)
  change |DiskCovering.Geometry.Basic.SignedAngle.value x y|<2
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  by_contra! h
  have sin1 : (0.84:ℝ)≤Real.sin 1:=by
    exact_mod_cast (Exact.Interval.RationalTrig.sinRadianBounds_sound 1 0.84 0.85 (by native_decide)).1
  have sinθ:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤1 by linarith [Real.pi_pos])
    (show DiskCovering.Geometry.Basic.VectorAngle.angle x y/2≤Real.pi/2 by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc x y).2])
    (show 1≤DiskCovering.Geometry.Basic.VectorAngle.angle x y/2 by linarith only [h])
  have cost:=mul_le_mul (show 2*(1-0.21804)≤length x+length y by linarith only [lo,hi,r])
    (sin1.trans sinθ) (by norm_num) (add_nonneg (length_nonneg x) (length_nonneg y))
  linarith only [cost,u,r,chord]

theorem no_jump {i : Fin D.B} {k : ℕ} (hU : D.rho < upperRadius) (hsteps : k ≤ 9)
    (P : Chain D i (path D i k)) :
    DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) k =
      DiskCovering.Geometry.Basic.SignedAngle.turn (point D i 0) (point D i k) := by
  let d := 2*Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  have hu := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hu
  apply DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (F:=(11/25)/d) (G:=2/d)
  · intro j _
    have h := boundary_center_far D.covering (D.boundary.owner_boundary (path D i j))
    change 0 < length (D.center (D.boundary.owner (path D i j)))
    linarith
  · intro j _
    simp only [point,DiskCovering.N30.Lower.Classification.ShortCaps.path_step,DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div]
    change _ / |d| ≤ _
    rw [abs_of_pos hd]
    exact div_le_div_of_nonneg_right (switch_angle_budget_sharp D hU _).1 hd.le
  · have h := (endpoint_angle D P hU).le
    have e : point D i 0 = D.center (D.boundary.owner i) := rfl
    rw [DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div,abs_of_pos hd,e]
    exact div_le_div_of_nonneg_right h hd.le
  · have hk : (k : ℝ) ≤ 9 := by exact_mod_cast hsteps
    rw [←mul_div_assoc,←add_div,div_lt_one hd]
    dsimp [d]
    linarith [Real.pi_gt_d2]

theorem ten_edges {i : Fin D.B} {a b : ℕ} (hs : a+b=D.B) (hU : D.rho < upperRadius)
    (P : Chain D i (path D i a)) : 10≤a ∨ 10≤b := by
  classical
  by_contra! h
  have ha : a≤9 := by omega
  have hb : (b:ℝ)≤9 := by exact_mod_cast (show b≤9 by omega)
  let w := fun j : ℕ => DiskCovering.Geometry.Basic.SignedAngle.turn (point D i j) (point D i (j+1))
  let d := 2*Real.pi
  have hd : 0<d := by dsimp [d]; positivity
  have left : (∑ j∈Finset.range a, w j) ≤ (2)/d := by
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
        rw [DiskCovering.N30.Lower.Classification.ShortCaps.path_step]
        exact div_le_div_of_nonneg_right ((le_abs_self _).trans (switch_angle_budget_sharp D hU _).1) hd.le
      _ = _ := by simp
  have tot : (∑ j∈Finset.range (a+b), w j) = 1 := by
    rw [hs]
    exact full_turn D i
  rw [Finset.sum_range_add] at tot
  have upper : (1:ℝ) ≤ ((2)+(b:ℝ)*(11/25))/d := by
    rw [add_div,mul_div_assoc,←tot]
    exact add_le_add left right
  have bad := (le_div_iff₀ hd).mp upper
  dsimp [d] at bad
  linarith [Real.pi_gt_d2]

theorem short_span {i : Fin D.B} {s : ℕ} (hs : s≤D.B) (hU : D.rho < upperRadius)
    (P : Chain D i (path D i s)) : min s (D.B-s) ≤ D.B-10 := by
  have h := ten_edges D (b:=D.B-s) (by omega) hU P
  omega

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
