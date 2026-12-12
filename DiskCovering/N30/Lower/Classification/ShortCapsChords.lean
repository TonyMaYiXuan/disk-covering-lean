module

public import DiskCovering.N30.Lower.Classification.ShortCapsLeaves

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem outer_gap (hU : D.rho<upperRadius) (i : Fin D.B) :
    |edgeTurn D i|≤0.43964 := by
  obtain ⟨hco,_,_,hgeo,_⟩ := switch_angle_budget_sharp D hU i
  let g := edgeTurn D i
  let v := Real.sqrt (length (D.center (D.boundary.owner i))*length (D.center (D.boundary.owner (D.boundary.next i))))
  change |g|≤11/25 at hco
  change v^2+1-upperRadius^2≤2*v*Real.cos (g/2) at hgeo
  change |g|≤0.43964
  by_contra! hg
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ 0.21982 by linarith [Real.pi_pos])
    (show |g|/2≤Real.pi/2 by linarith [Real.pi_gt_three])
    (show 0.21982≤|g|/2 by linarith)
  have ha := Real.sin_gt_sub_cube (show 0<(0.21982:ℝ) by norm_num)
  have hnum : upperRadius<(0.21982:ℝ)-0.21982^3/6 := by norm_num [upperRadius,upperRadiusQ]
  have hpos := hnum.trans (ha.trans_le hsin)
  have hρ : 0≤upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hc : Real.cos (|g|/2)=Real.cos (g/2) := by
    simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using Real.cos_abs (g/2)
  have hsc := Real.sin_sq_add_cos_sq (|g|/2)
  rw [hc] at hsc
  nlinarith only [hgeo,hsc,sq_nonneg (v-Real.cos (g/2)),
    mul_pos (sub_pos.mpr hpos) (show 0<Real.sin (|g|/2)+upperRadius by linarith)]

theorem outer_chord_gap {i j : Fin D.B} (hU : D.rho<upperRadius)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    |DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner i)) (D.center (D.boundary.owner j))| < 0.5654 := by
  let a := D.center (D.boundary.owner i)
  let b := D.center (D.boundary.owner j)
  have ha : 1-D.rho≤length a := boundary_center_far D.covering (D.boundary.owner_boundary i)
  have hb : 1-D.rho≤length b := boundary_center_far D.covering (D.boundary.owner_boundary j)
  obtain ⟨_,w,hi,hj⟩ := hadj
  have hed : length (vsub a b)≤2*D.rho :=
    Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (cell_distance_le D.covering hi) (cell_distance_le D.covering hj)
  have hnum : 2*upperRadius<2*(1-upperRadius)*((0.2827:ℝ)-0.2827^3/6) := by
    norm_num [upperRadius,upperRadiusQ]
  have hu₀ : upperRadius<1 := by norm_num [upperRadius,upperRadiusQ]
  have hh := DiskCovering.N30.Lower.Classification.EightRim.chord (p:=a) (q:=b) (by linarith)
  change |DiskCovering.Geometry.Basic.SignedAngle.value a b|<0.5654
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  by_contra! hgap
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤0.2827 by linarith [Real.pi_pos])
    (show DiskCovering.Geometry.Basic.VectorAngle.angle a b/2≤Real.pi/2 by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc a b).2])
    (show 0.2827≤DiskCovering.Geometry.Basic.VectorAngle.angle a b/2 by linarith)
  have h := mul_le_mul (show 2*(1-upperRadius)≤length a+length b by linarith)
    ((Real.sin_gt_sub_cube (show 0<(0.2827:ℝ) by norm_num)).le.trans hsin) (by norm_num)
    (add_nonneg (length_nonneg a) (length_nonneg b))
  linarith only [h,hh,hed,hnum,hU]

/-- A genuine owner chord leaves at least fourteen exterior steps on one side. For
sixteen owners its shorter span is at most two, so every diagonal cuts off an
original three-owner face. -/
theorem chord_span {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B) (hU : D.rho<upperRadius)
    (he : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) :
    14≤k ∨ 14≤l := by
  by_contra! h
  let d := 2*Real.pi
  have hd : 0<d := by dsimp [d]; positivity
  let w := fun j=>DiskCovering.Geometry.Basic.SignedAngle.turn (point D i j) (point D i (j+1))
  have hb (j : ℕ) : |w j|≤0.43964/d := by
    simp only [w,point,path_step,DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div,
      abs_of_pos (show 0<2*Real.pi from hd)]
    exact div_le_div_of_nonneg_right (outer_gap D hU _) hd.le
  have hgap := (outer_chord_gap D hU he).le
  have h₀ : point D i 0 = D.center (D.boundary.owner i) := rfl
  have hend : |DiskCovering.Geometry.Basic.SignedAngle.turn (point D i 0) (point D i k)|≤0.5654/d := by
    rw [DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div,abs_of_pos hd,h₀]
    exact div_le_div_of_nonneg_right hgap hd.le
  have hk : (k:ℝ)≤13 := by exact_mod_cast (show k≤13 by omega)
  have hl : (l:ℝ)≤13 := by exact_mod_cast (show l≤13 by omega)
  have h₁ : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) k=DiskCovering.Geometry.Basic.SignedAngle.turn (point D i 0) (point D i k) := by
    apply DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (F:=0.43964/d) (G:=0.5654/d)
    · intro j _
      have hr := boundary_center_far D.covering (D.boundary.owner_boundary (path D i j))
      have hu : upperRadius<1 := by norm_num [upperRadius,upperRadiusQ]
      change 0<length (D.center (D.boundary.owner (path D i j)))
      linarith
    · exact fun j _=>hb j
    · exact hend
    · rw [←mul_div_assoc,←add_div,div_lt_one hd]
      dsimp [d]; linarith [Real.pi_gt_d6]
  have first : (∑ j∈Finset.range k,w j)≤0.5654/d := by
    change DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) k≤_
    rw [h₁]
    exact (le_abs_self _).trans hend
  have last : (∑ j∈Finset.range l,w (k+j)) ≤ l*(0.43964/d) := by
    calc
      _ ≤ ∑ _j∈Finset.range l,0.43964/d := Finset.sum_le_sum (fun j _=>(le_abs_self _).trans (hb (k+j)))
      _ = _ := by simp
  have H : (∑ j∈Finset.range (k+l), w j)=1 := by rw [ht]; exact full_turn D i
  rw [Finset.sum_range_add] at H
  have upper : (1:ℝ)≤(0.5654+(l:ℝ)*0.43964)/d := by
    rw [add_div,mul_div_assoc,←H]
    exact add_le_add first last
  have bad := (le_div_iff₀ hd).mp upper
  dsimp [d] at bad
  linarith only [bad,hl,Real.pi_gt_d6]

/-- The forward distance is computed on the original cyclic labels, across the seam. -/
def delta (i j : Fin D.B) : ℕ := (j-i).val

theorem path_delta (i j : Fin D.B) : path D i (delta D i j)=j := by
  let _ := i.neZero
  have shift (s : Fin D.B) : path D i s.val=s+i := by
    apply Fin.ext
    rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Nat.add_comm i.val]
  exact (shift (j-i)).trans (sub_add_cancel j i)

theorem owner_steps_sixteen {i j : Fin D.B} (h16 : D.B=16) (hU : D.rho<upperRadius)
    (he : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    delta D i j=1 ∨ delta D i j=2 ∨ delta D i j=14 ∨ delta D i j=15 := by
  have H := path_delta D i j
  have hneq : delta D i j≠0 := by
    intro hz; rw [hz] at H
    exact he.1 (congrArg D.boundary.owner H)
  have hlt : delta D i j<D.B := (j-i).isLt
  have h := chord_span D (i:=i) (k:=delta D i j) (l:=D.B-delta D i j) (by omega) hU (H.symm ▸ he)
  omega

/-- The skipped intermediate owner is the actual third label on a span-two diagonal. -/
theorem two_step_ear {i : Fin D.B}
    (he : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 2))) :
    ∃ f : D.Face, f.val={D.boundary.owner i,D.boundary.owner (path D i 1),D.boundary.owner (path D i 2)} := by
  have hcount : 2 ≤ D.boundary.count :=
    (by decide : 2 ≤ 7).trans (D.boundary.seven_le_count D.normalizedCover D.rho_half)
  have h₁ := (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent D.boundary) hcount i
  have h₂ := (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent D.boundary) hcount (path D i 1)
  have e₁ : D.boundary.next i=path D i 1 := (path_step D i 0).symm
  rw [e₁] at h₁
  rw [←path_step] at h₂
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points h₁ h₂ he.symm

end
end DiskCovering.N30.Lower.Classification.ShortCaps
