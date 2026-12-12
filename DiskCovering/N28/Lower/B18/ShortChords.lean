module

public import DiskCovering.N28.Lower.Classification.SupportCounts
public import DiskCovering.Geometry.Circle.CirclePairInnerPoint
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Rod.AngularWitness

@[expose] public section

namespace DiskCovering.N28.Lower.B18.ShortChords
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length length_nonneg length_sq sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Radial (sqDist_swap)
open Classification.ActualCentral Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.Basic.VectorAngle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section

theorem small_cone {x w : Point} {r L a : ℝ} (h0 : 0≤r) (hr : r<L) (hf : L≤length w)
    (hd : sqDist x w≤r^2) (ha : 0≤a) (ha' : a≤Real.pi/2) (hc : r≤L*Real.sin a) :
    |signedIncrement x w|≤a ∧ |signedIncrement w x|≤a := by
  have hfar := hr.trans_le hf
  have hw := h0.trans_lt hfar
  have hx := Geometry.Rod.AngularWitness.endpoint_length_pos h0 hfar hd
  have hz : 0≤r/length w := div_nonneg h0 hw.le
  have h1 : r/length w≤1 := (div_le_one hw).mpr hfar.le
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have hfa : Real.arcsin (r/length w)≤a := by
    apply (Real.arcsin_le_iff_le_sin ⟨by linarith,h1⟩ ⟨by linarith [Real.pi_pos],ha'⟩).mpr
    apply (div_le_iff₀ hw).mpr
    exact hc.trans ((mul_le_mul_of_nonneg_right hf hsin).trans_eq (mul_comm _ _))
  have hproj := Geometry.Rod.AngularWitness.rod_projection h0 hfar hd
  rw [gram x w] at hproj
  have hc' := le_of_mul_le_mul_left hproj (mul_pos hx hw)
  have ht : angle x w ≤ Real.arcsin (r/length w) := by
    have h := Real.arccos_le_arccos hc'
    rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
      Real.arccos_cos (Real.arcsin_nonneg.mpr hz) (by linarith [Real.arcsin_le_pi_div_two (r/length w),Real.pi_pos])] at h
    exact h
  rw [abs_signedIncrement hx hw,abs_signedIncrement hw hx,angle_symm w x]
  exact ⟨ht.trans hfa,ht.trans hfa⟩

theorem chord_angle {x y : Point} {L a : ℝ} (hL : 0<L) (hx : L≤length x) (hy : L≤length y)
    (hd : sqDist x y≤4*upperRadius^2) (ha : 0≤a) (ha' : 2*a≤Real.pi)
    (hc : upperRadius<L*Real.sin a) : |signedIncrement x y|≤2*a := by
  rw [abs_signedIncrement (hL.trans_le hx) (hL.trans_le hy)]
  by_contra! h
  obtain ⟨t,_,ht⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (hL.trans_le hx)
  have hy' := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=y) (hL.trans_le hx) ht
  have hcos : Real.cos (angle x y)=Real.cos ((t+Geometry.Basic.SignedAngle.value x y)-t) := by
    rw [←Geometry.Basic.SignedAngle.abs_value,Real.cos_abs]; ring_nf
  apply (not_lt_of_ge hd)
  apply Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum ht hy' hcos
    (by norm_num [upperRadius,upperRadiusQ]) hL.le (by linarith)
    (by linarith) ha' ⟨h.le,by linarith [(angle_mem_Icc x y).2]⟩
  rw [show 2*a/2=a by ring]
  linarith

theorem chord_margin : upperRadius < (1-2*upperRadius)*Real.sin (43/100) := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (by norm_num : 0≤(43/100:ℝ)))
    (show 0≤1-2*upperRadius by norm_num [upperRadius,upperRadiusQ])
  norm_num [upperRadius,upperRadiusQ] at h ⊢
  linarith only [h]

theorem endpoint_margin : 2*upperRadius ≤ (1-2*upperRadius)*Real.sin (99/100) := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (by norm_num : 0≤(99/100:ℝ)))
    (show 0≤1-2*upperRadius by norm_num [upperRadius,upperRadiusQ])
  norm_num [upperRadius,upperRadiusQ] at h ⊢
  linarith only [h]

private theorem midpoint_margin : upperRadius ≤ (1-3*upperRadius)*Real.sin (81/100) := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (by norm_num : 0≤(81/100:ℝ)))
    (show 0≤1-3*upperRadius by norm_num [upperRadius,upperRadiusQ])
  norm_num [upperRadius,upperRadiusQ] at h ⊢
  linarith only [h]

theorem add_in_disk {x y z b : Point} {r : ℝ} (hb : r^2<sqNorm b)
    (hx : sqDist x b≤r^2) (hy : sqDist y b≤r^2) (hz : sqDist z b≤r^2) :
    signedIncrement x y+signedIncrement y z=signedIncrement x z := by
  rw [signedIncrement_common_disk hb hx hy,signedIncrement_common_disk hb hy hz,signedIncrement_common_disk hb hx hz]
  ring

def phase (p : Point) : Real.Angle := (Complex.arg (pointComplex p):Real.Angle)
theorem coe_inc {p q : Point} (hp : 0<length p) (hq : 0<length q) :
    (signedIncrement p q : Real.Angle) = phase q-phase p :=
  Complex.arg_div_coe_angle (pointComplex_ne_zero_of_length_pos hq) (pointComplex_ne_zero_of_length_pos hp)

theorem outside {x : Point} (hx : upperRadius<length x) : upperRadius^2<sqNorm x := by
  rw [←length_sq]
  exact (sq_lt_sq₀ (by norm_num [upperRadius,upperRadiusQ]) (length_nonneg _)).mpr hx

def index {n : Nat} (h : n=9) (b : Fin 9) : Fin 9 ≃ Fin n :=
  (Equiv.addLeft b).trans (finCongr h.symm)

private theorem next_index {n : Nat} (h : n=9) (b j : Fin 9) :
    index h b (j+1)=finRotate n (index h b j) := by
  subst n
  change b+(j+1)=finRotate 9 (b+j)
  rw [←add_assoc]
  revert b j
  decide +kernel

structure Ring where
  s : Fin 9 → Point
  w : Fin 9 → Point
  shell : ∀ j, 1-3*upperRadius≤length (s j)
  far : ∀ j, 1-2*upperRadius≤length (w j)
  left : ∀ j,sqDist (s j) (w j)≤upperRadius^2
  right : ∀ j,sqDist (s (j+1)) (w j)≤upperRadius^2
  winding : (∑ j,signedIncrement (s j) (s (j+1)))=2*Real.pi

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

def original (A : Frame d σ C) (h9 : A.rim.size=9) (i : Fin 9)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) : Ring where
  s j := d (A.rim.vertex (index h9 i j))
  w j := (A.rim.outsideFace (index h9 i j)).witness
  shell j := shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem _)).2
  far j := by
    have hp := Classification.ActualCentral.witness_far A hn (index h9 i j)
    have h := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary (A.supportOwner (index h9 i j)))
    linarith
  left j := Classification.ActualCentral.leg A hn _ _ (by rw [A.rim.outside_vertices]; simp)
  right j := Classification.ActualCentral.leg A hn _ _ (by rw [next_index,A.rim.outside_vertices]; simp)
  winding := by
    let p := fun j => d (A.rim.vertex j)
    let g := fun j => Geometry.Basic.SignedAngle.turn (p j) (p (finRotate A.rim.size j))
    have he : (∑ j,g (index h9 i j))=1 := ((index h9 i).sum_comp g).trans (A.shell_turn_one hu)
    calc
      _ = ∑ j : Fin 9, (2*Real.pi)*g (index h9 i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [next_index,←signed_value_eq_increment (Classification.ActualCentral.shell_pos A hn _) (Classification.ActualCentral.shell_pos A hn _)]
        dsimp [g,p,Geometry.Basic.SignedAngle.turn]
        field_simp [Real.pi_ne_zero]
      _ = _ := by rw [←Finset.mul_sum,he,mul_one]

namespace Ring
variable (R : Ring)
private theorem s_pos (i : Fin 9) : 0<length (R.s i) :=
  lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell i)
private theorem w_pos (i : Fin 9) : 0<length (R.w i) :=
  lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.far i)

private theorem split_edge (j : Fin 9) : signedIncrement (R.s j) (R.w j)+
    signedIncrement (R.w j) (R.s (j+1))=signedIncrement (R.s j) (R.s (j+1)) :=
  add_in_disk (b:=R.w j) (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.far j)))
    (R.left j) (by simp [sqDist]; positivity) (R.right j)

private theorem edge_angle (j : Fin 9) :
    |signedIncrement (R.s j) (R.s (j+1))| ≤ 86/100 := by
  have one {x : Point} (h : sqDist x (R.w j)≤upperRadius^2) :=
    small_cone (by norm_num [upperRadius,upperRadiusQ]:0≤upperRadius)
      (by norm_num [upperRadius,upperRadiusQ]:upperRadius<1-2*upperRadius)
      (R.far j) h (by norm_num : 0≤(43/100:ℝ)) (by linarith [Real.pi_gt_three]) chord_margin.le
  rw [← R.split_edge j]
  exact (abs_add_le _ _).trans (by linarith [(one (R.left j)).1,(one (R.right j)).2])

private theorem join_at (j : Fin 9) : signedIncrement (R.w j) (R.s (j+1))+
    signedIncrement (R.s (j+1)) (R.w (j+1))=signedIncrement (R.w j) (R.w (j+1)) :=
  add_in_disk (b:=R.s (j+1)) (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _)))
    (by rw [sqDist_swap]; exact R.right j) (by simp [sqDist]; positivity) (by rw [sqDist_swap]; exact R.left _)

private theorem adjacent (j : Fin 9) : |signedIncrement (R.w j) (R.w (j+1))|≤86/100 := by
  have h := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (R.w j) (R.s (j+1))≤upperRadius^2 by rw [sqDist_swap]; exact R.right j)
    (show sqDist (R.w (j+1)) (R.s (j+1))≤upperRadius^2 by rw [sqDist_swap]; exact R.left _)
  exact (chord_angle (by norm_num [upperRadius,upperRadiusQ]) (R.far j) (R.far _) h
    (by norm_num) (by linarith [Real.pi_gt_three]) chord_margin).trans (by norm_num)

private theorem mid_angle {j : Fin 9} {m : Point} (h : sqDist m (R.s j)≤upperRadius^2) :
    |signedIncrement m (R.s j)|≤81/100 ∧ |signedIncrement (R.s j) m|≤81/100 :=
  small_cone (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ])
    (R.shell j) h (by norm_num) (by linarith [Real.pi_gt_three]) midpoint_margin

private theorem mid_pos {j : Fin 9} {m : Point} (h : sqDist m (R.s j)≤upperRadius^2) :
    0<length m := Geometry.Rod.AngularWitness.endpoint_length_pos (by norm_num [upperRadius,upperRadiusQ])
      (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell j)) h

private theorem end_angle {j : Fin 9} {m : Point} (h : sqDist m (R.w j)≤(2*upperRadius)^2) :
    |signedIncrement m (R.w j)|≤99/100 ∧ |signedIncrement (R.w j) m|≤99/100 :=
  small_cone (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ])
    (R.far j) h (by norm_num) (by linarith [Real.pi_gt_three]) endpoint_margin

private theorem expanded :
    signedIncrement (R.s 0) (R.s 1)+signedIncrement (R.s 1) (R.s 2)+
    signedIncrement (R.s 2) (R.s 3)+signedIncrement (R.s 3) (R.s 4)+
    signedIncrement (R.s 4) (R.s 5)+signedIncrement (R.s 5) (R.s 6)+
    signedIncrement (R.s 6) (R.s 7)+signedIncrement (R.s 7) (R.s 8)+
    signedIncrement (R.s 8) (R.s 0)=2*Real.pi := by
  have H := R.winding
  simp only [Fin.sum_univ_succ] at H
  change signedIncrement (R.s 0) (R.s 1)+(signedIncrement (R.s 1) (R.s 2)+(signedIncrement (R.s 2) (R.s 3)+(signedIncrement (R.s 3) (R.s 4)+(signedIncrement (R.s 4) (R.s 5)+(signedIncrement (R.s 5) (R.s 6)+(signedIncrement (R.s 6) (R.s 7)+(signedIncrement (R.s 7) (R.s 8)+(signedIncrement (R.s 8) (R.s 0)+0))))))))=2*Real.pi at H
  linarith only [H]

theorem no_four : 4*upperRadius^2 < sqDist (R.s 0) (R.s 4) := by
  by_contra! hd
  let m := Geometry.Circle.CirclePairInnerPoint.midpoint (R.s 0) (R.s 4)
  have h := Geometry.Circle.CirclePairInnerPoint.midpoint_distance (R.s 0) (R.s 4)
  have h0 : sqDist m (R.s 0)≤upperRadius^2 := by change sqDist (Geometry.Circle.CirclePairInnerPoint.midpoint _ _) _ ≤ _; linarith only [hd,h.1]
  have hk : sqDist m (R.s 4)≤upperRadius^2 := by change sqDist (Geometry.Circle.CirclePairInnerPoint.midpoint _ _) _ ≤ _; linarith only [hd,h.2]
  have posm := R.mid_pos h0
  have short_loop : signedIncrement (R.s 0) (R.s 1)+
      signedIncrement (R.s 1) (R.s 2)+
      signedIncrement (R.s 2) (R.s 3)+
      signedIncrement (R.s 3) (R.s 4)+
      signedIncrement (R.s 4) m+
      signedIncrement m (R.s 0)=0 := by
    apply angle_zero_of_abs_lt_two_pi
    · simp only [Real.Angle.coe_add]
      rw [coe_inc (R.s_pos 0) (R.s_pos 1)]
      rw [coe_inc (R.s_pos 1) (R.s_pos 2)]
      rw [coe_inc (R.s_pos 2) (R.s_pos 3)]
      rw [coe_inc (R.s_pos 3) (R.s_pos 4)]
      rw [coe_inc (R.s_pos 4) posm]
      rw [coe_inc posm (R.s_pos 0)]
      abel
    · rw [abs_lt]
      have b0 := abs_le.mp (show |signedIncrement (R.s 0) (R.s 1)| ≤ 86/100 from R.edge_angle 0)
      have b1 := abs_le.mp (show |signedIncrement (R.s 1) (R.s 2)| ≤ 86/100 from R.edge_angle 1)
      have b2 := abs_le.mp (show |signedIncrement (R.s 2) (R.s 3)| ≤ 86/100 from R.edge_angle 2)
      have b3 := abs_le.mp (show |signedIncrement (R.s 3) (R.s 4)| ≤ 86/100 from R.edge_angle 3)
      have b4 := abs_le.mp ((R.mid_angle hk).2)
      have b5 := abs_le.mp ((R.mid_angle h0).1)
      constructor <;> linarith only [Real.pi_gt_d2,b0.1,b0.2,b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,b4.1,b4.2,b5.1,b5.2]
  have other_loop : signedIncrement (R.s 4) (R.s 5)+
      signedIncrement (R.s 5) (R.s 6)+
      signedIncrement (R.s 6) (R.s 7)+
      signedIncrement (R.s 7) (R.s 8)+
      signedIncrement (R.s 8) (R.s 0)+
      signedIncrement (R.s 0) m+
      signedIncrement m (R.s 4)=0 := by
    apply angle_zero_of_abs_lt_two_pi
    · simp only [Real.Angle.coe_add]
      rw [coe_inc (R.s_pos 4) (R.s_pos 5)]
      rw [coe_inc (R.s_pos 5) (R.s_pos 6)]
      rw [coe_inc (R.s_pos 6) (R.s_pos 7)]
      rw [coe_inc (R.s_pos 7) (R.s_pos 8)]
      rw [coe_inc (R.s_pos 8) (R.s_pos 0)]
      rw [coe_inc (R.s_pos 0) posm]
      rw [coe_inc posm (R.s_pos 4)]
      abel
    · rw [abs_lt]
      have b0 := abs_le.mp (show |signedIncrement (R.s 4) (R.s 5)| ≤ 86/100 from R.edge_angle 4)
      have b1 := abs_le.mp (show |signedIncrement (R.s 5) (R.s 6)| ≤ 86/100 from R.edge_angle 5)
      have b2 := abs_le.mp (show |signedIncrement (R.s 6) (R.s 7)| ≤ 86/100 from R.edge_angle 6)
      have b3 := abs_le.mp (show |signedIncrement (R.s 7) (R.s 8)| ≤ 86/100 from R.edge_angle 7)
      have b4 := abs_le.mp (show |signedIncrement (R.s 8) (R.s 0)| ≤ 86/100 from R.edge_angle 8)
      have b5 := abs_le.mp ((R.mid_angle h0).2)
      have b6 := abs_le.mp ((R.mid_angle hk).1)
      constructor <;> linarith only [Real.pi_gt_d2,b0.1,b0.2,b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,b4.1,b4.2,b5.1,b5.2,b6.1,b6.2]
  have back0 : signedIncrement m (R.s 0) + signedIncrement (R.s 0) m=0 := by
    have both := add_in_disk (x:=m) (y:=R.s 0) (z:=m) (b:=R.s 0)
      (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _))) h0
      (by simp [sqDist]; positivity) h0
    simpa [signedIncrement,div_self (pointComplex_ne_zero_of_length_pos posm)] using both
  have backK : signedIncrement m (R.s 4) + signedIncrement (R.s 4) m=0 := by
    have both := add_in_disk (x:=m) (y:=R.s 4) (z:=m) (b:=R.s 4)
      (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _))) hk
      (by simp [sqDist]; positivity) hk
    simpa [signedIncrement,div_self (pointComplex_ne_zero_of_length_pos posm)] using both
  linarith only [R.expanded,short_loop,other_loop,back0,backK,Real.pi_pos]

theorem no_three : 4*upperRadius^2 < sqDist (R.s 0) (R.s 3) := by
  by_contra! hd
  let m := Geometry.Circle.CirclePairInnerPoint.midpoint (R.s 0) (R.s 3)
  have h := Geometry.Circle.CirclePairInnerPoint.midpoint_distance (R.s 0) (R.s 3)
  have h0 : sqDist m (R.s 0)≤upperRadius^2 := by change sqDist (Geometry.Circle.CirclePairInnerPoint.midpoint _ _) _ ≤ _; linarith only [hd,h.1]
  have hk : sqDist m (R.s 3)≤upperRadius^2 := by change sqDist (Geometry.Circle.CirclePairInnerPoint.midpoint _ _) _ ≤ _; linarith only [hd,h.2]
  have posm := R.mid_pos h0
  have short_loop : signedIncrement (R.s 0) (R.s 1)+
      signedIncrement (R.s 1) (R.s 2)+
      signedIncrement (R.s 2) (R.s 3)+
      signedIncrement (R.s 3) m+
      signedIncrement m (R.s 0)=0 := by
    apply angle_zero_of_abs_lt_two_pi
    · simp only [Real.Angle.coe_add]
      rw [coe_inc (R.s_pos 0) (R.s_pos 1)]
      rw [coe_inc (R.s_pos 1) (R.s_pos 2)]
      rw [coe_inc (R.s_pos 2) (R.s_pos 3)]
      rw [coe_inc (R.s_pos 3) posm]
      rw [coe_inc posm (R.s_pos 0)]
      abel
    · rw [abs_lt]
      have b0 := abs_le.mp (show |signedIncrement (R.s 0) (R.s 1)| ≤ 86/100 from R.edge_angle 0)
      have b1 := abs_le.mp (show |signedIncrement (R.s 1) (R.s 2)| ≤ 86/100 from R.edge_angle 1)
      have b2 := abs_le.mp (show |signedIncrement (R.s 2) (R.s 3)| ≤ 86/100 from R.edge_angle 2)
      have b3 := abs_le.mp ((R.mid_angle hk).2)
      have b4 := abs_le.mp ((R.mid_angle h0).1)
      constructor <;> linarith only [Real.pi_gt_d2,b0.1,b0.2,b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,b4.1,b4.2]
  have l := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hk (show sqDist (R.w 3) (R.s 3)≤upperRadius^2 by rw [sqDist_swap]; exact R.left 3)
  have r := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h0 (show sqDist (R.w 8) (R.s 0)≤upperRadius^2 by rw [sqDist_swap]; exact R.right 8)
  have at_left := R.end_angle (j:=3) (m:=m) (by nlinarith only [l])
  have at_right := R.end_angle (j:=8) (m:=m) (by nlinarith only [r])
  have other_loop : signedIncrement m (R.w 3)+
      signedIncrement (R.w 3) (R.w 4)+
      signedIncrement (R.w 4) (R.w 5)+
      signedIncrement (R.w 5) (R.w 6)+
      signedIncrement (R.w 6) (R.w 7)+
      signedIncrement (R.w 7) (R.w 8)+
      signedIncrement (R.w 8) m=0 := by
    apply angle_zero_of_abs_lt_two_pi
    · simp only [Real.Angle.coe_add]
      rw [coe_inc posm (R.w_pos 3)]
      rw [coe_inc (R.w_pos 3) (R.w_pos 4)]
      rw [coe_inc (R.w_pos 4) (R.w_pos 5)]
      rw [coe_inc (R.w_pos 5) (R.w_pos 6)]
      rw [coe_inc (R.w_pos 6) (R.w_pos 7)]
      rw [coe_inc (R.w_pos 7) (R.w_pos 8)]
      rw [coe_inc (R.w_pos 8) posm]
      abel
    · rw [abs_lt]
      have b0 := abs_le.mp (at_left.1)
      have b1 := abs_le.mp (show |signedIncrement (R.w 3) (R.w 4)| ≤ 86/100 from R.adjacent 3)
      have b2 := abs_le.mp (show |signedIncrement (R.w 4) (R.w 5)| ≤ 86/100 from R.adjacent 4)
      have b3 := abs_le.mp (show |signedIncrement (R.w 5) (R.w 6)| ≤ 86/100 from R.adjacent 5)
      have b4 := abs_le.mp (show |signedIncrement (R.w 6) (R.w 7)| ≤ 86/100 from R.adjacent 6)
      have b5 := abs_le.mp (show |signedIncrement (R.w 7) (R.w 8)| ≤ 86/100 from R.adjacent 7)
      have b6 := abs_le.mp (at_right.2)
      constructor <;> linarith only [Real.pi_gt_d2,b0.1,b0.2,b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,b4.1,b4.2,b5.1,b5.2,b6.1,b6.2]
  have first : signedIncrement m (R.s 3)+signedIncrement (R.s 3) (R.w 3)=signedIncrement m (R.w 3) :=
    add_in_disk (b:=R.s 3) (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _)))
      hk (by simp [sqDist]; positivity) (by rw [sqDist_swap]; exact R.left 3)
  have last : signedIncrement (R.w 8) (R.s 0)+signedIncrement (R.s 0) m=signedIncrement (R.w 8) m :=
    add_in_disk (b:=R.s 0) (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _)))
      (by rw [sqDist_swap]; exact R.right 8) (by simp [sqDist]; positivity) h0
  have back0 : signedIncrement m (R.s 0) + signedIncrement (R.s 0) m=0 := by
    have both := add_in_disk (x:=m) (y:=R.s 0) (z:=m) (b:=R.s 0)
      (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _))) h0
      (by simp [sqDist]; positivity) h0
    simpa [signedIncrement,div_self (pointComplex_ne_zero_of_length_pos posm)] using both
  have backK : signedIncrement m (R.s 3) + signedIncrement (R.s 3) m=0 := by
    have both := add_in_disk (x:=m) (y:=R.s 3) (z:=m) (b:=R.s 3)
      (outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (R.shell _))) hk
      (by simp [sqDist]; positivity) hk
    simpa [signedIncrement,div_self (pointComplex_ne_zero_of_length_pos posm)] using both
  linarith! only [R.expanded,short_loop,other_loop,back0,backK,Real.pi_pos,R.split_edge 3,R.split_edge 4,R.split_edge 5,R.split_edge 6,R.split_edge 7,R.split_edge 8,R.join_at 3,R.join_at 4,R.join_at 5,R.join_at 6,R.join_at 7,first,last]

end Ring

/-- The genuine nine-shell rim contains no original graph edge spanning three
or four cyclic steps. The proof moves each of six arcs through its outside
face witness in disks missing the origin. -/
theorem actual (A : Frame d σ C) (h9 : A.rim.size=9) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (i : Fin 9) (j : Fin 9) (hj : j=3 ∨ j=4) :
    ¬ VoronoiAdjacent d (A.rim.vertex (index h9 i 0)) (A.rim.vertex (index h9 i j)) := by
  rintro ⟨_,y,hl,hr⟩
  have h := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (d (A.rim.vertex (index h9 i 0))) y≤upperRadius^2 by
      rw [sqDist_swap]; exact cell_distance_le hn.covering hl)
    (show sqDist (d (A.rim.vertex (index h9 i j))) y≤upperRadius^2 by
      rw [sqDist_swap]; exact cell_distance_le hn.covering hr)
  rcases hj with rfl|rfl
  · exact (not_lt_of_ge h) (Ring.no_three (original A h9 i hu hn))
  · exact (not_lt_of_ge h) (Ring.no_four (original A h9 i hu hn))

end
end DiskCovering.N28.Lower.B18.ShortChords
