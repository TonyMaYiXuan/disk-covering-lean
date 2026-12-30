module

public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile
public import DiskCovering.N23.Lower.Geometry.EarCurvature
public import DiskCovering.N23.Lower.Classification.BoundaryWindows

@[expose] public section

/-! Continuous radial bounds for a complete original three-fan cluster.
The radius here is 3 U; its differentiations use only a positive square
root and do not invoke the old 17 r^2 condition. All numerical bounds
below are elementary uniform inequalities, not sampled derivative gates.
-/
namespace DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
open Root (U U_pos gapCap upperRadiusQ)

open Energy.SupportCapacity
noncomputable section

def upper : ℝ := Real.arcsin (3*U)/Real.pi
def domain : Set ℝ := Set.Icc (1/4 : ℝ) upper
def arc (δ : ℝ) : ℝ := (δ-2*(gapCap : ℝ))/2
def B (δ : ℝ) : ℝ := DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.radialLower (3*U) δ/U
def BFirst (δ : ℝ) : ℝ :=
  Real.pi*Real.sin (Real.pi*δ)*B δ/radialRoot (3*U) δ
def BSecond (δ : ℝ) : ℝ := 3*radialSecond (3*U) δ
def eta : ℝ := 23/100
def epsilon : ℝ := 207/2500
def factor (δ : ℝ) : ℝ := 1-eta*(B δ-epsilon)

theorem triple_radius_bounds : 0<3*U ∧ 3*U<1 := by
  norm_num [U,upperRadiusQ]

theorem upper_lt : upper<27/100 := by
  unfold upper
  apply (div_lt_iff₀ Real.pi_pos).mpr
  rw [mul_comm (27/100 : ℝ) Real.pi]
  apply (Real.arcsin_lt_iff_lt_sin
    (show 3*U∈Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [triple_radius_bounds.1,triple_radius_bounds.2])
    (show Real.pi*(27/100)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> nlinarith [Real.pi_pos])).mpr
  have h := DiskCovering.N23.Lower.Classification.six_rod_window_sine
  convert h using 1; ring_nf

theorem angle_bounds {δ : ℝ} (hδ : δ∈domain) :
    Real.pi/4≤Real.pi*δ ∧ Real.pi*δ≤Real.arcsin (3*U) ∧
      Real.pi*δ<Real.pi/2 ∧ Real.pi*δ≤Real.pi/3 := by
  have hδ0 : 1/4≤δ := hδ.1
  have hδ1 : δ≤upper := hδ.2
  have hhi : Real.pi*δ≤Real.arcsin (3*U) := by
    have h := (le_div_iff₀ Real.pi_pos).mp hδ1
    simpa only [mul_comm] using h
  have hhalf := hhi.trans_lt
    (Real.arcsin_lt_pi_div_two.mpr triple_radius_bounds.2)
  have hδsmall : δ<27/100 := hδ1.trans_lt upper_lt
  exact ⟨by nlinarith [Real.pi_pos],hhi,hhalf,by nlinarith [Real.pi_pos]⟩

theorem cluster_trig_bounds {δ : ℝ} (hδ : δ∈domain) :
    2/3≤Real.sin (Real.pi*δ) ∧ 1/2≤Real.cos (Real.pi*δ) ∧
      Real.cos (Real.pi*δ)≤3/4 ∧ 1/2≤(Real.sin (Real.pi*δ))^2 := by
  obtain ⟨hlo,_,hhalf,hthird⟩ := angle_bounds hδ
  have hs0 : 0≤Real.sin (Real.pi*δ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi/4) hhalf.le hlo
  rw [Real.sin_pi_div_four] at hs
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos] : 0≤Real.pi*δ)
    (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) hthird
  rw [Real.cos_pi_div_three] at hc
  have hc' := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0≤Real.pi/4) (by linarith [Real.pi_pos]) hlo
  rw [Real.cos_pi_div_four] at hc'
  have hsqrt := Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num)
  have hsqrt0 := Real.sqrt_nonneg (2 : ℝ)
  refine ⟨?_,hc,?_,?_⟩ <;> nlinarith only [hs,hs0,hc',hsqrt,hsqrt0]

theorem cluster_root_bounds {δ : ℝ} (hδ : δ∈domain) :
    0≤radialRoot (3*U) δ ∧
      (radialRoot (3*U) δ)^2=(3*U)^2-(Real.sin (Real.pi*δ))^2 ∧
      (radialRoot (3*U) δ)^2≤1/16 := by
  have hang := angle_bounds hδ
  have htrig := cluster_trig_bounds hδ
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos,hang.1] : -(Real.pi/2)≤Real.pi*δ)
    (Real.arcsin_le_pi_div_two (3*U)) hang.2.1
  rw [Real.sin_arcsin (by linarith [triple_radius_bounds.1])
    triple_radius_bounds.2.le] at hs
  have hrad : 0≤(3*U)^2-(Real.sin (Real.pi*δ))^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hs)
      (show 0≤3*U+Real.sin (Real.pi*δ) by
        linarith only [htrig.1,triple_radius_bounds.1])
    nlinarith only [hm]
  have he : (radialRoot (3*U) δ)^2=
      (3*U)^2-(Real.sin (Real.pi*δ))^2 := Real.sq_sqrt hrad
  have hr : (3*U)^2≤9/16 := by norm_num [U,upperRadiusQ]
  exact ⟨Real.sqrt_nonneg _,he,by linarith only [he,hr,htrig.2.2.2]⟩

theorem cluster_radicand_pos {δ : ℝ}
    (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    0<(3*U)^2-(Real.sin (Real.pi*δ))^2 := by
  have hangle : Real.pi*δ<Real.arcsin (3*U) := by
    have h := (lt_div_iff₀ Real.pi_pos).mp hδ.2
    simpa only [mul_comm] using h
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by nlinarith [Real.pi_pos,hδ.1] : -(Real.pi/2)≤Real.pi*δ)
    (Real.arcsin_le_pi_div_two (3*U)) hangle
  rw [Real.sin_arcsin (by linarith [triple_radius_bounds.1])
    triple_radius_bounds.2.le] at hs
  have hs0 := (cluster_trig_bounds ⟨hδ.1.le,hδ.2.le⟩).1
  have hm := mul_pos (sub_pos.mpr hs)
    (show 0<3*U+Real.sin (Real.pi*δ) by linarith [triple_radius_bounds.1])
  nlinarith only [hm]

theorem B_eq_radial (δ : ℝ) : B δ=3*radialT (3*U) δ := by
  unfold B DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.radialLower radialT outerRadius radialRoot
  field_simp [U_pos.ne']

theorem BFirst_eq_radial (δ : ℝ) : BFirst δ=3*radialFirst (3*U) δ := by
  rw [BFirst,B_eq_radial]
  unfold radialFirst
  ring

theorem BSecond_formula (δ : ℝ) : BSecond δ=
    Real.pi^2*B δ*(Real.cos (Real.pi*δ)*(3*U)^2+
      (Real.sin (Real.pi*δ))^2*radialRoot (3*U) δ)/(radialRoot (3*U) δ)^3 := by
  rw [B_eq_radial]
  unfold BSecond radialSecond
  ring

theorem B_bounds {δ : ℝ} (hδ : δ∈domain) : 0<B δ ∧ B δ≤4 := by
  obtain ⟨hq0,hq2,_⟩ := cluster_root_bounds hδ
  obtain ⟨_,hc0,hc1,_⟩ := cluster_trig_bounds hδ
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi*δ)
  have hr : (3*U)^2<1 := by norm_num [U,upperRadiusQ]
  have hqcos : radialRoot (3*U) δ<Real.cos (Real.pi*δ) := by
    nlinarith only [hq0,hq2,hc0,hcircle,hr]
  have hU : (3/4 : ℝ)≤4*U := by norm_num [U,upperRadiusQ]
  constructor
  · exact div_pos (sub_pos.mpr hqcos) U_pos
  · apply (div_le_iff₀ U_pos).mpr
    change Real.cos (Real.pi*δ)-radialRoot (3*U) δ≤4*U
    linarith only [hc1,hq0,hU]

theorem BFirst_nonneg {δ : ℝ} (hδ : δ∈domain) : 0≤BFirst δ := by
  have hs := (cluster_trig_bounds hδ).1
  have hb := (B_bounds hδ).1
  unfold BFirst
  exact div_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem hasDerivAt_B {δ : ℝ} (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    HasDerivAt B (BFirst δ) δ := by
  have h := (Energy.SupportCapacity.hasDerivAt_radialT
    triple_radius_bounds.1.ne' (cluster_radicand_pos hδ)).const_mul 3
  simpa only [←B_eq_radial,←BFirst_eq_radial] using h

theorem hasDerivAt_BFirst {δ : ℝ} (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    HasDerivAt BFirst (BSecond δ) δ := by
  have h := (Energy.SupportCapacity.hasDerivAt_radialFirst
    triple_radius_bounds.1.ne' (cluster_radicand_pos hδ)).const_mul 3
  simpa only [←BFirst_eq_radial,BSecond] using h

/-- A lower bound for logarithmic radial growth on the whole open
cluster interval. The square-root singular endpoint is not differentiated. -/
theorem BSecond_ge_sixteen_BFirst {δ : ℝ}
    (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) : 16*BFirst δ≤BSecond δ := by
  let s := Real.sin (Real.pi*δ)
  let c := Real.cos (Real.pi*δ)
  let q := radialRoot (3*U) δ
  have hclosed : δ∈domain := ⟨hδ.1.le,hδ.2.le⟩
  obtain ⟨hs,hc,_,_⟩ := cluster_trig_bounds hclosed
  obtain ⟨hq0,hq2,hqsmall⟩ := cluster_root_bounds hclosed
  have hq : 0<q := Real.sqrt_pos.mpr (cluster_radicand_pos hδ)
  have hb : 0<B δ := (B_bounds hclosed).1
  have hs0 : 0≤s := by dsimp [s];linarith only [hs]
  have hc0 : 0≤c := by dsimp [c];linarith only [hc]
  have hsc : (1/3 : ℝ)≤s*c := by
    have h := mul_le_mul hs hc (by norm_num : (0 : ℝ)≤1/2)
      (by linarith only [hs] : 0≤Real.sin (Real.pi*δ))
    norm_num only at h
    exact h
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_nonneg hs0 hc0)
  have hcross : 16*q^2≤Real.pi*s*c := by
    change q^2≤1/16 at hqsmall
    nlinarith only [hsc,hpi,hqsmall]
  have hcross' := mul_le_mul_of_nonneg_right hcross hs0
  have hrel : q^2=(3*U)^2-s^2 := hq2
  have hrel' := congrArg (fun x : ℝ=>Real.pi*c*x) hrel
  have hadd : 0≤Real.pi*(c*q^2+s^2*q) :=
    mul_nonneg Real.pi_pos.le
      (add_nonneg (mul_nonneg hc0 (sq_nonneg q))
        (mul_nonneg (sq_nonneg s) hq.le))
  have hbase : 16*s*q^2≤Real.pi*(c*(3*U)^2+s^2*q) := by
    nlinarith only [hcross',hrel',hadd]
  rw [BSecond_formula]
  apply (le_div_iff₀ (pow_pos hq 3)).mpr
  have hleft : 16*BFirst δ*q^3=16*Real.pi*s*B δ*q^2 := by
    dsimp only [BFirst,s,q]
    field_simp [show radialRoot (3*U) δ≠0 from hq.ne']
  change 16*BFirst δ*q^3≤Real.pi^2*B δ*(c*(3*U)^2+s^2*q)
  rw [hleft]
  have h := mul_le_mul_of_nonneg_left hbase (mul_nonneg Real.pi_pos.le hb.le)
  nlinarith only [h]

theorem arc_bounds {δ : ℝ} (hδ : δ∈domain) : 0<arc δ ∧ arc δ≤11/200 := by
  have hlo := hδ.1
  have hhi := hδ.2.trans_lt upper_lt
  dsimp only [arc]
  norm_num [gapCap] at *
  constructor <;> linarith only [hlo,hhi]

theorem small_arc_sine {a : ℝ} (ha : a∈Set.Icc (0 : ℝ) (11/200)) :
    0≤Real.sin (Real.pi*a) ∧ Real.sin (Real.pi*a)<7/40 := by
  have hφ0 : 0≤Real.pi*a := mul_nonneg Real.pi_pos.le ha.1
  have hφ1 : Real.pi*a≤Real.pi*(11/200) := mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le
  have hπ : Real.pi<22/7 := by linarith [Real.pi_lt_d20]
  have hφ : Real.pi*a<7/40 := by nlinarith only [hφ1,hπ]
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ0
    (by nlinarith [Real.pi_pos,ha.2]),
    ((le_abs_self _).trans ((Real.abs_sin_le_abs : |Real.sin (Real.pi * a)| ≤ |Real.pi * a|).trans_eq
      (abs_of_nonneg hφ0))).trans_lt hφ⟩

theorem arc_mem {δ : ℝ} (hδ : δ∈domain) : arc δ∈Set.Ico 0 (maxArc U) := by
  have ha := arc_bounds hδ
  have hs := small_arc_sine ⟨ha.1.le,ha.2⟩
  refine ⟨ha.1.le,?_⟩
  by_contra hn
  have hangle : Real.arcsin U≤Real.pi*arc δ := by
    have h := (div_le_iff₀ Real.pi_pos).mp (le_of_not_gt hn)
    simpa only [mul_comm] using h
  have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin U)
    (by nlinarith [Real.pi_pos,ha.2] : Real.pi*arc δ≤Real.pi/2) hangle
  rw [Real.sin_arcsin (by norm_num [U,upperRadiusQ])
    (by norm_num [U,upperRadiusQ])] at hmono
  have hU : (7/40 : ℝ)<U := by norm_num [U,upperRadiusQ]
  linarith only [hs.2,hmono,hU]

theorem t_nonneg {δ : ℝ} (hδ : δ∈domain) : 0≤factor δ := by
  have hB := (B_bounds hδ).2
  dsimp only [factor,eta,epsilon]
  linarith only [hB]

theorem continuous_B : Continuous B := by
  fun_prop [B,DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.radialLower]

theorem continuous_arc : Continuous arc := by fun_prop [arc]

theorem hasDerivAt_arc (δ : ℝ) : HasDerivAt arc (1/2) δ := by
  simpa only [arc,one_div,id_eq] using!
    (((hasDerivAt_id δ).sub_const (2*(gapCap : ℝ))).div_const 2)

end
end DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
