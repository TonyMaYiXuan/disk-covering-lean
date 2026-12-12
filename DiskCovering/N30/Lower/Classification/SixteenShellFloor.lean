module

public import DiskCovering.N30.Lower.Classification.TwoFanFifteen
meta import DiskCovering.N30.Lower.Classification.TwoFanFifteen

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.SixteenShellFloor
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanSupportAngles DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
open scoped BigOperators
noncomputable section

def lower (j : Fin 440) : ℚ := j.val/2000
def upper (j : Fin 440) : ℚ := (j.val+1:ℚ)/2000
def sine (v : ℚ) := v-v^3/6

def accepted (j : Fin 440) : Bool :=
  let l:=lower j
  let u:=upper j
  let b:=sine ((0.9399-1.36*u)/2)
  let s:=sine l
  let x:=(1-u^2/2-upperRadiusQ)*b-upperRadiusQ
  decide (0≤s ∧ 0<b ∧ 0≤x ∧ b^2*(upperRadiusQ^2-s^2)≤x^2)

private theorem prices : ∀ j,accepted j=true := by native_decide

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {B : Finset (Fin D.m)}

theorem single_price (P : Data D.center B) (hU : D.rho<upperRadius) (i : Fin P.size) :
    turn P i≤0.9399-1.36*D.halfArc (owner D P i) := by
  let o:=owner D P i
  let a:=D.halfArc o
  let b:ℝ:=(0.9399-1.36*a)/2
  have ha : 0≤a := (D.halfArc_pos o).le
  have hc : a≤0.219806 := half_cap D hU o
  have hu : 0≤b ∧ b≤Real.pi/2 := by dsimp [b]; constructor <;> linarith [Real.pi_gt_three]
  let k:=⌊2000*a⌋₊
  have hk₁ : (k:ℝ)≤2000*a := Nat.floor_le (by positivity)
  have hk₂ : 2000*a<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have small : (k:ℝ)<440 := by linarith
  let j:Fin 440:=⟨k,by exact_mod_cast small⟩
  let l:=lower j
  let u:=upper j
  let v:ℚ:=(0.9399-1.36*u)/2
  let b₀:=sine v
  let s:=sine l
  let x:ℚ:=(1-u^2/2-upperRadiusQ)*b₀-upperRadiusQ
  have checked : decide (0≤s ∧ 0<b₀ ∧ 0≤x ∧ b₀^2*(upperRadiusQ^2-s^2)≤x^2)=true := prices j
  obtain ⟨hs,hb₀,hx,square⟩:=of_decide_eq_true checked
  have lb : (l:ℝ)≤a := by dsimp [l,lower,j]; push_cast; linarith only [hk₁]
  have ub : a≤(u:ℝ) := by dsimp [u,upper,j]; push_cast; linarith only [hk₂]
  have l0 : 0≤(l:ℝ) := by dsimp [l,lower]; positivity
  have uu : (u : ℝ) ≤ 0.22 := by
    dsimp [u, upper]
    push_cast
    have hj : (j.val : ℝ) ≤ 439 := by
      exact_mod_cast (show j.val ≤ 439 by omega)
    linarith only [hj]
  have ve : (v:ℝ)=(0.9399-1.36*(u:ℝ))/2 := by dsimp [v]; push_cast; ring
  have v0 : 0≤(v:ℝ) := by rw [ve]; linarith
  have vb : (v:ℝ)≤b := by rw [ve]; dsimp [b]; linarith
  have sBound : (s:ℝ)≤Real.sin a := by
    dsimp [s,sine]; push_cast
    apply (Real.sin_ge_sub_cube l0).trans
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) lb
  have bBound : (b₀:ℝ)≤Real.sin b := by
    dsimp [b₀,sine]; push_cast
    exact (Real.sin_ge_sub_cube v0).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.2 vb)
  have cBound : 1-(u:ℝ)^2/2≤Real.cos a := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=a),pow_le_pow_left₀ ha ub 2]
  have hv := (D.halfArc_sine_le o).trans hU.le
  have hh : 0≤upperRadius^2-(Real.sin a)^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ ((Rat.cast_nonneg.mpr hs).trans sBound) hv 2)
  let z:=Real.sqrt (upperRadius^2-(Real.sin a)^2)
  have z2 : z^2=upperRadius^2-(Real.sin a)^2 := Real.sq_sqrt hh
  have H : (b₀:ℝ)^2*(upperRadius^2-(s:ℝ)^2)≤(x:ℝ)^2 := by
    change (b₀:ℝ)^2*((upperRadiusQ:ℝ)^2-(s:ℝ)^2)≤_; exact_mod_cast square
  have K : (b₀:ℝ)*z≤(x:ℝ) := by
    apply (sq_le_sq₀ (mul_nonneg (Rat.cast_pos.mpr hb₀).le (Real.sqrt_nonneg _)) (Rat.cast_nonneg.mpr hx)).mp
    rw [mul_pow,z2]
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hs) sBound 2) _) (sq_nonneg _)) H
  have xx : (x:ℝ)=(1-(u:ℝ)^2/2-upperRadius)*(b₀:ℝ)-upperRadius := by
    dsimp [x,upperRadius]; push_cast; ring
  have hp:=outer_root D hU o
  have pos : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have base:= (div_le_div_iff_of_pos_right pos).mp hp
  have rho : 1-(u:ℝ)^2/2-z-upperRadius≤length (carrier P i) := by
    change Real.cos a-z≤_ at base
    linarith only [base,hU,cBound,witness_radial D P i]
  have rprice : D.rho≤(b₀:ℝ)*length (carrier P i) := by
    rw [xx] at K
    linarith only [K,hU,mul_le_mul_of_nonneg_left rho (Rat.cast_pos.mpr hb₀).le]
  have ratio : D.rho/length (carrier P i)≤Real.sin b := by
    apply (div_le_iff₀ (show 0<length (carrier P i) by linarith [carrier_radius D P i,D.rho_half])).mpr
    exact rprice.trans (mul_le_mul_of_nonneg_right bBound (length_nonneg _))
  have b_strict : b < Real.pi / 2 := by
    dsimp only [b]
    linarith only [ha, Real.pi_gt_three]
  have hb := (Real.arcsin_le_iff_le_sin' (y:=b)
    ⟨by linarith only [hu.1, Real.pi_pos], b_strict⟩).mpr ratio
  have far : D.rho<length (carrier P i) := by
    have hsmall : upperRadius<1/3 := by norm_num [upperRadius,upperRadiusQ]
    linarith only [hU,hsmall,carrier_radius D P i]
  have rods := carrier_rods D P i
  have ang := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle D.radius_nonneg far
    (by rw [sqDist_swap]; exact rods.1) (by rw [sqDist_swap]; exact rods.2.1)
  have h := (le_abs_self (turn P i)).trans ((DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _).le.trans ang)
  change turn P i≤0.9399-1.36*a
  dsimp only [b] at hb
  linarith only [h,hb]

theorem nine_impossible (P : Data D.center B) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hB : D.B≤16) (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    False := by
  classical
  have grouped (o : Fin D.B) (ho : o∈owners P) :
      (∑ i∈edges P o,turn P i)≤0.4928+0.4471*((edges P o).card:ℝ)-1.36*D.halfArc o := by
    obtain ⟨i,e⟩ | ⟨i,e⟩ := group P hk hU hw o ho
    · have hi : owner D P i=o := (Finset.mem_filter.mp (show i∈edges P o by rw [e]; simp)).2
      have h:=single_price P hU i
      rw [hi] at h
      rw [e,Finset.sum_singleton,Finset.card_singleton]
      norm_num
      linarith only [h]
    · have hi : owner D P i=o := (Finset.mem_filter.mp (show i∈edges P o by rw [e]; simp)).2
      have hj : owner D P (finRotate P.size i)=o :=
        (Finset.mem_filter.mp (show finRotate P.size i∈edges P o by rw [e]; simp)).2
      have eq := (owner_id D P i).symm.trans
        ((congrArg D.boundary.owner (hi.trans hj.symm)).trans (owner_id D P _))
      have h := DiskCovering.N30.Lower.Classification.TwoFanSupportAngles.double P hU i eq
      rw [hi] at h
      have hn : i≠finRotate P.size i := fun h => P.consecutive_ne D.normalizedCover i (congrArg P.vertex h)
      rw [e,Finset.sum_pair hn,Finset.card_pair hn]
      norm_num at h ⊢
      have hc:=half_cap D hU o
      have ha:=(D.halfArc_pos o).le
      have aux:=mul_nonneg (show 0≤0.22-D.halfArc o by linarith) (show 0≤1.36-2*(0.22+D.halfArc o) by linarith)
      nlinarith only [h,aux]
  have maps : ∀ i∈(Finset.univ:Finset (Fin P.size)), owner D P i∈owners P :=
    fun i hi => Finset.mem_image_of_mem _ hi
  have cnt : (∑ o∈owners P,(edges P o).card)=9 := by
    have fibers := (Finset.card_eq_sum_card_image (owner D P) Finset.univ).symm
    change (∑ o ∈ owners P, (edges P o).card) = (Finset.univ : Finset (Fin P.size)).card at fibers
    simpa only [Finset.card_univ, Fintype.card_fin, hk] using fibers
  have cntR : (∑ o∈owners P,((edges P o).card:ℝ))=9 := by exact_mod_cast cnt
  have full : (∑ o ∈ owners P, ∑ i ∈ edges P o, turn P i) = 2 * Real.pi :=
    (Finset.sum_fiberwise_of_maps_to maps (turn P)).trans (total P hU hw)
  have all := Finset.sum_le_sum (s:=owners P) grouped
  rw [full] at all
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,cntR] at all
  have charge := budget D hU (owners P)
  have upper : (owners P).card≤9 := Finset.card_image_le.trans (by simp [hk])
  have upperR : ((owners P).card:ℝ)≤9 := by exact_mod_cast upper
  have outerR : (D.B:ℝ)≤16 := by exact_mod_cast hB
  linarith only [all,charge,upperR,outerR,Real.pi_gt_d4]

end
end DiskCovering.N30.Lower.Classification.SixteenShellFloor
