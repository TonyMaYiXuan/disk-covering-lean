module

public import DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
public import DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
meta import DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
meta import DiskCovering.N30.Lower.Classification.TwoFanMultiplicity

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanFifteen
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanSupportAngles
open DiskCovering.N30.Lower.Classification.TwoFanMultiplicity DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry TwoFan.Prices.Radial
open scoped BigOperators
noncomputable section

def low (j : Fin 22) : ℚ := j.val/100
def halfBound (j : Fin 22) : ℚ := (93/100-(6/5)*((j.val+1:ℚ)/100))/2

private theorem intervals : ∀ j : Fin 22,
    0 ≤ halfBound j ∧ 1 ≤ (L+load (low j))*(halfBound j-(halfBound j)^3/6) := by native_decide

private theorem angle_weight {a : ℝ} (ha : 0≤a) (hc : a≤0.219806) :
    1 ≤ ((L:ℝ)+load a)*Real.sin ((0.93-1.2*a)/2) := by
  let k := ⌊100*a⌋₊
  have hklo : (k:ℝ)≤100*a := Nat.floor_le (by positivity)
  have hkhi : 100*a<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have h22 : (k:ℝ)<22 := by linarith
  let j : Fin 22 := ⟨k,by exact_mod_cast h22⟩
  let l : ℝ := (low j:ℝ)
  let v : ℝ := (halfBound j:ℝ)
  have hl : 0≤l ∧ l≤a := by
    dsimp [l,low,j]
    push_cast
    constructor
    · positivity
    · linarith only [hklo]
  have vh : v≤(0.93-1.2*a)/2 := by
    dsimp [v,halfBound,j]
    push_cast
    linarith only [hkhi]
  have hv : 0 ≤ v := by
    change 0 ≤ (halfBound j : ℝ)
    exact Rat.cast_nonneg.mpr (intervals j).1
  have hpay : 1≤((L:ℝ)+load l)*(v-v^3/6) := by
    dsimp only [l,v,load]
    exact_mod_cast (intervals j).2
  have lm : load l≤load a := by
    unfold load
    linarith only [pow_le_pow_left₀ hl.1 hl.2 2,pow_le_pow_left₀ hl.1 hl.2 4,
      pow_le_pow_left₀ hl.1 hl.2 6]
  have hpos : 0≤(L:ℝ)+load l := by
    have hL : 0≤(L:ℝ) := by norm_num [L,Q]
    unfold load
    positivity
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤v)
    (show (0.93-1.2*a)/2≤Real.pi/2 by linarith [Real.pi_gt_three]) vh
  have sn : 0≤Real.sin ((0.93-1.2*a)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  exact hpay.trans ((mul_le_mul_of_nonneg_left ((Real.sin_ge_sub_cube hv).trans hs) hpos).trans
    (mul_le_mul_of_nonneg_right (by linarith only [lm]) sn))

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {B : Finset (Fin D.m)}

theorem single_price (P : Data D.center B) (hU : D.rho<upperRadius) (i : Fin P.size) :
    turn P i≤0.93-1.2*(D.halfArc (owner D P i)) := by
  let a:=D.halfArc (owner D P i)
  let b:=(0.93-1.2*a)/2
  have ha : 0≤a := (D.halfArc_pos _).le
  have hc : a≤0.219806 := half_cap D hU _
  have hu : 0≤b ∧ b≤Real.pi/2 := by dsimp [b]; constructor <;> linarith [Real.pi_gt_three]
  have hp := angle_weight ha hc
  have hs : 0≤Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2,Real.pi_pos])
  have he := excess_lower D P hU i
  have scale : (Q:ℝ)*D.rho≤1 := (mul_le_mul_of_nonneg_left hU.le
    (by norm_num [Q] : 0≤(Q:ℝ))).trans_eq scale_identity
  have ht : (Q:ℝ)*D.rho≤((Q:ℝ)*length (carrier P i))*Real.sin b :=
    scale.trans (hp.trans (mul_le_mul_of_nonneg_right (by
      change load a≤(Q:ℝ)*length (carrier P i)-L at he
      linarith only [he]) hs))
  have ratio : D.rho/length (carrier P i)≤Real.sin b := by
    have hr : 0<length (carrier P i) := by linarith [carrier_radius D P i,D.rho_half]
    apply (div_le_iff₀ hr).2
    apply (mul_le_mul_iff_right₀ (by norm_num [Q] : 0<(Q:ℝ))).mp
    simpa only [mul_assoc,mul_comm (Real.sin b) (length (carrier P i))] using ht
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
  change turn P i≤0.93-1.2*a
  dsimp only [b] at hb
  linarith only [h,hb]

theorem nine_impossible (P : Data D.center B) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hB : D.B≤15) (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    False := by
  classical
  have grouped (o : Fin D.B) (ho : o∈owners P) :
      (∑ i∈edges P o,turn P i)≤0.50+0.43*((edges P o).card:ℝ)-1.2*D.halfArc o := by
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
      nlinarith only [h,sq_nonneg (D.halfArc o-0.22),hc]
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
  have outerR : (D.B:ℝ)≤15 := by exact_mod_cast hB
  linarith only [all,charge,upperR,outerR,Real.pi_gt_d4]

end
end DiskCovering.N30.Lower.Classification.TwoFanFifteen
