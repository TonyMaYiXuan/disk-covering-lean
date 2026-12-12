module

public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! An analytic lower bound retaining the genuine zero-arc radial pole.
The main radial variable is the existing T(U,a); no new radius or root
chain is introduced. The ratio is used only on the open physical arc
interval. Every estimate is on the full interval, without subdivision.

The positive 2T/mass-gap term pays its linear contribution 13u/10.
This is needed: the separate term 1/(2(T+A+2)) is NOT bounded below
by 1/16 on the whole physical interval. We use its valid bound 1/18.
-/
namespace DiskCovering.N23.Lower.Geometry.RadialRatioPoleLower
open Root (U U_pos upperRadiusQ)
open Energy.SupportCapacity
noncomputable section

theorem radial_zero : radialT U 0=1/U-1 := by
  have hroot : radialRoot U 0=U := by
    simp [radialRoot, Real.sqrt_sq_eq_abs, abs_of_pos U_pos]
  unfold radialT outerRadius
  rw [hroot]
  simp only [mul_zero,Real.cos_zero]
  field_simp [U_pos.ne']

theorem ratio_decomposition {A T k : ℝ} (hT : 0<T)
    (hk : k∈Set.Ioo (0 : ℝ) 1)
    (hleft : 0<T-A) (hright : 0<A+2-T)
    (hplus : 0<T+A) (hmass : T^2+2*T*k=A*(A+2)) :
    radialRatio T k=1/T+2*T/(A*(A+2)-T^2)+
      1/(2*(T-A))+1/(2*(T+A+2))-
      1/(2*(A+2-T))+1/(2*(T+A)) := by
  have hk0 : 0<k:=hk.1
  have hkm : 0<1-k:=sub_pos.mpr hk.2
  have hkp : 0<1+k:=by linarith only [hk.1]
  have hk2 : 0<1-k^2 := by
    nlinarith only [mul_pos hkm hkp]
  have hd : A*(A+2)-T^2=2*T*k:=by nlinarith only [hmass]
  have hd0 : 0<A*(A+2)-T^2:=by rw [hd];positivity
  have hplus2 : 0<T+A+2:=by linarith only [hplus]
  have hl : 2*T*(1-k)=(T-A)*(T+A+2):=by nlinarith only [hmass]
  have hr : 2*T*(1+k)=(A+2-T)*(T+A):=by nlinarith only [hmass]
  calc
    radialRatio T k=1/T+2*T/(2*T*k)+
        (T+1)/(2*T*(1-k))+(1-T)/(2*T*(1+k)) := by
      unfold radialRatio
      field_simp [hT.ne',hk.1.ne',hkm.ne',hkp.ne',hk2.ne']
      ring
    _=1/T+2*T/(A*(A+2)-T^2)+
        (T+1)/((T-A)*(T+A+2))+(1-T)/((A+2-T)*(T+A)) := by
      rw [←hd,hl,hr]
    _=_ := by
      field_simp [hT.ne',hd0.ne',hleft.ne',hright.ne',hplus.ne',hplus2.ne']
      ring

theorem mass_gap_identity (A u : ℝ) :
    2*(A+u)-(1+(13/10)*u+u^2)*(A*(A+2)-(A+u)^2)=
      (2-(3/5)*A)*u+(1+(3/5)*A)*u^2+(2*A+13/10)*u^3+u^4 := by
  ring

theorem reciprocal_remainder {A u : ℝ}
    (hA : A∈Set.Icc (3 : ℝ) (3001/1000))
    (hu : u∈Set.Icc (0 : ℝ) (7/8)) :
    (1000/3001 : ℝ)-u/9≤1/(A+u) := by
  have hT : 0<A+u:=by linarith only [hA.1,hu.1]
  have hcoef : 0≤(1000/3001 : ℝ)-u/9:=by linarith only [hu.2]
  have htop : A+u≤3001/1000+u:=by linarith only [hA.2]
  have hm:=mul_le_mul_of_nonneg_left htop hcoef
  have hb : ((1000/3001 : ℝ)-u/9)*(3001/1000+u)≤1 := by
    nlinarith only [hu.1,sq_nonneg u]
  exact (le_div_iff₀ hT).mpr (hm.trans hb)

theorem negative_term_upper {u : ℝ}
    (hu : u∈Set.Icc (0 : ℝ) (7/8)) :
    1/(2*(2-u))≤1/4+(2/9)*u := by
  have hd : 0<2*(2-u):=by linarith only [hu.2]
  apply (div_le_iff₀ hd).mpr
  have hp:=mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  nlinarith only [hp]

theorem completion_identity (u : ℝ) :
    u^2-u/30+1/100=(u-1/60)^2+7/720 := by ring

/-- The true pole u=T-T(U,0) is kept. The additional strict margin
7/720 is uniform on the whole open physical radial interval. -/
theorem ratio_lower {A u k : ℝ}
    (hA : A∈Set.Icc (3 : ℝ) (3001/1000))
    (hu : u∈Set.Ioo (0 : ℝ) (7/8))
    (hk : k∈Set.Ioo (0 : ℝ) 1)
    (hmass : (A+u)^2+2*(A+u)*k=A*(A+2)) :
    1/(2*u)+6/5+u+7/720<radialRatio (A+u) k := by
  have hu0 : 0<u:=hu.1
  have hk0 : 0<k:=hk.1
  have hAc : 0≤A:=by linarith only [hA.1]
  have hT : 0<A+u:=by linarith only [hA.1,hu.1]
  have huc : u∈Set.Icc (0 : ℝ) (7/8):=⟨hu.1.le,hu.2.le⟩
  have hd : 0<A*(A+2)-(A+u)^2 := by
    have hp : 0<2*(A+u)*k:=by positivity
    nlinarith only [hmass,hp]
  have hcoef : 0≤2-(3/5)*A:=by linarith only [hA.2]
  have hrest : 0≤(2-(3/5)*A)*u+(1+(3/5)*A)*u^2+
      (2*A+13/10)*u^3+u^4 := by positivity
  have hgap : 1+(13/10)*u+u^2≤2*(A+u)/(A*(A+2)-(A+u)^2) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [mass_gap_identity A u,hrest]
  have hrec:=reciprocal_remainder hA huc
  have hneg:=negative_term_upper huc
  have hd18 : 0<2*((A+u)+A+2):=by linarith only [hA.1,hu.1]
  have hd14 : 0<2*((A+u)+A):=by linarith only [hA.1,hu.1]
  have h18 : (1/18 : ℝ)≤1/(2*((A+u)+A+2)) := by
    apply one_div_le_one_div_of_le hd18
    linarith only [hA.2,hu.2]
  have h14 : (1/14 : ℝ)≤1/(2*((A+u)+A)) := by
    apply one_div_le_one_div_of_le hd14
    linarith only [hA.2,hu.2]
  have he:=ratio_decomposition hT hk
    (by linarith only [hu.1] : 0<(A+u)-A)
    (by linarith only [hu.2] : 0<A+2-(A+u))
    (by linarith only [hA.1,hu.1] : 0<(A+u)+A) hmass
  have he1 : (A+u)-A=u:=by ring
  have he2 : A+2-(A+u)=2-u:=by ring
  rw [he1,he2] at he
  have hc : (1/100 : ℝ)<1000/3001+1/18+1/14-1/4-1/5:=by norm_num
  have hs:=sq_nonneg (u-1/60)
  have hid:=completion_identity u
  nlinarith only [he,hgap,hrec,hneg,h18,h14,hc,hs,hid]

/-- An actual open arc produces its positive distance from the same
radial function at zero. The mass equation and k range come from the
existing N23 physical-radius proof, not independent algebraic inputs. -/
theorem actual_ratio_lower {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    1/(2*(radialT U a-radialT U 0))+6/5+
      (radialT U a-radialT U 0)+7/720<
        radialRatio (radialT U a) (radialK U a) := by
  obtain ⟨hlow,hhigh,hT,_,_,hmass⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
  obtain ⟨hk0,hk1,_⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  let A:=radialT U 0
  let T:=radialT U a
  let k:=radialK U a
  have hA : A∈Set.Icc (3 : ℝ) (3001/1000) := by
    dsimp only [A]
    rw [radial_zero]
    norm_num [U,upperRadiusQ]
  have hbase : (DiskCovering.N23.Lower.Geometry.EarCurvatureData.massQ : ℝ)=A*(A+2) := by
    dsimp only [A]
    rw [radial_zero,DiskCovering.N23.Lower.Geometry.EarCurvatureData.mass_cast]
    field_simp [U_pos.ne']
    ring
  have he : T^2+2*T*k=A*(A+2):=hmass.symm.trans hbase
  have hlo : A≤T := by
    dsimp only [A,T]
    rw [radial_zero]
    exact hlow
  have hlt : A<T := by
    by_contra! hn
    have heq : T=A:=le_antisymm hn hlo
    rw [heq] at he
    have hp : 0<A*(1-k):=mul_pos (by linarith only [hA.1]) (sub_pos.mpr hk1)
    nlinarith only [he,hp]
  have hu : T-A∈Set.Ioo (0 : ℝ) (7/8) :=
    ⟨sub_pos.mpr hlt,by dsimp only [T];linarith only [hhigh,hA.1]⟩
  have hsum : A+(T-A)=T:=by ring
  have hm : (A+(T-A))^2+2*(A+(T-A))*k=A*(A+2):=by rw [hsum];exact he
  have h:=ratio_lower hA hu ⟨hk0,hk1⟩ hm
  rw [hsum] at h
  exact h

/-- A convenient weaker pole at 3. Its constant term is still stronger
than the one required by the normalization sqrt((T-3)/(T-3/2)). -/
theorem actual_three_pole_lower {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    1/(2*(radialT U a-3))+6/5<radialRatio (radialT U a) (radialK U a) := by
  have h:=actual_ratio_lower ha
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hA : (3 : ℝ)<radialT U 0 := by
    rw [radial_zero]
    norm_num [U,upperRadiusQ]
  have hu : 0<radialT U a-radialT U 0 := by
    have hh:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
    have hk:=(DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.1
    have hm:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.2.2.2
    have hmass0 : (DiskCovering.N23.Lower.Geometry.EarCurvatureData.massQ : ℝ)=
        (radialT U 0)^2+2*radialT U 0 := by
      rw [radial_zero,DiskCovering.N23.Lower.Geometry.EarCurvatureData.mass_cast]
      field_simp [U_pos.ne']
      ring
    have hlo : radialT U 0≤radialT U a:=by rw [radial_zero];exact hh.1
    by_contra! hn
    have he : radialT U a=radialT U 0:=le_antisymm (by linarith only [hn]) hlo
    rw [he,hmass0] at hm
    have hp:=mul_pos (by linarith only [hA] : 0<radialT U 0)
      (sub_pos.mpr hk)
    nlinarith only [hm,hp]
  have hrec : 1/(2*(radialT U a-3))≤1/(2*(radialT U a-radialT U 0)) := by
    apply one_div_le_one_div_of_le (by linarith only [hu])
    linarith only [hA]
  linarith only [h,hrec,hu]

theorem actual_three_halves_normalization {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    1/(2*(radialT U a-3))+3/(2*(radialT U a-3/2))<
      radialRatio (radialT U a) (radialK U a) := by
  have h:=actual_three_pole_lower ha
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hd : 0<2*(radialT U a-3/2):=by linarith only [hT]
  have hrec : 3/(2*(radialT U a-3/2))≤1 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hT]
  linarith only [h,hrec]

end
end DiskCovering.N23.Lower.Geometry.RadialRatioPoleLower
