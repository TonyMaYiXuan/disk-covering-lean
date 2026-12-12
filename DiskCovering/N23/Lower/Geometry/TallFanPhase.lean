module

public import DiskCovering.N23.Lower.Geometry.SharedEarPortPrice
public import DiskCovering.N23.Lower.Geometry.SharedEarPort
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseLower
public import DiskCovering.Energy.SupportCapacity.SupportCapacityAngular

@[expose] public section

/-! A tall actual shallow center pays the two incident normal faces or
the two ports of the same short ear. All bounds retain the original
half-chord phase and the original outside witnesses. -/
namespace DiskCovering.N23.Lower.Geometry.TallFanPhase
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

def tall : ℝ := 53/25
def tip : ℝ := Real.arcsin (1/tall)/Real.pi
def phase (p : ℝ) : ℝ := Real.arcsin ((2/tall)*Real.sin (Real.pi*p))/(2*Real.pi)
def phaseFirst (p : ℝ) : ℝ :=
  angularFirst .J (tall/2+2) p/2
def mixedNormal (B a : ℝ) : ℝ := (normal a+B)/2
def tallPort (a : ℝ) : ℝ := (wide a+tip)/4

theorem one_port_price {v b p η : ℝ}
    (hp : p∈Set.Icc (0 : ℝ) (1/2))
    (hη : η≤Real.pi*(8/125)/2)
    (hv : v≤b-(4/125 : ℝ)*(1-Real.sin (Real.pi*p))) :
    v-η*(p/2)≤b-η/4+5*η^2/(192*(8/125 : ℝ)) := by
  have h:=DiskCovering.N23.Lower.Geometry.SharedEarPhase.port_pair_price hp (by norm_num : (0 : ℝ)<8/125) hη
    (b₀:=b) (b₁:=b) (e₀:=0) (e₁:=0)
    (by convert hv using 1; ring) (by convert hv using 1; ring)
  have he : 5*η^2/(96*(8/125 : ℝ)) = 2*(5*η^2/(192*(8/125 : ℝ))) := by ring
  rw [he] at h
  linarith only [h]

theorem phase_eq (p : ℝ) : phase p=angularCapacity .J (tall/2+2) p/2 := by
  change Real.arcsin ((2/tall)*Real.sin (Real.pi*p))/(2*Real.pi) =
    (Real.arcsin (Real.sin (Real.pi*p)/(tall/2+2-2))/Real.pi)/2
  rw [show tall/2+2-2=tall/2 by ring]
  have he : Real.sin (Real.pi*p)/(tall/2)=(2/tall)*Real.sin (Real.pi*p) := by
    field_simp [show tall≠0 by norm_num [tall]]
  rw [he]
  ring

theorem phase_le_tangent {q p : ℝ}
    (hq : q∈Set.Icc (0 : ℝ) (1/2)) (hp : p∈Set.Icc (0 : ℝ) (1/2)) :
    phase p≤phase q+phaseFirst q*(p-q) := by
  have h:=angular_le_tangent .J (by norm_num [tall] : 3<tall/2+2) hq hp
  rw [phase_eq,phase_eq]
  unfold phaseFirst
  linarith only [h]

theorem incident_normal_bound {S A : Point} {p : ℝ}
    (hp : p∈Set.Icc (0 : ℝ) (1/2))
    (hS : tall*U≤length S)
    (hchord : edgeLength S A≤2*U*Real.sin (Real.pi*p)) :
    viewShare S A≤phase p := by
  have hs : 0≤Real.sin (Real.pi*p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (by nlinarith only [hp.2,Real.pi_pos])
  have hR : 0≤2*U*Real.sin (Real.pi*p) := mul_nonneg (mul_nonneg (by norm_num) U_pos.le) hs
  have hsmall : 2*U*Real.sin (Real.pi*p)<tall*U := by
    have h:=mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi*p))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)
    norm_num only [mul_one] at h
    have ht : (2 : ℝ)<tall := by norm_num [tall]
    nlinarith only [h,ht,U_pos]
  have hsq : sqDist S A≤(2*U*Real.sin (Real.pi*p))^2 := by
    have h:=(sq_le_sq₀ (length_nonneg _) hR).mpr hchord
    simpa only [edgeLength,length_sq,sqDist] using! h
  have h:=disk_center_view_bound hR hsmall hS hsq
  have he : (2*U*Real.sin (Real.pi*p))/(tall*U)=(2/tall)*Real.sin (Real.pi*p) := by
    field_simp [U_pos.ne',show tall≠0 by norm_num [tall]]
  simpa only [he,phase] using h

theorem mixed_normal_bound {v a p η B : ℝ}
    (hN : v≤normal a) (hJ : v≤phase p)
    (hprice : phase p-2*η*p≤B) :
    v-η*p≤mixedNormal B a := by
  unfold mixedNormal
  linarith only [hN,hJ,hprice]

theorem tip_radial_bound {H : Point} (hH : tall*U≤length H) :
    DiskCovering.N23.Lower.Geometry.SharedEarPort.radialAngle H≤tip := by
  have ht : 0<tall := by norm_num [tall]
  have hratio:=div_le_div_of_nonneg_left U_pos.le (mul_pos ht U_pos) hH
  have he : U/(tall*U)=1/tall := by
    field_simp [U_pos.ne',ht.ne']
  rw [he] at hratio
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le

theorem original_port_bound {A H W : Point} {a p : ℝ}
    (ha : a∈physicalDomain U) (hp : p∈Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1)≤length W)
    (hA : sqDist W A≤U^2) (hW : sqDist W H≤U^2)
    (hH : tall*U≤length H) :
    DiskCovering.N23.Lower.Geometry.SharedEarPort.original A H W p≤tallPort a-
      (4/125 : ℝ)*(1-Real.sin (Real.pi*p)) := by
  have ht : (1 : ℝ)<tall := by norm_num [tall]
  have hfar : U<length H := by nlinarith only [ht,U_pos,hH]
  have h:=DiskCovering.N23.Lower.Geometry.SharedEarPort.mixed_tip ha hp (by norm_num : (1 : ℝ)∈Set.Icc (0 : ℝ) 1)
    hw hA hW hfar
  have hl:=DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss_lower ha
  have hm:=mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*p)))
  have hr:=tip_radial_bound hH
  unfold DiskCovering.N23.Lower.Geometry.SharedEarShadow.port at h
  unfold tallPort
  nlinarith only [h,hm,hr]

theorem original_port_price {A B H W₀ W₁ : Point} {a b p η : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hp : p∈Set.Icc (0 : ℝ) (1/2))
    (hη : η≤Real.pi*(8/125)/2)
    (hw₀ : U*(radialT U a-1)≤length W₀)
    (hw₁ : U*(radialT U b-1)≤length W₁)
    (hA : sqDist W₀ A≤U^2) (hH₀ : sqDist W₀ H≤U^2)
    (hH₁ : sqDist W₁ H≤U^2) (hB : sqDist W₁ B≤U^2)
    (hH : tall*U≤length H) :
    DiskCovering.N23.Lower.Geometry.SharedEarPort.original A H W₀ p+DiskCovering.N23.Lower.Geometry.SharedEarPort.original B H W₁ p-η*p≤
      tallPort a+tallPort b-η/2+5*η^2/(96*(8/125 : ℝ)) := by
  have h₀:=original_port_bound ha hp hw₀ hA hH₀ hH
  have h₁:=original_port_bound hb hp hw₁ hB hH₁ hH
  have h:=DiskCovering.N23.Lower.Geometry.SharedEarPhase.port_pair_price hp (by norm_num : (0 : ℝ)<8/125) hη
    (b₀:=tallPort a) (b₁:=tallPort b) (e₀:=0) (e₁:=0)
    (by convert h₀ using 1; ring) (by convert h₁ using 1; ring)
  simpa only [zero_add,sub_zero] using h

end
end DiskCovering.N23.Lower.Geometry.TallFanPhase
