module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierDifferential

@[expose] public section

/-! A global supporting plane for the complete H-E carrier capacity.
The support point is interior. The target may be either endpoint of
either physical arc interval. Every segment interior stays strictly
inside both intervals, so no derivative at the radial square-root
endpoint is used. The cosine and ray formulas are glued by their real
C1 identities, without an assumption on the number of crossings.
-/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity
open Root (U U_pos upperRadiusQ)

open DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.MixedCarrierHessian DiskCovering.N23.Lower.Geometry.MixedCarrierDifferential
noncomputable section

def cosineFirst (a b da db : ℝ→ℝ) (t : ℝ) : ℝ :=
  firstA (a t) (b t) (gram (a t) (b t))*da t+
    firstB (a t) (b t) (gram (a t) (b t))*db t

def cosineSecond (a b da db dda ddb : ℝ→ℝ) (t : ℝ) : ℝ :=
  secondAA (a t) (b t) (gram (a t) (b t))*(da t)^2+
    2*secondAB (a t) (b t) (gram (a t) (b t))*da t*db t+
    secondBB (a t) (b t) (gram (a t) (b t))*(db t)^2+
    firstA (a t) (b t) (gram (a t) (b t))*dda t+
    firstB (a t) (b t) (gram (a t) (b t))*ddb t

def rayPathFirst (a da : ℝ→ℝ) (t : ℝ) : ℝ := rayFirst (a t) (rayRoot (a t))*da t
def rayPathSecond (a da dda : ℝ→ℝ) (t : ℝ) : ℝ :=
  raySecond (a t) (rayRoot (a t))*(da t)^2+rayFirst (a t) (rayRoot (a t))*dda t

theorem hasDerivAt_cosineFirst {a b da db dda ddb : ℝ→ℝ} {t : ℝ}
    (ha : HasDerivAt a (da t) t) (hb : HasDerivAt b (db t) t)
    (hda : HasDerivAt da (dda t) t) (hdb : HasDerivAt db (ddb t) t)
    (h : Rect (a t) (b t)) :
    HasDerivAt (cosineFirst a b da db) (cosineSecond a b da db dda ddb t) t := by
  have hd := ((hasDerivAt_firstA ha hb h).mul hda).add
    ((hasDerivAt_firstB ha hb h).mul hdb)
  convert hd using 1
  · rfl
  · dsimp only [cosineSecond]
    ring

theorem hasDerivAt_rayPathFirst {a da dda : ℝ→ℝ} {t : ℝ}
    (ha : HasDerivAt a (da t) t) (hda : HasDerivAt da (dda t) t) (hA : 3<a t) :
    HasDerivAt (rayPathFirst a da) (rayPathSecond a da dda t) t := by
  have hd := (hasDerivAt_rayFirst ha hA).mul hda
  convert hd using 1
  · rfl
  · dsimp only [rayPathSecond]
    ring

theorem safeAngle_path_concave {a b da db dda ddb : ℝ→ℝ}
    (haC : Continuous a) (hbC : Continuous b)
    (hrect : ∀ t∈Set.Icc (0 : ℝ) 1,Rect (a t) (b t))
    (ha : ∀ t∈Set.Ioo (0 : ℝ) 1,HasDerivAt a (da t) t)
    (hb : ∀ t∈Set.Ioo (0 : ℝ) 1,HasDerivAt b (db t) t)
    (hda : ∀ t∈Set.Ioo (0 : ℝ) 1,HasDerivAt da (dda t) t)
    (hdb : ∀ t∈Set.Ioo (0 : ℝ) 1,HasDerivAt db (ddb t) t)
    (hcurvA : ∀ t∈Set.Ioo (0 : ℝ) 1,2*(da t)^2≤dda t)
    (hcurvB : ∀ t∈Set.Ioo (0 : ℝ) 1,2*(db t)^2≤ddb t) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t=>safeAngle (a t) (b t)) := by
  apply DiskCovering.N23.Lower.Energy.TwoBranchConcavity.concaveOn_choose
    (q:=fun t=>Q (a t) (b t))
    (f:=fun t=>cosineAngle (a t) (b t)) (g:=fun t=>rayAngle (a t))
    (df:=cosineFirst a b da db) (dg:=rayPathFirst a da)
    (ddf:=cosineSecond a b da db dda ddb) (ddg:=rayPathSecond a da dda)
  · intro t ht
    exact (safeAngle_continuousAt haC.continuousAt hbC.continuousAt (hrect t ht)).continuousWithinAt
  · intro t _
    unfold Q
    exact (continuousAt_const.sub (haC.continuousAt.pow 2)).add (hbC.continuousAt.pow 2)
  · intro t ht
    exact hasDerivAt_cosineAngle (ha t ht) (hb t ht) (hrect t ⟨ht.1.le,ht.2.le⟩)
  · intro t ht
    exact hasDerivAt_rayAngle (ha t ht) (hrect t ⟨ht.1.le,ht.2.le⟩).1
  · intro t ht
    exact hasDerivAt_cosineFirst (ha t ht) (hb t ht) (hda t ht) (hdb t ht)
      (hrect t ⟨ht.1.le,ht.2.le⟩)
  · intro t ht
    exact hasDerivAt_rayPathFirst (ha t ht) (hda t ht) (hrect t ⟨ht.1.le,ht.2.le⟩).1
  · intro t ht
    exact seam_value (hrect t ⟨ht.1.le,ht.2.le⟩)
  · intro t ht hq
    obtain ⟨h₁,h₂⟩ := seam_first (hrect t ⟨ht.1.le,ht.2.le⟩) hq
    simp only [cosineFirst,rayPathFirst,h₁,h₂,zero_mul,add_zero]
  · intro t ht hq
    have hr := hrect t ⟨ht.1.le,ht.2.le⟩
    exact composite_second_nonpos hr.1.le hr.2.1.le hr.2.2.1.le
      (rect_pos hr).2.2.le hq (gram_pos hr) (gram_sq hr) (hcurvA t ht) (hcurvB t ht)
  · intro t ht hq
    have hr := hrect t ⟨ht.1.le,ht.2.le⟩
    have h13 : 13≤(a t)^2 := by
      dsimp only [Q] at hq
      nlinarith only [hq,hr.2.2.1]
    exact ray_composite_second_nonpos hr.1.le h13 (rayRoot_pos hr.1)
      (rayRoot_sq hr.1) (hcurvA t ht)

def HEFirstA (a b : ℝ) : ℝ :=
  if 0≤Q (radialT U a) (radialT U b-1) then
    -P (radialT U a) (radialT U b-1)*radialFirst U a/
      (2*Real.pi*radialT U a*gram (radialT U a) (radialT U b-1))
  else -3*radialFirst U a/(2*Real.pi*radialT U a*rayRoot (radialT U a))

def HEFirstB (a b : ℝ) : ℝ :=
  if 0≤Q (radialT U a) (radialT U b-1) then
    -Q (radialT U a) (radialT U b-1)*radialFirst U b/
      (2*Real.pi*(radialT U b-1)*gram (radialT U a) (radialT U b-1))
  else 0

theorem HEFirstA_cosine {a b : ℝ}
    (hgate : (radialT U a)^2-(radialT U b-1)^2≤9) :
    HEFirstA a b=
      -P (radialT U a) (radialT U b-1)*radialFirst U a/
        (2*Real.pi*radialT U a*gram (radialT U a) (radialT U b-1)) := by
  have hq : 0≤Q (radialT U a) (radialT U b-1) := by unfold Q;linarith only [hgate]
  exact ite_eq_left hq

theorem HEFirstB_cosine {a b : ℝ}
    (hgate : (radialT U a)^2-(radialT U b-1)^2≤9) :
    HEFirstB a b=
      -Q (radialT U a) (radialT U b-1)*radialFirst U b/
        (2*Real.pi*(radialT U b-1)*gram (radialT U a) (radialT U b-1)) := by
  have hq : 0≤Q (radialT U a) (radialT U b-1) := by unfold Q;linarith only [hgate]
  exact ite_eq_left hq

theorem physical_rect {a b : ℝ} (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    Rect (radialT U a) (radialT U b-1) := by
  have hA := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hB := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  exact ⟨hA.2.2.1,by linarith only [hA.2.1],
    by linarith only [hB.2.2.1],by linarith only [hB.2.1]⟩

theorem HE_eq_safeAngle {a b : ℝ} (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE a b=safeAngle (radialT U a) (radialT U b-1)/(2*Real.pi) := by
  by_cases hq : 0≤Q (radialT U a) (radialT U b-1)
  · have hg : (radialT U a)^2-(radialT U b-1)^2≤9 := by dsimp only [Q] at hq;linarith only [hq]
    rw [DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE_cosine_branch ha hb hg]
    simp only [safeAngle,ite_eq_left hq,cosineAngle,cosine,DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.C]
  · have hg : 9<(radialT U a)^2-(radialT U b-1)^2 := by dsimp only [Q] at hq;linarith only [hq]
    rw [DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE_ray_branch ha hb hg]
    simp only [safeAngle,ite_eq_right hq,rayAngle]

def arcSegment (a0 a t : ℝ) : ℝ := a0+t*(a-a0)
def pathT (a0 a t : ℝ) : ℝ := radialT U (arcSegment a0 a t)
def pathFirst (a0 a t : ℝ) : ℝ := radialFirst U (arcSegment a0 a t)*(a-a0)
def pathSecond (a0 a t : ℝ) : ℝ := radialSecond U (arcSegment a0 a t)*(a-a0)^2

theorem arcSegment_mem {a0 a t : ℝ} (ha0 : a0∈physicalDomain U)
    (ha : a∈physicalDomain U) (ht : t∈Set.Icc (0 : ℝ) 1) :
    arcSegment a0 a t∈physicalDomain U := by
  have h₁ := mul_nonneg (show 0≤1-t by linarith only [ht.2]) ha0.1
  have h₂ := mul_nonneg ht.1 ha.1
  have h₃ := mul_nonneg (show 0≤1-t by linarith only [ht.2]) (sub_nonneg.mpr ha0.2)
  have h₄ := mul_nonneg ht.1 (sub_nonneg.mpr ha.2)
  constructor <;> dsimp only [arcSegment] <;> nlinarith only [h₁,h₂,h₃,h₄]

theorem arcSegment_mem_interior {a0 a t : ℝ} (ha0 : a0∈Set.Ioo (0 : ℝ) (maxArc U))
    (ha : a∈physicalDomain U) (ht : t∈Set.Ioo (0 : ℝ) 1) :
    arcSegment a0 a t∈Set.Ioo (0 : ℝ) (maxArc U) := by
  have h₁ := mul_pos (show 0<1-t by linarith only [ht.2]) ha0.1
  have h₂ := mul_nonneg ht.1.le ha.1
  have h₃ := mul_pos (show 0<1-t by linarith only [ht.2]) (sub_pos.mpr ha0.2)
  have h₄ := mul_nonneg ht.1.le (sub_nonneg.mpr ha.2)
  constructor <;> dsimp only [arcSegment] <;> nlinarith only [h₁,h₂,h₃,h₄]

theorem hasDerivAt_arcSegment (a0 a t : ℝ) : HasDerivAt (arcSegment a0 a) (a-a0) t := by
  simpa only [arcSegment,one_mul,zero_add,Pi.add_apply,id_eq] using!
    (hasDerivAt_const t a0).add ((hasDerivAt_id t).mul_const (a-a0))

theorem continuous_pathT (a0 a : ℝ) : Continuous (pathT a0 a) :=
  (continuous_radialT U).comp (continuous_const.add (continuous_id.mul_const (a-a0)))

theorem hasDerivAt_pathT {a0 a t : ℝ}
    (ha : arcSegment a0 a t∈Set.Ioo (0 : ℝ) (maxArc U)) :
    HasDerivAt (pathT a0 a) (pathFirst a0 a t) t :=
  (DiskCovering.Energy.SupportCapacity.hasDerivAt_radialT U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨ha.1.le,ha.2⟩)).comp t (hasDerivAt_arcSegment a0 a t)

theorem hasDerivAt_pathFirst {a0 a t : ℝ}
    (ha : arcSegment a0 a t∈Set.Ioo (0 : ℝ) (maxArc U)) :
    HasDerivAt (pathFirst a0 a) (pathSecond a0 a t) t := by
  have hd := ((DiskCovering.Energy.SupportCapacity.hasDerivAt_radialFirst U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨ha.1.le,ha.2⟩)).comp t
      (hasDerivAt_arcSegment a0 a t)).mul_const (a-a0)
  convert hd using 1
  · rfl
  · dsimp only [pathSecond]
    ring

theorem path_curvature {a0 a t : ℝ}
    (ha : arcSegment a0 a t∈Set.Ioo (0 : ℝ) (maxArc U)) :
    2*(pathFirst a0 a t)^2≤pathSecond a0 a t := by
  have hc := DiskCovering.Energy.SupportCapacity.RadialCalculus.radialSecond_gt_twice_square U_pos
    (by norm_num [U,upperRadiusQ] : U≤2/7)
    (by simpa only [interior_Icc,maxArc] using ha)
  have hm := mul_le_mul_of_nonneg_right hc.le (sq_nonneg (a-a0))
  dsimp only [pathFirst,pathSecond]
  nlinarith only [hm]

/-- The support point is strictly interior; the target is in the
entire closed physical domain. This is the global continuous theorem
consumed by a fixed point's value and slope certificate. -/
theorem HE_le_tangent {a0 b0 a b : ℝ}
    (ha0 : a0∈Set.Ioo (0 : ℝ) (maxArc U))
    (hb0 : b0∈Set.Ioo (0 : ℝ) (maxArc U))
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE a b≤DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE a0 b0+
      HEFirstA a0 b0*(a-a0)+HEFirstB a0 b0*(b-b0) := by
  let A := pathT a0 a
  let B := fun t=>pathT b0 b t-1
  let dA := pathFirst a0 a
  let dB := pathFirst b0 b
  let ddA := pathSecond a0 a
  let ddB := pathSecond b0 b
  have hpa0 : a0∈physicalDomain U := ⟨ha0.1.le,ha0.2.le⟩
  have hpb0 : b0∈physicalDomain U := ⟨hb0.1.le,hb0.2.le⟩
  have haint (t : ℝ) (ht : t∈Set.Ioo (0 : ℝ) 1) := arcSegment_mem_interior ha0 ha ht
  have hbint (t : ℝ) (ht : t∈Set.Ioo (0 : ℝ) 1) := arcSegment_mem_interior hb0 hb ht
  have hr (t : ℝ) (ht : t∈Set.Icc (0 : ℝ) 1) : Rect (A t) (B t) :=
    physical_rect (arcSegment_mem hpa0 ha ht) (arcSegment_mem hpb0 hb ht)
  have hconc := safeAngle_path_concave (a:=A) (b:=B) (da:=dA) (db:=dB) (dda:=ddA) (ddb:=ddB)
    (continuous_pathT a0 a) ((continuous_pathT b0 b).sub continuous_const) hr
    (fun t ht=>hasDerivAt_pathT (haint t ht))
    (fun t ht=>(hasDerivAt_pathT (hbint t ht)).sub_const 1)
    (fun t ht=>hasDerivAt_pathFirst (haint t ht))
    (fun t ht=>hasDerivAt_pathFirst (hbint t ht))
    (fun t ht=>path_curvature (haint t ht)) (fun t ht=>path_curvature (hbint t ht))
  have ha0' : arcSegment a0 a 0∈Set.Ioo (0 : ℝ) (maxArc U) := by simpa only [arcSegment,zero_mul,add_zero] using ha0
  have hb0' : arcSegment b0 b 0∈Set.Ioo (0 : ℝ) (maxArc U) := by simpa only [arcSegment,zero_mul,add_zero] using hb0
  have hd := hasDerivAt_safeAngle (hasDerivAt_pathT ha0')
    ((hasDerivAt_pathT hb0').sub_const 1) (hr 0 (by norm_num))
  have hs := hconc.slope_le_of_hasDerivAt (by norm_num : (0 : ℝ)∈Set.Icc 0 1)
    (by norm_num : (1 : ℝ)∈Set.Icc 0 1) (by norm_num : (0 : ℝ)<1) hd
  rw [slope_def_field] at hs
  dsimp only [A,B,pathT,pathFirst,arcSegment] at hs
  simp only [zero_mul,add_zero,one_mul,sub_zero,div_one] at hs
  have hnorm : a0+(a-a0)=a ∧ b0+(b-b0)=b := by constructor <;> ring
  rw [hnorm.1,hnorm.2] at hs
  have hrect0 := physical_rect hpa0 hpb0
  obtain ⟨hT0,hZ0,_⟩ := rect_pos hrect0
  have hG0 := gram_pos hrect0
  have hH0 := rayRoot_pos hrect0.1
  rw [HE_eq_safeAngle ha hb,HE_eq_safeAngle hpa0 hpb0]
  have hp : 0<2*Real.pi := by positivity
  apply (div_le_iff₀ hp).mpr
  have hn : (safeAngle (radialT U a0) (radialT U b0-1)/(2*Real.pi)+
      HEFirstA a0 b0*(a-a0)+HEFirstB a0 b0*(b-b0))*(2*Real.pi)=
      safeAngle (radialT U a0) (radialT U b0-1)+
        (if 0≤Q (radialT U a0) (radialT U b0-1) then
          firstA (radialT U a0) (radialT U b0-1) (gram (radialT U a0) (radialT U b0-1))*
            (radialFirst U a0*(a-a0))+
          firstB (radialT U a0) (radialT U b0-1) (gram (radialT U a0) (radialT U b0-1))*
            (radialFirst U b0*(b-b0))
         else rayFirst (radialT U a0) (rayRoot (radialT U a0))*(radialFirst U a0*(a-a0))) := by
    unfold HEFirstA HEFirstB firstA firstB rayFirst
    split_ifs <;> field_simp [Real.pi_ne_zero,hT0.ne',hZ0.ne',hG0.ne',hH0.ne'] <;> ring
  rw [hn]
  linarith only [hs]

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity
