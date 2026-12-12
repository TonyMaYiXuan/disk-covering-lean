module

public import DiskCovering.N23.Lower.Geometry.SeamTransport

@[expose] public section

/-! Prices for the original two faces of a two-step fan, expressed using
the same outer-edge angles consumed by SeamTransport. Positive cross
products are the local face orientations and the original owner-edge
orientations; an exterior-turn or angle-sum oracle is not supplied. -/
namespace DiskCovering.N23.Lower.Geometry.B13PhysicalFan
open Root (U U_pos upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_vsub_swap vsub)

open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.B13FanPrice DiskCovering.N23.Lower.Geometry.SeamTransport
noncomputable section

theorem halfChord_le_angle {a b c o : Point} {R : ℝ}
    (hR : 0≤R) (hRU : R≤U)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0) :
    actualBeta b c≤DiskCovering.Geometry.Basic.VectorAngle.angle (vsub b a) (vsub c a) := by
  let A := DiskCovering.Geometry.Basic.VectorAngle.angle (vsub b a) (vsub c a)
  have hA := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (vsub b a) (vsub c a)
  have hs := DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine hR ha hb hc hne
  have hs0 : 0≤Real.sin A := Real.sin_nonneg_of_nonneg_of_le_pi hA.1 hA.2
  have hs1 : length (vsub c b)/(2*U)≤Real.sin A := by
    rw [length_vsub_swap c b,hs]
    apply (div_le_iff₀ (mul_pos (by norm_num) U_pos)).mpr
    have hh := mul_le_mul_of_nonneg_right hRU hs0
    nlinarith
  by_cases hhalf : A≤Real.pi/2
  · have hi := Real.arcsin_le_arcsin hs1
    rw [Real.arcsin_sin (by linarith [hA.1,Real.pi_pos]) hhalf] at hi
    exact hi
  · exact (Real.arcsin_le_pi_div_two _).trans (le_of_not_ge hhalf)

/-- Two positive subdivisions of the same oriented sector have equal total
angle, including reflex sectors. The proof splits only at the outside
cross product and uses shared three-ray angle theorems. -/
theorem sector_sum_eq {a b s t : Point}
    (has : 0<cross a s) (hsb : 0<cross s b)
    (hat : 0<cross a t) (htb : 0<cross t b) :
    DiskCovering.Geometry.Basic.VectorAngle.angle a s+DiskCovering.Geometry.Basic.VectorAngle.angle s b=
      DiskCovering.Geometry.Basic.VectorAngle.angle a t+DiskCovering.Geometry.Basic.VectorAngle.angle t b := by
  rcases lt_trichotomy (cross a b) 0 with hn | hz | hp
  · have hba : 0<cross b a := by
      have he : cross b a= -cross a b := by unfold cross;ring
      rw [he]
      linarith
    have hs := DiskCovering.Geometry.Basic.VectorAngle.three_angles_eq_two_pi has hsb hba
    have ht := DiskCovering.Geometry.Basic.VectorAngle.three_angles_eq_two_pi hat htb hba
    linarith
  · have hs := DiskCovering.Geometry.Basic.VectorAngle.angle_add_eq_pi_of_cross_zero has hsb hz
    have ht := DiskCovering.Geometry.Basic.VectorAngle.angle_add_eq_pi_of_cross_zero hat htb hz
    linarith
  · rw [DiskCovering.Geometry.Basic.VectorAngle.angle_add_of_cross_pos has hsb hp,
      DiskCovering.Geometry.Basic.VectorAngle.angle_add_of_cross_pos hat htb hp]

theorem epsilon_eq {s o a b : Point}
    (hleft : 0<cross (vsub s o) (vsub a o))
    (hright : 0<cross (vsub b o) (vsub s o))
    (hprev : 0<cross a o) (hnext : 0<cross o b) :
    DiskCovering.N23.Lower.Geometry.B13FanPrice.epsilon s o a b=Real.pi-actualGamma o a-actualGamma o b := by
  have h₀ : 0<cross (vsub b o) (vsub (0,0) o) := by
    have he : cross (vsub b o) (vsub (0,0) o)=cross o b := by
      unfold cross vsub
      ring
    rwa [he]
  have h₁ : 0<cross (vsub (0,0) o) (vsub a o) := by
    have he : cross (vsub (0,0) o) (vsub a o)=cross a o := by
      unfold cross vsub
      ring
    rwa [he]
  have hh := sector_sum_eq hright hleft h₀ h₁
  unfold DiskCovering.N23.Lower.Geometry.B13FanPrice.epsilon DiskCovering.N23.Lower.Geometry.B13FanPrice.middleAngle actualGamma
  rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (vsub a o) (vsub s o),
    DiskCovering.Geometry.Basic.VectorAngle.angle_symm (vsub (0,0) o) (vsub b o)]
  linarith

private theorem fan_nondegenerate {s o a b : Point}
    (hleft : 0<cross (vsub s o) (vsub a o))
    (hright : 0<cross (vsub b o) (vsub s o)) :
    cross (vsub o s) (vsub a s)≠0 ∧ cross (vsub o s) (vsub b s)≠0 := by
  have hl : cross (vsub o s) (vsub a s)= -cross (vsub s o) (vsub a o) := by
    unfold cross vsub
    ring
  have hr : cross (vsub o s) (vsub b s)=cross (vsub b o) (vsub s o) := by
    unfold cross vsub
    ring
  constructor
  · rw [hl];exact neg_ne_zero.mpr hleft.ne'
  · rw [hr];exact hright.ne'

/-- The full fan price in the exact variables of its two physical owner
edges. The same middle owner occurs in both gamma terms. -/
theorem nonuniform_pair {s o a b h₀ h₁ : Point} {R₀ R₁ : ℝ}
    (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) (hR₀U : R₀≤U) (hR₁U : R₁≤U)
    (hs₀ : sqDist s h₀=R₀^2) (ho₀ : sqDist o h₀=R₀^2) (ha₀ : sqDist a h₀=R₀^2)
    (hs₁ : sqDist s h₁=R₁^2) (ho₁ : sqDist o h₁=R₁^2) (hb₁ : sqDist b h₁=R₁^2)
    (hleft : 0<cross (vsub s o) (vsub a o))
    (hright : 0<cross (vsub b o) (vsub s o))
    (hprev : 0<cross a o) (hnext : 0<cross o b) :
    triangleArea s o a+triangleArea s o b+
      U^2*p*(actualBeta o a+actualBeta o b)+
      U^2*q*(actualGamma o a+actualGamma o b)<U^2*(2918765/10^6+q*Real.pi) := by
  have hn := fan_nondegenerate hleft hright
  have hfan := DiskCovering.N23.Lower.Geometry.B13FanPrice.nonuniform_pair hR₀ hR₁ hR₀U hR₁U hs₀ ho₀ ha₀ hs₁ ho₁ hb₁ hn.1 hn.2
  have hba := halfChord_le_angle hR₀ hR₀U hs₀ ho₀ ha₀ hn.1
  have hbb := halfChord_le_angle hR₁ hR₁U hs₁ ho₁ hb₁ hn.2
  have hp : 0≤U^2*p := by norm_num [U,upperRadiusQ,p]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hba hbb) hp
  rw [epsilon_eq hleft hright hprev hnext] at hfan
  unfold DiskCovering.N23.Lower.Geometry.B13FanPrice.theta at hfan
  nlinarith

/-- A preserved fan keeps its shallow-point angle price for the adjacent
star calculation, while its ordinary p-price is transported to its real
outer chords. -/
theorem preserved_pair {s o a b h₀ h₁ : Point} {R₀ R₁ : ℝ}
    (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) (hR₀U : R₀≤U) (hR₁U : R₁≤U)
    (hs₀ : sqDist s h₀=R₀^2) (ho₀ : sqDist o h₀=R₀^2) (ha₀ : sqDist a h₀=R₀^2)
    (hs₁ : sqDist s h₁=R₁^2) (ho₁ : sqDist o h₁=R₁^2) (hb₁ : sqDist b h₁=R₁^2)
    (hleft : 0<cross (vsub s o) (vsub a o))
    (hright : 0<cross (vsub b o) (vsub s o))
    (hprev : 0<cross a o) (hnext : 0<cross o b) :
    triangleArea s o a+triangleArea s o b+
      U^2*p*(actualBeta o a+actualBeta o b)+
      U^2*eta*(theta s o a+theta s o b)+
      U^2*q*(actualGamma o a+actualGamma o b)<U^2*(4036462347/10^9+q*Real.pi) := by
  have hn := fan_nondegenerate hleft hright
  have hfan := DiskCovering.N23.Lower.Geometry.B13FanPrice.preserved_pair hR₀ hR₁ hR₀U hR₁U hs₀ ho₀ ha₀ hs₁ ho₁ hb₁ hn.1 hn.2
  have hba := halfChord_le_angle hR₀ hR₀U hs₀ ho₀ ha₀ hn.1
  have hbb := halfChord_le_angle hR₁ hR₁U hs₁ ho₁ hb₁ hn.2
  have hp : 0≤U^2*p := by norm_num [U,upperRadiusQ,p]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hba hbb) hp
  rw [epsilon_eq hleft hright hprev hnext] at hfan
  unfold DiskCovering.N23.Lower.Geometry.B13FanPrice.theta at hfan ⊢
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.B13PhysicalFan
