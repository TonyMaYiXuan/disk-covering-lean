module

public import DiskCovering.N23.Lower.Geometry.EarChordDistance

@[expose] public section

/-! Angular capacity of two actual neighboring carrier centers.
The carrier factors are 2 for a repeated-support outer owner and 1
for an original OII witness. The radial floor and chord bound retain
these factors and the two original owner arcs separately.

The complete radial-chord kernel supplies both branches. In particular
the HE cosine branch is not used when its second radial gradient has
the wrong sign. No global supporting price or strict residual exclusion
is asserted by this module.
-/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

def radialFloor (k a : ℝ) : ℝ := radialT U a-(2-k)

def stepCapacity (k l a b : ℝ) : ℝ :=
  DiskCovering.N23.Lower.Geometry.EarChordDistance.radialChordAngle (radialFloor k a) (radialFloor l b) (k+l)/
    (2*Real.pi)

theorem radialFloor_pos {k a : ℝ} (hk : 1≤k) (ha : a∈physicalDomain U) :
    0<radialFloor k a := by
  have ht := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  unfold radialFloor
  linarith only [hk,ht]

theorem stepCapacity_symm (k l a b : ℝ) :
    stepCapacity k l a b=stepCapacity l k b a := by
  unfold stepCapacity
  rw [DiskCovering.N23.Lower.Geometry.EarChordDistance.radialChordAngle_symm,add_comm k l]

/-- The two radii, the two points and their one actual chord are
all preserved. The shared-point construction of that chord is supplied
by the original carrier cycle, rather than postulated here.
-/
theorem viewShare_le_stepCapacity {p q : Point} {k l a b : ℝ}
    (hk : 1≤k) (hl : 1≤l)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hp : U*radialFloor k a≤length p)
    (hq : U*radialFloor l b≤length q)
    (hd : length (vsub p q)≤U*(k+l)) :
    viewShare p q≤stepCapacity k l a b := by
  have hka := radialFloor_pos hk ha
  have hlb := radialFloor_pos hl hb
  have h := DiskCovering.N23.Lower.Geometry.EarChordDistance.angle_le_radialChordAngle
    (mul_pos U_pos hka) (mul_pos U_pos hlb) hp hq hd
  rw [DiskCovering.N23.Lower.Geometry.EarChordDistance.radialChordAngle_scale U_pos hka hlb] at h
  exact div_le_div_of_nonneg_right h (by positivity : 0≤2*Real.pi)

def HE (a b : ℝ) : ℝ :=
  DiskCovering.N23.Lower.Geometry.EarChordDistance.radialChordAngle (radialT U a) (radialT U b-1) 3/(2*Real.pi)

theorem stepCapacity_two_one (a b : ℝ) : stepCapacity 2 1 a b=HE a b := by
  norm_num only [stepCapacity,radialFloor,HE,sub_self,sub_zero]

theorem stepCapacity_one_two (a b : ℝ) : stepCapacity 1 2 a b=HE b a := by
  rw [stepCapacity_symm,stepCapacity_two_one]

/-- Throughout the actual physical domain the H radial floor exceeds
the E radial floor. This alone does not justify the cosine branch.
-/
theorem HE_radial_order {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    0<radialT U b-1 ∧ radialT U b-1<radialT U a := by
  have hA := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hB := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  constructor <;> linarith only [hA,hB.2.1,hB.2.2.1]

theorem HE_cosine_branch {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hgate : (radialT U a)^2-(radialT U b-1)^2≤9) :
    HE a b=
      Real.arccos (((radialT U a)^2+(radialT U b-1)^2-9)/
        (2*radialT U a*(radialT U b-1)))/(2*Real.pi) := by
  obtain ⟨hB,hBA⟩ := HE_radial_order ha hb
  have hsign : 0≤(radialT U a)^2-(radialT U b-1)^2 := by
    nlinarith only [hB,hBA]
  have hg : |(radialT U a)^2-(radialT U b-1)^2|≤(3 : ℝ)^2 := by
    rw [abs_of_nonneg hsign]
    norm_num only
    exact hgate
  unfold HE DiskCovering.N23.Lower.Geometry.EarChordDistance.radialChordAngle
  rw [ite_eq_left hg]
  norm_num only [DiskCovering.N23.Lower.Geometry.EarChordDistance.chordCosine]

/-- When the E endpoint floor is too small for radial monotonicity,
the correct bound comes from the farther H endpoint and an acute ray
angle. The original E radius is not substituted into the wrong branch.
-/
theorem HE_ray_branch {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hgate : 9<(radialT U a)^2-(radialT U b-1)^2) :
    HE a b=Real.arcsin (3/radialT U a)/(2*Real.pi) := by
  obtain ⟨hB,hBA⟩ := HE_radial_order ha hb
  have hg : ¬|(radialT U a)^2-(radialT U b-1)^2|≤(3 : ℝ)^2 := by
    intro h
    have hh := (le_abs_self ((radialT U a)^2-(radialT U b-1)^2)).trans h
    norm_num only at hh
    linarith only [hgate,hh]
  unfold HE DiskCovering.N23.Lower.Geometry.EarChordDistance.radialChordAngle
  rw [ite_eq_right hg,max_eq_left hBA.le]

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity
