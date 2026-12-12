module

public import DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput
public import DiskCovering.N23.Lower.Geometry.EarJointGeometry
public import DiskCovering.Energy.SupportCapacity.SupportCapacityLength

@[expose] public section

/-! The original adjacent supporting plane can be reused after the lens
has placed the SAME shared endpoint beyond radius 1/3.  Its two numerical
shared-arc arguments are then fixed to a previously checked physical arc;
they are auxiliary radial lower bounds, not new responsibility owners.
Only the remaining five original charge arcs consume the original resource. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open scoped BigOperators
noncomputable section

def anchor : ℝ := (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side.anchor : ℝ)
def eta : ℝ := (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate.normal.eta : ℝ)

theorem anchor_mem : anchor∈physicalDomain U := by
  have h:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side_checked
  exact ⟨h.1,h.2.le⟩

theorem eta_mem : eta∈Set.Icc (0 : ℝ) (3/10) :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem
    (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check_facts DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate_checked).1

/-- Coordinate order is c2,c3,c4,x0,x1,y0,y1 for the actual cycle
P0,P1,N2,N3,N4.  The two P-P slots are replaced only inside this bound. -/
def virtualArcs (a : Fin 7→ℝ) : Fin 7→ℝ :=
  ![a 1,a 2,a 0,a 6,a 5,anchor,anchor]

def sharedCapacity (a : Fin 7→ℝ) : ℝ :=
  pricedEnvelope .E U eta (a 0)+pricedEnvelope .E U eta (a 1)+
    pricedEnvelope .E U eta (a 2)+
    joint eta (max (a 2) (a 5)) anchor+
    joint eta (max (a 0) (a 6)) anchor

theorem virtualArcs_mem {a : Fin 7→ℝ} (ha : ∀i,a i∈physicalDomain U) :
    ∀i,virtualArcs a i∈physicalDomain U := by
  intro i
  fin_cases i <;> first | exact ha _ | exact anchor_mem

theorem sharedCapacity_eq (a : Fin 7→ℝ) :
    sharedCapacity a=DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.capacity eta (virtualArcs a) := by
  change _ = pricedEnvelope .E U eta (a 1)+pricedEnvelope .E U eta (a 2)+
    pricedEnvelope .E U eta (a 0)+
    joint eta (max (a 0) (a 6)) (max anchor anchor)+
    joint eta (max (a 2) (a 5)) (max anchor anchor)
  rw [max_self]
  unfold sharedCapacity
  ring

/-- The replacement is justified by the actual shared point's norm.
The opposite endpoint keeps its original paired arc and actual phase. -/
theorem viewShare_le_anchorChord {p q : Point} {a u : ℝ}
    (ha : a∈physicalDomain U) (hp : U*X a≤length p)
    (hq : (1/3 : ℝ)<length q)
    (hsin : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q≤commonChord a anchor u := by
  apply DiskCovering.N23.Lower.Geometry.EarJointGeometry.viewShare_le_commonChord ha anchor_mem hp _ hsin
  exact (DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput.old_side_radius_lt_third.trans hq).le

theorem anchorChord_le_envelope {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    commonChord a anchor u≤joint eta a anchor+eta*u := by
  have h:=commonChord_le_envelope eta_mem ha anchor_mem hu
  linarith only [h]

/-- A five-charge resource in the smaller-span branch supplies more
than the old seven-slot supporting plane requires.  All phase terms keep
their original multiplicities, one per normal or patch face. -/
theorem small_budget_strict (hA : maxArc U≤(gapCap : ℝ))
    {a : Fin 7→ℝ} {δ phaseTotal : ℝ}
    (ha : ∀i,a i∈physicalDomain U)
    (hresource : 1-5*(gapCap : ℝ)-δ≤a 0+a 1+a 2+a 5+a 6)
    (hδcut : δ≤13/50) (hphase : phaseTotal≤2) :
    sharedCapacity a+eta*phaseTotal<1 := by
  have hconstant : 1-7*(gapCap : ℝ)≤1-5*(gapCap : ℝ)-13/50+2*anchor := by
    norm_num [gapCap,anchor,DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side]
  have hsum : (∑i : Fin 7,virtualArcs a i)=a 0+a 1+a 2+a 5+a 6+2*anchor := by
    simp only [virtualArcs,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.isValue]
    ring
  have hslots : 1-7*(gapCap : ℝ)≤∑i : Fin 7,virtualArcs a i := by
    rw [hsum]
    linarith only [hresource,hδcut,hconstant]
  rw [sharedCapacity_eq]
  exact DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.budget_strict
    DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate_checked hA (virtualArcs_mem ha) hslots hphase

/-- The larger-span branch needs only this elementary E bound.  Its
strictness comes from each patch angle, so no strict inverse-sine API is
needed here.  No old 17 r^2 curvature condition is used. -/
theorem normal_le_sixth {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u≤1/6 := by
  have hT : 3<radialT U a:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hs0 : 0≤Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos,hu.1]) (by nlinarith [Real.pi_pos,hu.2])
  have hl : 2*Real.sin (Real.pi*u)∈Set.Icc (0 : ℝ) 2 :=
    ⟨by positivity,by linarith [Real.sin_le_one (Real.pi*u)]⟩
  have hprof:=lengthE_le_profile hT hl
  rw [lengthCapacity_at_chord .E (radialT U a) hu] at hprof
  have harg : 1/(radialT U a-1)≤(1/2 : ℝ) :=
    (div_le_iff₀ (show 0<radialT U a-1 by linarith)).mpr (by linarith)
  have hasin:=Real.arcsin_le_arcsin harg
  have hhalf : Real.arcsin (1/2 : ℝ)=Real.pi/6 := by
    rw [←Real.sin_pi_div_six,Real.arcsin_sin
      (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi/6)
      (by linarith [Real.pi_pos] : Real.pi/6≤Real.pi/2)]
  rw [hhalf] at hasin
  have hfinal : profile 1 1 (radialT U a)≤(1/6 : ℝ) := by
    unfold profile
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [hasin])
  exact hprof.trans hfinal

end
end DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice
