module

public import DiskCovering.N29.Lower.B15.TwoStepMark
public import DiskCovering.Geometry.Circle.EqualRadiusBisector

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm sqNorm_nonneg sqNorm_scale vsmul vsub)
open Geometry.Radial (sqDist_vsmul)
open Geometry.Basic.VectorAngle
noncomputable section

def halfChord (a b : Point) := Real.arcsin (length (vsub a b)/2)

/-- Exact product inequality on the physical perpendicular bisector, including
the endpoint of the closed unit lens and either side of its midpoint. -/
theorem product_ge {a b h : Point} (positive : 0≤cross a b)
    (tie : sqDist h a=sqDist h b) (cap : sqDist h a≤1) :
    (sqNorm h-1)*Real.sin (halfChord a b)≤
      length a*length b*Real.sin (angle a b+halfChord a b) := by
  let s:=length (vsub a b)/2
  let φ:=halfChord a b
  have sq : sqDist a b=4*s^2 := by
    dsimp only [s];rw [div_pow,length_sq];change sqDist a b=4*(sqDist a b/2^2);ring
  have zero : 0≤s:=div_nonneg (length_nonneg _) (by norm_num)
  have lens:=(Geometry.Circle.EqualRadiusBisector.conservation tie).1
  have one : s≤1 := by
    change 4*sqDist h a-sqDist a b=4*sqNorm (Geometry.Circle.EqualRadiusBisector.normal a b h) at lens
    rw [sq] at lens
    nlinarith only [cap,lens,sqNorm_nonneg (Geometry.Circle.EqualRadiusBisector.normal a b h),sq_nonneg (s-1)]
  have si : Real.sin φ=s:=Real.sin_arcsin (show -1≤s by linarith only [zero]) one
  have co : 0≤Real.cos φ:=Real.cos_arcsin_nonneg _
  have circ : (Real.cos φ)^2=1-s^2 := by
    have g:=Real.sin_sq_add_cos_sq φ;rw [si] at g;linarith only [g]
  let e:=sqNorm h-1-dot a b
  have bound : s*e≤Real.cos φ*cross a b := by
    rcases le_total 0 e with h0|h0
    · have bound:=(Geometry.Circle.EqualRadiusBisector.radial tie cap).1 h0
      change sqDist a b*e^2≤(4-sqDist a b)*(cross a b)^2 at bound
      apply (sq_le_sq₀ (mul_nonneg zero h0) (mul_nonneg co positive)).mp
      rw [sq] at bound
      rw [mul_pow,mul_pow,circ];nlinarith only [bound]
    · exact (mul_nonpos_of_nonneg_of_nonpos zero h0).trans (mul_nonneg co positive)
  have expand : length a*length b*Real.sin (angle a b+φ)=cross a b*Real.cos φ+dot a b*s := by
    rw [Real.sin_add,si]
    linear_combination -Real.cos φ*Geometry.Basic.VectorAngle.cross_eq_of_nonneg positive - s*Geometry.Basic.VectorAngle.gram a b
  change (sqNorm h-1)*Real.sin φ≤_
  rw [expand,si]
  dsimp only [e] at bound
  linarith only [bound]

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def Product (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) : Prop :=
  ∀ i : O,let a:=outer D hb i;let b:=outer D hb (i+1)
    (((Root.cap:ℝ)⁻¹)^2-1)*Real.sin (halfChord a b)≤
      length a*length b*Real.sin (angle a b+halfChord a b)

/-- Both owner positions, their actual common rim handover, the positive
orientation and the true scale 1/r are taken from the same physical patch. -/
theorem physical_product (M : CappedMinimum 29 n r d) (rp : 0<r) (cap : r≤(Root.cap:ℝ))
    {hb : (positiveOwners d).card=15} {A : Full D Q v o} (measured : Measured A) :
    Product D hb := by
  intro i
  let a:=outer D hb i
  let b:=outer D hb (i+1)
  let h:=switchPoint D.turns (slot hb i)
  let H:=vsmul r⁻¹ h
  have real:=measured.anchor (slot hb i)
  have tie : sqDist H a=sqDist H b := by
    simp only [H,a,b,outer,center,sqDist_vsmul]
    apply congrArg (r⁻¹^2*·)
    have ids : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
    have same := real.2.1
    rw [ids] at same
    exact same
  have bound : sqDist H a≤1 := by
    change sqDist (vsmul r⁻¹ h) (vsmul r⁻¹ (d (ownerAt D hb i)))≤1
    rw [sqDist_vsmul];exact (mul_le_mul_of_nonneg_left real.2.2 (sq_nonneg _)).trans_eq (by field_simp [rp.ne'])
  have actual:=product_ge (ray_positive M rp i).le tie bound
  have normH : sqNorm H=r⁻¹^2 := by
    change sqNorm (vsmul r⁻¹ h)=_
    rw [sqNorm_scale,show sqNorm h=1 from real.1,mul_one]
  have minQ : (Root.cap:ℝ)⁻¹≤r⁻¹ := (inv_le_inv₀ (by norm_num [Root.cap]) rp).mpr cap
  have non : 0≤Real.sin (halfChord a b) := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arcsin_nonneg.mpr (div_nonneg (length_nonneg _) (by norm_num)))
    ((Real.arcsin_le_pi_div_two _).trans (by linarith only [Real.pi_pos]))
  rw [normH] at actual
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_left₀ (by norm_num [Root.cap]) minQ 2) 1) non).trans actual

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
