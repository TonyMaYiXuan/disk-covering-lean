module

public import DiskCovering.N25.Lower.B16.Plane.Actual
public import DiskCovering.N25.Lower.Energy.ChordSinePlane

@[expose] public section

/-! The actual halfchord x and its principal phase y obey x=sin(πy).
Both the arcsine minorants and the sine upper tangents are directions
of this same inequality on the closed quarter circle. -/

namespace DiskCovering.N25.Lower.B16.Plane.Chord

structure Tip where
  lengthPrice : ℚ
  anglePrice : ℚ
  intercept : ℚ
  certificate : DiskCovering.N25.Lower.Energy.ChordSinePlane.Certificate
  deriving DecidableEq, Repr

def Tip.check (s : Tip) : Bool :=
  decide (0<s.lengthPrice ∧ s.lengthPrice*s.certificate.slope=2*s.anglePrice ∧
    s.lengthPrice*s.certificate.intercept=2*s.intercept) && DiskCovering.N25.Lower.Energy.ChordSinePlane.check s.certificate

theorem Tip.sound (s : Tip) (checked : s.check=true) {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
    (s.lengthPrice:ℝ)*x-(s.anglePrice:ℝ)*(Real.arcsin x/Real.pi)≤(s.intercept:ℝ) := by
  obtain ⟨facts,cert⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨pos,sl,ic⟩:=of_decide_eq_true facts
  have actual := DiskCovering.N25.Lower.Energy.ChordSinePlane.sound cert (u:=Real.arcsin x/Real.pi)
    (by have h:=DiskCovering.N25.Lower.Energy.ChordSinePlane.phase_mem (ℓ:=2*x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
        simpa only [DiskCovering.Energy.Analytic.ChordPhaseCertificate.value,show 2*x/2=x by ring] using h)
  rw [show Real.pi*(Real.arcsin x/Real.pi)=Real.arcsin x by field_simp [Real.pi_ne_zero],
      Real.sin_arcsin (by linarith [hx.1]) hx.2] at actual
  have paid:=mul_le_mul_of_nonneg_left actual (by exact_mod_cast pos.le : (0:ℝ)≤s.lengthPrice)
  have A : (s.lengthPrice:ℝ)*(s.certificate.slope:ℝ)=2*(s.anglePrice:ℝ) := by exact_mod_cast sl
  have B : (s.lengthPrice:ℝ)*(s.certificate.intercept:ℝ)=2*(s.intercept:ℝ) := by exact_mod_cast ic
  rw [mul_add, B] at paid
  rw [show (s.lengthPrice : ℝ) * ((s.certificate.slope : ℝ) * (Real.arcsin x / Real.pi)) =
    ((s.lengthPrice : ℝ) * (s.certificate.slope : ℝ)) * (Real.arcsin x / Real.pi) by ring, A] at paid
  linarith only [paid]

end DiskCovering.N25.Lower.B16.Plane.Chord
