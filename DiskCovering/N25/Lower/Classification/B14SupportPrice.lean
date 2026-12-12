module

public import DiskCovering.N25.Lower.Residual.CentralSevenCapacity

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B14SupportPrice

open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity
abbrev Certificate := DiskCovering.Energy.SupportCapacity.TangentCertificate.Certificate

structure ThreeLines where
  single : Certificate
  double : Certificate
  distinct : Certificate

def valid (s : Certificate) (kind : BasicKind) (p q : ℚ) : Bool :=
  decide (s.kind=kind ∧ s.intercept=p ∧ s.price=q) &&
    DiskCovering.Energy.SupportCapacity.TangentCertificate.check DiskCovering.N25.Lower.Classification.AngularCaps.upper Residual.CapacityWheel.arcCap s

def check (d : ThreeLines) : Bool :=
  valid d.single .F (9647613/50000000) (50297/50000) &&
    valid d.double .G (25508141/100000000) (50297/50000) &&
    valid d.distinct .F (10066211/50000000) (56491/50000)

theorem valid_sound {s : Certificate} {k : BasicKind} {p q : ℚ} (h : valid s k p q = true)
    {a : ℝ} (ha : a ∈ physicalDomain Residual.Capacity.upper) :
    basicCapacity k Residual.Capacity.upper a ≤ (p : ℝ)-(q : ℝ)*a := by
  have hc := Bool.and_eq_true_iff.mp h
  obtain ⟨hk,hp,hq⟩ := of_decide_eq_true hc.1
  have hb := DiskCovering.Energy.SupportCapacity.TangentCertificate.sound hc.2 Residual.Capacity.upper_sq Residual.CentralSevenCapacity.maxArc_le ha
  simpa only [hk,hp,hq,Residual.Capacity.upper] using hb

theorem lines {d : ThreeLines} (h : check d=true) {a : ℝ} (ha : a∈physicalDomain Residual.Capacity.upper) :
    F Residual.Capacity.upper a ≤ 9647613/50000000-(50297/50000)*a ∧
    G Residual.Capacity.upper a ≤ 25508141/100000000-(50297/50000)*a ∧
    F Residual.Capacity.upper a ≤ 10066211/50000000-(56491/50000)*a := by
  have hc := h
  simp only [check,Bool.and_eq_true] at hc
  exact ⟨by simpa using valid_sound hc.1.1 ha,
    by simpa using valid_sound hc.1.2 ha,
    by simpa using valid_sound hc.2 ha⟩

end DiskCovering.N25.Lower.Classification.B14SupportPrice
