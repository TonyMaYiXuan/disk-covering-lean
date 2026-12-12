module

public import DiskCovering.N25.Lower.Residual.CapacityWheel
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! The original S7 tangent certificate, independently checked against the
actual radius and arc cap. It bounds the same capacity on the whole physical
arc interval, not only at the anchor. -/

namespace DiskCovering.N25.Lower.Residual.CentralSevenCapacity

open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity

def s7 : DiskCovering.Energy.SupportCapacity.TangentCertificate.Certificate := {
    kind := .F,
    anchor := (22013817333 / 500000000000), value := (353887175273 / 2500000000000), intercept := (813741 / 5000000), price := (48091 / 100000),
    sinAnchor := ⟨(68938139459920345016711 / 500000000000000000000000), (137876278919840690035863 / 1000000000000000000000000)⟩,
    cosAnchor := ⟨(49522472972157254077647 / 50000000000000000000000), (495224729721572540777691 / 500000000000000000000000)⟩,
    sinValue := ⟨(215097032470544693361457 / 500000000000000000000000), (43019406494108938672633 / 100000000000000000000000)⟩,
    root := ⟨(19539982121066432166421244243687571 / 100000000000000000000000000000000000), (1953998212106643216659348390837001 / 10000000000000000000000000000000000)⟩,
    radialProfileRoot := ⟨(41968799945512234627629501283243383 / 20000000000000000000000000000000000), (41968799945512234628015297022072537 / 20000000000000000000000000000000000)⟩ }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_check :
    DiskCovering.Energy.SupportCapacity.TangentCertificate.check Classification.AngularCaps.upper DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap s7 = true := by
  decide +kernel

noncomputable section

theorem maxArc_le : maxArc DiskCovering.N25.Lower.Residual.Capacity.upper ≤ (DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap : ℝ) := by
  have hsin := Classification.AngularCaps.sine_margin (0 : Fin 4)
  norm_num at hsin
  have hlo : (0 : ℝ)<(DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap : ℝ) := by
    exact_mod_cast (Classification.AngularCaps.finite_facts 0).1
  have hhi : (DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap : ℝ)<1/2 := by
    norm_num [DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap,Classification.AngularCaps.cap]
  have hu1 : DiskCovering.N25.Lower.Residual.Capacity.upper < 1 :=
    DiskCovering.Energy.SupportCapacity.radius_lt_one DiskCovering.N25.Lower.Residual.Capacity.upper_pos DiskCovering.N25.Lower.Residual.Capacity.upper_sq
  have h := (Real.arcsin_lt_iff_lt_sin
    (show DiskCovering.N25.Lower.Residual.Capacity.upper ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith [DiskCovering.N25.Lower.Residual.Capacity.upper_pos],hu1.le⟩)
    (show Real.pi*(DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)).2
        (by simpa [DiskCovering.N25.Lower.Residual.Capacity.upper,DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap] using hsin)
  unfold maxArc
  exact ((div_lt_iff₀ Real.pi_pos).2 (by nlinarith)).le

theorem line {a : ℝ} (ha : a ∈ physicalDomain DiskCovering.N25.Lower.Residual.Capacity.upper) :
    DiskCovering.N25.Lower.Residual.Capacity.basic .F a ≤ (813741/5000000 : ℝ)-(48091/100000)*a := by
  have h := DiskCovering.Energy.SupportCapacity.TangentCertificate.sound actual_check DiskCovering.N25.Lower.Residual.Capacity.upper_sq maxArc_le ha
  simpa [s7,DiskCovering.N25.Lower.Residual.Capacity.basic,DiskCovering.N25.Lower.Residual.Capacity.upper] using h

theorem budget :
    (7 : ℚ)*(813741/5000000)-(48091/100000)*(1-9*DiskCovering.N25.Lower.Residual.CapacityWheel.arcCap)<1 := by
  decide +kernel


end
end DiskCovering.N25.Lower.Residual.CentralSevenCapacity
