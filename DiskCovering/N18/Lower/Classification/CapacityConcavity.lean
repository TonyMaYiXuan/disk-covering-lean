module

public import DiskCovering.Energy.Graph.RadialArcPrice
public import DiskCovering.N18.Lower.Classification.Capacity

@[expose] public section

/-! Full-domain concavity of the original support capacities. The ordinary
F profile is shared. On the incident domain the second term in J is a
decreasing concave arccosine of a convex normalized radius. -/

namespace DiskCovering.N18.Lower.Classification.Capacity
open Root (arcCapA arcCapA_lt_sixth thresholdU thresholdU_lt_third thresholdU_pos)

open Set Energy.SupportCapacity
noncomputable section
private theorem mem_domain_iff (kind : Kind) (a : ℝ) :
    a ∈ domain kind ↔ a ∈ physicalDomain (thresholdU : ℝ) ∧
      a ≤ (arcCapA : ℝ) ∧ (kind = .J → radialT (thresholdU : ℝ) a ≤ 3) := by
  constructor
  · rintro ⟨ha0, haA, haSin, _, haJ⟩
    have harg : Real.pi * a ≤ Real.pi / 2 := by
      calc
        Real.pi * a ≤ Real.pi * (arcCapA : ℝ) := mul_le_mul_of_nonneg_left haA Real.pi_pos.le
        _ ≤ Real.pi * (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left arcCapA_lt_sixth.le Real.pi_pos.le
        _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have h := Real.arcsin_le_arcsin haSin
    rw [Real.arcsin_sin (by linarith [mul_nonneg Real.pi_pos.le ha0, Real.pi_pos]) harg] at h
    exact ⟨⟨ha0, (le_div_iff₀ Real.pi_pos).2 (by simpa [mul_comm] using h)⟩, haA, haJ⟩
  · rintro ⟨ha, haA, haJ⟩
    exact ⟨ha.1, haA, (Energy.SupportCapacity.ThirdRadius.trig_bounds thresholdU_pos thresholdU_lt_third ha).2.1,
      (Energy.SupportCapacity.ThirdRadius.radial_bounds thresholdU_pos thresholdU_lt_third ha).2.2.2.2, haJ⟩

private theorem domain_convex (kind : Kind) : Convex ℝ (domain kind) := by
  intro a ha b hb c d hc hd hcd
  obtain ⟨haPhys, haCap, haJ⟩ := (mem_domain_iff kind a).1 ha
  obtain ⟨hbPhys, hbCap, hbJ⟩ := (mem_domain_iff kind b).1 hb
  have ht := (Energy.SupportCapacity.ThirdRadius.radial_properties thresholdU_pos thresholdU_lt_third).1
  have hcap : c • a + d • b ∈ Iic (arcCapA : ℝ) :=
    (convex_Iic _) haCap hbCap hc hd hcd
  refine (mem_domain_iff kind _).2 ⟨ht.1 haPhys hbPhys hc hd hcd, hcap, ?_⟩
  intro hk
  have hc' := mul_le_mul_of_nonneg_left (haJ hk) hc
  have hd' := mul_le_mul_of_nonneg_left (hbJ hk) hd
  have h := ht.2 haPhys hbPhys hc hd hcd
  simp only [smul_eq_mul] at h ⊢
  linarith

private theorem F_eq (a : ℝ) : value .F a = Energy.SupportCapacity.F thresholdU a := by
  simp [value, scaledRadius, basicCapacity, profile, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span,
    radialT, outerRadius, radialRoot, one_div]

private theorem F_concave (kind : Kind) : ConcaveOn ℝ (domain kind) (value .F) :=
  ((Energy.SupportCapacity.ThirdRadius.concaveOn_capacity (kind := .F) (by simp [Energy.SupportCapacity.ThirdRadius.Admissible])
    thresholdU_pos thresholdU_lt_third).subset
      (fun a ha => ((mem_domain_iff kind a).1 ha).1) (domain_convex kind)).congr
        (fun a _ => (F_eq a).symm)

private def incidentArgument (a : ℝ) : ℝ := (radialT (thresholdU : ℝ) a - 1) / 2

private theorem incidentArgument_convex : ConvexOn ℝ (domain .J) incidentArgument := by
  have ht := (Energy.SupportCapacity.ThirdRadius.radial_properties thresholdU_pos thresholdU_lt_third).1.subset
    (fun a ha => ((mem_domain_iff .J a).1 ha).1) (domain_convex .J)
  refine ⟨ht.1, ?_⟩
  intro a ha b hb c d hc hd hcd
  have h := ht.2 ha hb hc hd hcd
  simp only [incidentArgument, smul_eq_mul] at h ⊢
  linarith

private theorem incidentArgument_mem {a : ℝ} (ha : a ∈ domain .J) :
    incidentArgument a ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hphys, _, htop⟩ := (mem_domain_iff .J a).1 ha
  have hlo := (Energy.SupportCapacity.ThirdRadius.radial_bounds thresholdU_pos thresholdU_lt_third hphys).2.2.2.2
  have hhi := htop rfl
  exact ⟨by dsimp [incidentArgument]; linarith, by dsimp [incidentArgument]; linarith⟩

private theorem incidentCapacity_concave :
    ConcaveOn ℝ (domain .J) (fun a => Real.arccos (incidentArgument a) / Real.pi) := by
  refine ⟨domain_convex .J, ?_⟩
  intro a ha b hb c d hc hd hcd
  have h := (Energy.Graph.RadialArcPrice.arccos_concaveOn.2
    (incidentArgument_mem ha) (incidentArgument_mem hb) hc hd hcd).trans
      (Real.arccos_le_arccos (incidentArgument_convex.2 ha hb hc hd hcd))
  simp only [smul_eq_mul] at h ⊢
  calc
    _ = (c * Real.arccos (incidentArgument a) + d * Real.arccos (incidentArgument b)) /
        Real.pi := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h Real.pi_pos.le

theorem actual_concavity : ConcavityGoal := by
  intro kind
  cases kind
  · exact F_concave .F
  · refine (((F_concave .J).add incidentCapacity_concave).smul
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)).congr fun a _ => ?_
    simp only [Pi.add_apply, smul_eq_mul]
    rw [Real.arccos]
    change (1 / 2 : ℝ) * (value .F a + (Real.pi / 2 - Real.arcsin (incidentArgument a)) /
      Real.pi) = value .J a
    unfold incidentArgument value
    change _ = (Real.arcsin ((scaledRadius a - 1)⁻¹) / Real.pi +
      1 / 2 - Real.arcsin ((radialT (thresholdU : ℝ) a - 1) / 2) / Real.pi) / 2
    field_simp [Real.pi_pos.ne']
    ring

end
end DiskCovering.N18.Lower.Classification.Capacity
