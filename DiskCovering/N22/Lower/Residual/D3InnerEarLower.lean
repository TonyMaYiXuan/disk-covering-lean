module

public import DiskCovering.N22.Lower.Residual.ActualInnerEar
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band00
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band01
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band02
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band03
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band04
public import DiskCovering.N22.Lower.Residual.InnerEarGates.TailBounds

@[expose] public section

/-! Every actual D3 inner ear is excluded on its whole witness-radius domain.
Five closed bands and the unbounded tail cover the actual same-face witness.
No ear angle, energy or external numerical premise is accepted here. -/

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover)
open Root (radius_pos)
open DiskCovering.Geometry.Basic (length)

open Compact.RectangleGate Compact.RectanglePrimitives
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (FullWheel K actual_scalar_census fourteen_seven_inner_ear_or_full_wheel previous previous_ne_self)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem inner_ear_tail_free_line (i : Fin C.cycle.length) :
    (earEdgeNet C) i+(7/10 : ℝ)*(earEdgeArc C) i≤(InnerEarGates.Tail.intercept : ℝ) := by
  have he0 := InnerEarGates.Tail.free_bound ((earEdgeArc_physical C) i) ((earEndpointGeometry C) (i,0))
  have he1 := InnerEarGates.Tail.free_bound ((earEdgeArc_physical C) i) ((earEndpointGeometry C) (i,1))
  rw [(earEndpointGeometry_angle C)] at he0 he1
  have hn := (edge_net_le_endpoints C) i
  change (earEdgeNet C) i≤((endpointAngle C) (i,0)+(endpointAngle C) (i,1))/2 at hn
  linarith

variable {C}

theorem InnerEarGeometry.tail_angle {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (hs : (8/5 : ℝ)≤E.witnessRadius) (e : (Endpoint C))
    (he : e.1=C.previous o ∨ e.1=o) : E.innerAngle e≤(InnerEarGates.Tail.cap.upper : ℝ) := by
  have hcontact : sqDist (normalizeU E.witness) (normalizeU ((endpointPoint C) e))≤1 := by
    have hswap : sqDist (normalizeU E.witness) (normalizeU ((endpointPoint C) e))=
        sqDist (normalizeU ((endpointPoint C) e)) (normalizeU E.witness) := by
      dsimp [sqDist]
      ring
    rw [hswap]
    exact E.normalized_contact e he
  have hs' : ((8/5 : ℚ):ℝ)≤length (normalizeU E.witness) := by
    norm_num [InnerEarGeometry.witnessRadius] at hs ⊢
    exact hs
  exact ballCheck_sound (8/5) 1 0 InnerEarGates.Tail.cap InnerEarGates.Tail.cap_checked hs'
    ((normalized_endpoint_positive C) e) (fun hm => by simp [InnerEarGates.Tail.cap] at hm)
    (by simpa using hcontact)

theorem InnerEarGeometry.tail_impossible {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7)
    (hs : (8/5 : ℝ)≤E.witnessRadius) : False := by
  have hl := E.tail_angle hs (C.previous o,0) (Or.inl rfl)
  have hr := E.tail_angle hs (o,1) (Or.inr rfl)
  have hnet := E.net_le hB hk
  have hear : (earEdgeNet C) (C.previous o)+(earEdgeNet C) o≤(InnerEarGates.Tail.cap.upper : ℝ) := by
    linarith
  exact DiskCovering.N22.Lower.Residual.InnerEarBudget.tail_impossible hk (C.previous o) o (C.previous_ne_self o)
    (earEdgeArc C) (earEdgeNet C) (7/10) (InnerEarGates.Tail.intercept : ℝ) (InnerEarGates.Tail.cap.upper : ℝ)
    (by norm_num) (one_le_sum_earEdgeNet C) ((earEdgeArc_sum_lower C) hB hk hK)
    ((earEdgeArc_le_cap C) _) ((earEdgeArc_le_cap C) _)
    (fun i _ _ => (inner_ear_tail_free_line C) i) hear InnerEarGates.Tail.strict_budget

theorem InnerEarGeometry.impossible {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7) : False := by
  have hpos := E.radius_pos hB hk
  by_cases h0 : E.witnessRadius≤1/2
  · apply E.band_impossible hB hk hK Compact.InnerEarGates.Band0.certificate Compact.InnerEarGates.Band0.checked _ Compact.InnerEarGates.Band0.strict_budget
    constructor <;> norm_num [Compact.InnerEarGates.Band0.certificate] <;> linarith
  · by_cases h1 : E.witnessRadius≤3/4
    · apply E.band_impossible hB hk hK Compact.InnerEarGates.Band1.certificate Compact.InnerEarGates.Band1.checked _ Compact.InnerEarGates.Band1.strict_budget
      constructor <;> norm_num [Compact.InnerEarGates.Band1.certificate] <;> linarith
    · by_cases h2 : E.witnessRadius≤1
      · apply E.band_impossible hB hk hK Compact.InnerEarGates.Band2.certificate Compact.InnerEarGates.Band2.checked _ Compact.InnerEarGates.Band2.strict_budget
        constructor <;> norm_num [Compact.InnerEarGates.Band2.certificate] <;> linarith
      · by_cases h3 : E.witnessRadius≤5/4
        · apply E.band_impossible hB hk hK Compact.InnerEarGates.Band3.certificate Compact.InnerEarGates.Band3.checked _ Compact.InnerEarGates.Band3.strict_budget
          constructor <;> norm_num [Compact.InnerEarGates.Band3.certificate] <;> linarith
        · by_cases h4 : E.witnessRadius≤8/5
          · apply E.band_impossible hB hk hK Compact.InnerEarGates.Band4.certificate Compact.InnerEarGates.Band4.checked _ Compact.InnerEarGates.Band4.strict_budget
            constructor <;> norm_num [Compact.InnerEarGates.Band4.certificate] <;> linarith
          · exact E.tail_impossible hB hk hK (le_of_lt (lt_of_not_ge h4))

variable (C)

/-- Arbitrary actual consecutive inner-ear face, at the candidate upper
radius.  Membership in a separately assumed ear domain is unnecessary. -/
theorem d3_inner_ear_impossible (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7)
    (o : Fin C.cycle.length) (f : D.Face)
    (hf : f.val={C.cycle.vertex (C.previous o),C.cycle.vertex o,
      C.cycle.vertex (finRotate C.cycle.length o)}) : False :=
  (InnerEarGeometry.ofFace C o f hf).impossible hB hk hK

/-- Thus the true B=14, k=7 parent has all seven actual central faces.
The origin site and the original cycle labels are unchanged. -/
theorem fourteen_seven_full_wheel (hB : D.B=14) (hk : C.cycle.length=7) : C.FullWheel := by
  have hc := C.actual_scalar_census
  unfold DiskCovering.N22.Lower.Residual.CountClassification.Survives at hc
  have hK : C.K=7 := by omega
  rcases C.fourteen_seven_inner_ear_or_full_wheel hB hk with hear | hwheel
  · obtain ⟨o,f,hfilling,hf⟩ := hear
    exact ((d3_inner_ear_impossible C) hB hk hK o f hf).elim
  · exact hwheel

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Residual.Classification
