module

public import DiskCovering.N22.Lower.Residual.ActualInnerEar
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGates.Band0
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGates.Band1
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGates.Band2
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGates.Band3
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGates.Band4
public import DiskCovering.N22.Lower.Residual.InnerEarGates.TailBounds

@[expose] public section

/-! Every actual D3 inner ear is excluded on its whole witness-radius domain.
Five closed bands and the unbounded tail cover the actual same-face witness.
No ear angle, energy or external numerical premise is accepted here. -/

namespace DiskCovering.N22.Classification

open Residual RectangleGate RectanglePrimitives InnerEarGates
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem inner_ear_tail_free_line (i : Fin C.cycle.length) :
    C.earEdgeNet i+(7/10 : ℝ)*C.earEdgeArc i≤(Tail.intercept : ℝ) := by
  have he0 := Tail.free_bound (C.earEdgeArc_physical i) (C.earEndpointGeometry (i,0))
  have he1 := Tail.free_bound (C.earEdgeArc_physical i) (C.earEndpointGeometry (i,1))
  rw [C.earEndpointGeometry_angle] at he0 he1
  have hn := C.edge_net_le_endpoints i
  change C.earEdgeNet i≤(C.endpointAngle (i,0)+C.endpointAngle (i,1))/2 at hn
  linarith

variable {C}

theorem InnerEarGeometry.tail_angle {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (hs : (8/5 : ℝ)≤E.witnessRadius) (e : C.Endpoint)
    (he : e.1=C.previous o ∨ e.1=o) : E.innerAngle e≤(Tail.cap.upper : ℝ) := by
  have hcontact : sqDist (normalizeU E.witness) (normalizeU (C.endpointPoint e))≤1 := by
    have hswap : sqDist (normalizeU E.witness) (normalizeU (C.endpointPoint e))=
        sqDist (normalizeU (C.endpointPoint e)) (normalizeU E.witness) := by
      dsimp [sqDist]
      ring
    rw [hswap]
    exact E.normalized_contact e he
  have hs' : ((8/5 : ℚ):ℝ)≤length (normalizeU E.witness) := by
    norm_num [InnerEarGeometry.witnessRadius] at hs ⊢
    exact hs
  exact ballCheck_sound (8/5) 1 0 Tail.cap Tail.cap_checked hs'
    (C.normalized_endpoint_positive e) (fun hm => by simp [Tail.cap] at hm)
    (by simpa using hcontact)

theorem InnerEarGeometry.tail_impossible {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7)
    (hs : (8/5 : ℝ)≤E.witnessRadius) : False := by
  have hl := E.tail_angle hs (C.previous o,0) (Or.inl rfl)
  have hr := E.tail_angle hs (o,1) (Or.inr rfl)
  have hnet := E.net_le hB hk
  have hear : C.earEdgeNet (C.previous o)+C.earEdgeNet o≤(Tail.cap.upper : ℝ) := by
    linarith
  exact InnerEarBudget.tail_impossible hk (C.previous o) o (C.previous_ne_self o)
    C.earEdgeArc C.earEdgeNet (7/10) (Tail.intercept : ℝ) (Tail.cap.upper : ℝ)
    (by norm_num) C.one_le_sum_earEdgeNet (C.earEdgeArc_sum_lower hB hk hK)
    (C.earEdgeArc_le_cap _) (C.earEdgeArc_le_cap _)
    (fun i _ _ => C.inner_ear_tail_free_line i) hear Tail.strict_budget

theorem InnerEarGeometry.impossible {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7) : False := by
  have hpos := E.radius_pos hB hk
  by_cases h0 : E.witnessRadius≤1/2
  · apply E.band_impossible hB hk hK Band0.certificate Band0.checked _ Band0.strict_budget
    constructor <;> norm_num [Band0.certificate] <;> linarith
  · by_cases h1 : E.witnessRadius≤3/4
    · apply E.band_impossible hB hk hK Band1.certificate Band1.checked _ Band1.strict_budget
      constructor <;> norm_num [Band1.certificate] <;> linarith
    · by_cases h2 : E.witnessRadius≤1
      · apply E.band_impossible hB hk hK Band2.certificate Band2.checked _ Band2.strict_budget
        constructor <;> norm_num [Band2.certificate] <;> linarith
      · by_cases h3 : E.witnessRadius≤5/4
        · apply E.band_impossible hB hk hK Band3.certificate Band3.checked _ Band3.strict_budget
          constructor <;> norm_num [Band3.certificate] <;> linarith
        · by_cases h4 : E.witnessRadius≤8/5
          · apply E.band_impossible hB hk hK Band4.certificate Band4.checked _ Band4.strict_budget
            constructor <;> norm_num [Band4.certificate] <;> linarith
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
  unfold Residual.CountClassification.Survives at hc
  have hK : C.K=7 := by omega
  rcases C.fourteen_seven_inner_ear_or_full_wheel hB hk with hear | hwheel
  · obtain ⟨o,f,hfilling,hf⟩ := hear
    exact (C.d3_inner_ear_impossible hB hk hK o f hf).elim
  · exact hwheel

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Classification
