module

public import DiskCovering.N27.Lower.B14.Classification.B14ActualAngles
public import DiskCovering.N27.Lower.B14.Residual.B14AllSources

@[expose] public section

/-! The fourteen checked network certificates exclude the actual B14
nine-shell branch, retaining the same real centers, anchors and faces. -/
namespace DiskCovering.N27.Classification.NineShellLabels
open DiskCovering.N27.Residual
open DiskCovering.Exact.CyclicAngleTransport
noncomputable section

variable {R : ℝ}

/-- The physical and angular inputs of the certificate selected by the original source key. -/
structure SourceInput (C : ActualCompetitor R) (source : Fin 14) where
  reverseOwner : Bool
  placement : Placement C.siteCount
  gaps : Fin 14 → ℝ
  phase : ℝ
  rods : placement.FullPremises (B14AllSources.source source).geometry
    (fun i => reflect reverseOwner (C.centers i)) C.coveringRadius
  domain : B14Angle.Domain gaps
  anchors : ∀ i : Fin 14, placement.anchors i.val =
    (Real.cos (phase + B14Angle.angles gaps i), Real.sin (phase + B14Angle.angles gaps i))

theorem actual_certificate_input (C : ActualCompetitor R) (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : ∃ source, Nonempty (SourceInput C source) := by
  obtain ⟨source, base, shift, reverseShell, reverseOwner, hr⟩ :=
    actual_source_realization C hB hk
  let m := B14SupportGraph.transport source base shift reverseShell reverseOwner
  let d := B14SupportGraph.angleData
    (B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
  let p := (m.placement (placement C hB hk)).reflect reverseOwner
  let c := fun i => reflect reverseOwner (C.centers i)
  let g := fun i => gaps C hB (d.gap i)
  let φ := (d.sign : ℝ)*(anglePhase C hB + anglePrefix (gaps C hB) d.base)
  obtain ⟨_, _, hrods, hdomain, hanchors⟩ := hr
  have hrods' : p.FullPremises (B14AllSources.source source).geometry c C.coveringRadius := by
    rw [B14AllSources.source_geometry]
    exact hrods
  have hdomain' : B14Angle.Domain g := by
    simpa only [B14Angle.Domain, B14Angle.cap, Domain, angleCap] using hdomain
  have hanchors' : ∀ i : Fin 14, p.anchors i.val =
      (Real.cos (φ+B14Angle.angles g i), Real.sin (φ+B14Angle.angles g i)) := by
    intro i
    simpa only [p, m, d, g, φ, circle, B14Angle.angles, anglePrefix] using hanchors i
  exact ⟨source, ⟨⟨reverseOwner, p, g, φ, hrods', hdomain', hanchors'⟩⟩⟩

theorem SourceInput.excluded {C : ActualCompetitor R} {source : Fin 14}
    (input : SourceInput C source) : False :=
  B14Family.excluded (B14AllSources.source source) (B14AllSources.source_checked source)
    input.placement (fun i => reflect input.reverseOwner (C.centers i))
    C.radius_nonneg C.below_upper.le input.gaps input.domain input.phase input.anchors input.rods

theorem nine_shell_excluded (C : ActualCompetitor R) (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : False := by
  obtain ⟨_, ⟨input⟩⟩ := actual_certificate_input C hB hk
  exact input.excluded

end
end DiskCovering.N27.Classification.NineShellLabels
