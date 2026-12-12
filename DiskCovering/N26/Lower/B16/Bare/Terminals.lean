module

public import DiskCovering.N26.Lower.B16.Bare.PriceTable
public import DiskCovering.N26.Lower.B16.Bare.SignedTable

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def accepted (e : Name) : Bool :=
  let w := e.2
  match e.1 with
  | 0 => w==List.replicate 8 2
  | 1 => PentagonWords.Residual.B16PentagonWords.explicitWords.contains w
  | 2 => ReflectedWords.Residual.B16ReflectedWords.words.contains w
  | 3 => Ring.Residual.B16Ring.rejected.contains (wordPins w)
  | 4 => Spatial.Residual.B16Spatial.excluded.contains (wordPins w)
  | 5 => !Ring.Residual.B16Ring.Metric.consistent (bare w)
  | 6 => pricedWord w || signedFits w
  | 7 => true
  | _ => false

theorem use_terminal {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (uncap : IsEmpty (OwnerFace D.center)) (cap : R≤workingUpper) (e : Name)
    (w : word D A hb cut=e.2) (pass : accepted e=true) : Nonempty (CandidateMap D) ∨ e.1=7 := by
  obtain ⟨k,t⟩ := e
  change word D A hb cut=t at w
  subst t
  match k with
  | 0 => exact .inl (constant_forces D A hb hm cut s8 ten full uncap cap (beq_iff_eq.mp pass))
  | 1 => exact False.elim (PentagonWords.Residual.B16PentagonWords.actual_excluded D A hm hb cut s8 ten full uncap cap (List.contains_iff_mem.mp pass))
  | 2 => exact False.elim (ReflectedWords.Residual.B16ReflectedWords.actual_excluded D A hm hb cut s8 ten full uncap cap (List.contains_iff_mem.mp pass))
  | 3 =>
    have no := Ring.Residual.B16Ring.actual_word_excluded D A hb (by omega) cut cap
    exact False.elim (no (by simpa only [←pins_eq] using List.contains_iff_mem.mp pass))
  | 4 =>
    have no := Spatial.Residual.B16Spatial.actual_excluded D A hb (by omega) cut cap
    exact False.elim (no (by simpa only [←pins_eq] using List.contains_iff_mem.mp pass))
  | 5 =>
    obtain ⟨T⟩ := actual_bare D A hb cut s8 full uncap
    have bad : Ring.Residual.B16Ring.Metric.consistent (bare (word D A hb cut))=false := by simpa [accepted] using pass
    exact False.elim (Bool.noConfusion (bad.symm.trans (Ring.Residual.B16Ring.Metric.actual_consistent T cap)))
  | 6 =>
    rcases Bool.or_eq_true_iff.mp pass with simple|signed
    · exact False.elim (price_excludes D A hm hb cut s8 ten full uncap cap simple)
    · exact False.elim (signed_excluded D A hm hb cut s8 ten full cap signed)
  | 7 => exact Or.inr rfl
  | _+8 => simp [accepted] at pass

end DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
