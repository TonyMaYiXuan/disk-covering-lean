module

public import DiskCovering.N27.Lower.B16.OneDeep.Data.MapSound
public import DiskCovering.N27.Lower.B16.OneDeep.Masks.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepCoverage

open DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite Data.Classification.B16OneDeepData

attribute [local irreducible] DiskCovering.N27.Lower.Classification.OneDeepGraph.family Masks.Classification.B16OneDeepMasks.actual clauses domains

theorem complete (w : Word) (G : Graph)
    (hG : G∈DiskCovering.N27.Lower.Classification.OneDeepGraph.family 9 (by decide)) (hv : admissible w G=true) :
    ∃ i : Fin 7417,i∈domains w ∧ (clauses i).word=w ∧ (clauses i).supported G=true := by
  have accepted : G ∈ DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepMasks.graphs := by
    unfold DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepMasks.graphs
    exact hG
  exact DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepMasks.complete Masks.Classification.B16OneDeepMasks.actual Masks.Classification.B16OneDeepMasks.GraphChecks.each
    Masks.Classification.B16OneDeepMasks.WordChecks.each domain_words w G accepted hv

end DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepCoverage
