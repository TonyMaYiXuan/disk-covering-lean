module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepData.MapSound
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.GraphChecks
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks

@[expose] public section

namespace DiskCovering.N27.Classification.B16OneDeepCoverage

open B16OneDeepFinite B16OneDeepData

attribute [local irreducible] OneDeepGraph.family B16OneDeepMasks.actual clauses domains

theorem complete (w : Word) (G : Graph)
    (hG : G∈OneDeepGraph.family 9 (by decide)) (hv : admissible w G=true) :
    ∃ i : Fin 7417,i∈domains w ∧ (clauses i).word=w ∧ (clauses i).supported G=true := by
  have accepted : G ∈ B16OneDeepMasks.graphs := by
    unfold B16OneDeepMasks.graphs
    exact hG
  exact B16OneDeepMasks.complete B16OneDeepMasks.actual B16OneDeepMasks.GraphChecks.each
    B16OneDeepMasks.WordChecks.each domain_words w G accepted hv

end DiskCovering.N27.Classification.B16OneDeepCoverage
