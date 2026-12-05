module

public import DiskCovering.N24.Lower.B16.PhaseFrames.Catalog

@[expose] public section

namespace DiskCovering.N24.B16.PhaseOriginal
open PhaseNetwork PhaseFrameBindings PhaseDomain

/-- Each of the five physical phase networks excludes every placement at its original
switches satisfying all its original rod inequalities. -/
theorem excludes {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (i : Fin 5) (z : V → Point)
    (ha : ∀ k,z (port k)=Energy.BoundaryResponse.circlePoint (PathExclusion.switchTurn D hb k))
    (hr : ∀ k : Fin (net i).rods.size,sqDist (z (points (net i) k).1) (z (points (net i) k).2)≤D.rho^2) :
    False := by
  obtain ⟨c,hc,wc,ic,hp,ok⟩:=projected D hb hu i
  obtain ⟨w,hw⟩:=lookup PhaseFrames.accepted hc
  obtain ⟨labels,frame⟩:=Bool.and_eq_true_iff.mp hw
  obtain ⟨nw,ni⟩:=of_decide_eq_true labels
  have eq : w.source=i := id_injective _ _ (nw.symm.trans (wc.trans (grid_id i).1))
    (ni.symm.trans (ic.trans (grid_id i).2))
  apply refutes_original D hb c (net i) ok (net_ok i) hu hp z ha hr
  intro h
  cases hf : w.tangent with
  | none => simp [hf,h] at frame
  | some f =>
    have hf' : PhaseTransfer.check (net i) (modes i) c f=true := by
      simpa [hf,h,eq] using frame
    exact PhaseTransfer.sound D hb hu (net i) (modes i) (modes_ok i) c f hf' hp

end DiskCovering.N24.B16.PhaseOriginal
