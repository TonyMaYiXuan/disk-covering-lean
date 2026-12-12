module

public import DiskCovering.N26.Lower.B16.CoreArea.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.DoubleArea.Residual.B16DoubleArea
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform CoreArea.Residual.B16CoreArea
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def swapDeep : Center ≃ Center := Equiv.swap 24 25

def swapped (fs : List (Finset Center)) := fs.map (fun f => f.image swapDeep)

private theorem swap_pin (i : Anchor) : swapDeep (modCenter i.val)=modCenter i.val := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro e <;> have h := congrArg Fin.val e <;>
    simp [modCenter,Nat.mod_eq_of_lt (show i.val<26 by omega)] at h <;> omega

private def withSwappedDeep {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : List (Finset Center)}
    (T : RealizationOf D fs) : RealizationOf D (swapped fs) where
  arc := T.arc
  forward := T.forward
  label := T.label ∘ swapDeep
  outer := fun i => by simpa only [Function.comp_apply,swap_pin] using T.outer i
  faces := by
    intro s hs
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    obtain ⟨t,ht⟩ := T.faces f hf
    refine ⟨t,?_⟩
    intro q hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    simpa only [Function.comp_apply,swapDeep,Equiv.swap_apply_self] using ht v hv

/-- Every checked dual rules out either choice of the two deep names in the
actual diagram. The face witness, the outer switches and their order are preserved. -/
theorem rejects {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : List (Finset Center)}
    (p : CoreArea.Residual.B16CoreArea.Price) (ok : p.check=true) (T : RealizationOf D fs) (cap : R≤workingUpper) :
    present p.packet fs≠true ∧ present p.packet (swapped fs)≠true :=
  ⟨fun h => CoreArea.Residual.B16CoreArea.sound p ok T h cap,
    fun h => CoreArea.Residual.B16CoreArea.sound p ok (withSwappedDeep T) h cap⟩

open Exact.Certificate.CompactStream

def windowPackets (code : Payload) := (parse code (readList (readList Uniform.Residual.B16Uniform.three))).getD []

def windowValid (code : Payload) : Bool :=
  match parse code (readList (readList Uniform.Residual.B16Uniform.three)) with
  | none => false
  | some rows => rows.all fun fs => !Ring.Residual.B16Ring.Metric.consistent fs

theorem badWindow (code : Payload) (ok : windowValid code=true)
    (ws : List (Finset Center)) (mem : ws∈windowPackets code) : Ring.Residual.B16Ring.Metric.consistent ws=false := by
  cases h : parse code (readList (readList Uniform.Residual.B16Uniform.three)) with
  | none => simp [windowValid,h] at ok
  | some rows =>
    have each : rows.all (fun fs => !Ring.Residual.B16Ring.Metric.consistent fs)=true := by simpa [windowValid,h] using ok
    have no := List.all_eq_true.mp each ws (by simpa [windowPackets,h] using mem)
    simpa using no

def windowFits (ws fs : List (Finset Center)) := ws.all (fun f => decide (f∈fs))

private theorem windowWithout {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    {fs ws : List (Finset Center)} (T : RealizationOf D fs) (cap : R≤workingUpper)
    (bad : Ring.Residual.B16Ring.Metric.consistent ws=false) : windowFits ws fs≠true := by
  intro hit
  have S : RealizationOf D ws :=
    ⟨T.arc,T.forward,T.label,T.outer,fun f mem =>
      T.faces f (of_decide_eq_true (List.all_eq_true.mp hit f mem))⟩
  exact Bool.noConfusion (bad.symm.trans (Ring.Residual.B16Ring.Metric.actual_consistent S cap))

theorem windowRejects {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    {fs ws : List (Finset Center)} (T : RealizationOf D fs) (cap : R≤workingUpper)
    (bad : Ring.Residual.B16Ring.Metric.consistent ws=false) :
    windowFits ws fs≠true ∧ windowFits ws (swapped fs)≠true :=
  ⟨windowWithout T cap bad,windowWithout (withSwappedDeep T) cap bad⟩

end DiskCovering.N26.Lower.B16.DoubleArea.Residual.B16DoubleArea
