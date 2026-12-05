module

public import DiskCovering.N26.Lower.B16.K9.Linked.Recut
public import DiskCovering.N26.Lower.B16.K9.Signed.Model
public import DiskCovering.N26.Lower.B16.CorePaths.Catalog
public import DiskCovering.N26.Lower.B16.Caps.Incidence
meta import DiskCovering.N26.Lower.B16.K9.Linked.Recut
meta import DiskCovering.N26.Lower.B16.K9.Signed.Model
meta import DiskCovering.N26.Lower.B16.CorePaths.Catalog
meta import DiskCovering.N26.Lower.B16.Caps.Incidence

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineSigned
open Classification Classification.Uniform Classification.ActualCentral B16Ring
open CentralRootBlock TwoLayerBoundaryCount B16Caps.Fans B16UncappedWords

structure EndCase where
  word : List Nat
  need : Nat
  index : Nat

def endCases : List EndCase := [
  ⟨[0,0,2,2,2,2,2,2,4],171355938155421157219408489939468288,7510⟩,
  ⟨[4,2,2,2,2,2,2,0,0],10141823772435773716867827367936,7511⟩]

def EndCase.paid (e : EndCase) (fs : Metric.Faces) : Bool :=
  match B16CorePaths.certificates[e.index]? with | none => false | some p => p.fits fs

def EndCase.matches (e : EndCase) (w : List Nat) (c : Nat) :=
  e.word==w && includes e.need c

def EndCase.verified (e : EndCase) : Bool :=
  let fans := refinements e.word
  (List.finRange 512).all fun m => (B16Nine.cores m).all fun c =>
    !includes e.need c || fans.all (fun f =>
      let fs := network f c
      !fullDegrees fs || e.paid fs)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem endChecked : endCases.all EndCase.verified=true := by native_decide

theorem end_excluded {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (cap : R≤workingUpper) (e : EndCase) (listed : e∈endCases)
    (matchp : e.matches (word D A hb cut) (centralCode D A hb cut)=true) : False := by
  obtain ⟨name,core⟩ := Bool.and_eq_true_iff.mp matchp
  let A' := B16NineLinked.recut A cut
  let m := B16Nine.neighborMask (B16Nine.actualFaces A' s9)
  have mem : centralCode D A hb cut∈B16Nine.cores m := by
    rw [←B16NineLinked.actual_core A cut s9 hb]
    exact (B16Nine.classified A' s9 hm hb ten).1
  have ok := List.all_eq_true.mp endChecked _ listed
  have pass := List.all_eq_true.mp (List.all_eq_true.mp ok m (List.mem_finRange m)) _ mem
  simp only [core,Bool.not_true,Bool.false_or] at pass
  have inFan := B16Caps.Fans.in_domain D hb cap hm A full cut
  rw [←beq_iff_eq.mp name] at inFan
  have route := List.all_eq_true.mp pass _ inFan
  have degree := (B16Caps.Fans.necessary D A hm hb full cut cap ten (Or.inr s9)).2
  have ready : e.paid (network (fan D hb A full cut) (centralCode D A hb cut))=true := by
    simpa only [degree,Bool.not_true,Bool.false_or] using route
  obtain ⟨T,_⟩ := realization D A hb full cut cap hm (by omega)
  cases found : B16CorePaths.certificates[e.index]? with
  | none => simp [EndCase.paid,found] at ready
  | some p =>
    have pm := List.mem_of_getElem? found
    obtain ⟨b,_,inside⟩ := List.mem_flatMap.mp pm
    exact B16CorePaths.sound T p (B16CorePaths.valid_price b.code b.passed p inside)
      (by simpa only [EndCase.paid,found] using ready) cap

end DiskCovering.N26.Residual.B16NineSigned
