module

public import DiskCovering.N26.Lower.B16.K9.Signed.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.Signed.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.Signed.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.Signed.Last

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring
open Exact.Certificate.CompactStream DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def blocks : List (Subtype (fun d : Payload => checked d=true)) := [
  ⟨Blocks.Residual.B16NineSigned.Block000.data,Blocks.Residual.B16NineSigned.Block000.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block001.data,Blocks.Residual.B16NineSigned.Block001.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block002.data,Blocks.Residual.B16NineSigned.Block002.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block003.data,Blocks.Residual.B16NineSigned.Block003.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block004.data,Blocks.Residual.B16NineSigned.Block004.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block005.data,Blocks.Residual.B16NineSigned.Block005.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block006.data,Blocks.Residual.B16NineSigned.Block006.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block007.data,Blocks.Residual.B16NineSigned.Block007.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block008.data,Blocks.Residual.B16NineSigned.Block008.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block009.data,Blocks.Residual.B16NineSigned.Block009.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block010.data,Blocks.Residual.B16NineSigned.Block010.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block011.data,Blocks.Residual.B16NineSigned.Block011.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block012.data,Blocks.Residual.B16NineSigned.Block012.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block013.data,Blocks.Residual.B16NineSigned.Block013.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block014.data,Blocks.Residual.B16NineSigned.Block014.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block015.data,Blocks.Residual.B16NineSigned.Block015.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block016.data,Blocks.Residual.B16NineSigned.Block016.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block017.data,Blocks.Residual.B16NineSigned.Block017.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block018.data,Blocks.Residual.B16NineSigned.Block018.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block019.data,Blocks.Residual.B16NineSigned.Block019.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block020.data,Blocks.Residual.B16NineSigned.Block020.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block021.data,Blocks.Residual.B16NineSigned.Block021.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block022.data,Blocks.Residual.B16NineSigned.Block022.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block023.data,Blocks.Residual.B16NineSigned.Block023.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block024.data,Blocks.Residual.B16NineSigned.Block024.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block025.data,Blocks.Residual.B16NineSigned.Block025.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block026.data,Blocks.Residual.B16NineSigned.Block026.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block027.data,Blocks.Residual.B16NineSigned.Block027.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block028.data,Blocks.Residual.B16NineSigned.Block028.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block029.data,Blocks.Residual.B16NineSigned.Block029.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block030.data,Blocks.Residual.B16NineSigned.Block030.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block031.data,Blocks.Residual.B16NineSigned.Block031.passed⟩,
  ⟨Blocks.Residual.B16NineSigned.Block032.data,Blocks.Residual.B16NineSigned.Block032.passed⟩]

def catalog := blocks.flatMap fun b => rows b.val

def accepts (w : List Nat) (code : Nat) : Bool :=
  (catalog.any fun p => p.word==w && UncappedWords.Residual.B16UncappedWords.includes p.core code) ||
    endCases.any (fun e => e.matches w code)

theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
      accepts (word D A hb cut) (centralCode D A hb cut)≠true := by
  intro h
  rcases Bool.or_eq_true_iff.mp h with direct|last
  · obtain ⟨p,mem,matchp⟩ := List.any_eq_true.mp direct
    obtain ⟨w,c⟩ := Bool.and_eq_true_iff.mp matchp
    obtain ⟨b,_,inPack⟩ := List.mem_flatMap.mp mem
    exact original D A hm hb cut s9 ten full single cap p (row_ok b.property inPack) (beq_iff_eq.mp w) c
  · obtain ⟨e,listed,hit⟩ := List.any_eq_true.mp last
    exact end_excluded D A hm hb cut s9 ten full cap e listed hit

end DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
