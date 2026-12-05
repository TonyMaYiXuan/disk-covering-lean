module

public import DiskCovering.N26.Lower.B16.K9.Signed.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.Signed.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.Signed.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.Signed.Last

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineSigned
open Classification Classification.Uniform Classification.ActualCentral B16Ring
open CompactData CentralRootBlock TwoLayerBoundaryCount

def blocks : List (Subtype (fun d : Payload => checked d=true)) := [
  ⟨Block000.data,Block000.passed⟩,
  ⟨Block001.data,Block001.passed⟩,
  ⟨Block002.data,Block002.passed⟩,
  ⟨Block003.data,Block003.passed⟩,
  ⟨Block004.data,Block004.passed⟩,
  ⟨Block005.data,Block005.passed⟩,
  ⟨Block006.data,Block006.passed⟩,
  ⟨Block007.data,Block007.passed⟩,
  ⟨Block008.data,Block008.passed⟩,
  ⟨Block009.data,Block009.passed⟩,
  ⟨Block010.data,Block010.passed⟩,
  ⟨Block011.data,Block011.passed⟩,
  ⟨Block012.data,Block012.passed⟩,
  ⟨Block013.data,Block013.passed⟩,
  ⟨Block014.data,Block014.passed⟩,
  ⟨Block015.data,Block015.passed⟩,
  ⟨Block016.data,Block016.passed⟩,
  ⟨Block017.data,Block017.passed⟩,
  ⟨Block018.data,Block018.passed⟩,
  ⟨Block019.data,Block019.passed⟩,
  ⟨Block020.data,Block020.passed⟩,
  ⟨Block021.data,Block021.passed⟩,
  ⟨Block022.data,Block022.passed⟩,
  ⟨Block023.data,Block023.passed⟩,
  ⟨Block024.data,Block024.passed⟩,
  ⟨Block025.data,Block025.passed⟩,
  ⟨Block026.data,Block026.passed⟩,
  ⟨Block027.data,Block027.passed⟩,
  ⟨Block028.data,Block028.passed⟩,
  ⟨Block029.data,Block029.passed⟩,
  ⟨Block030.data,Block030.passed⟩,
  ⟨Block031.data,Block031.passed⟩,
  ⟨Block032.data,Block032.passed⟩]

def catalog := blocks.flatMap fun b => rows b.val

def accepts (w : List Nat) (code : Nat) : Bool :=
  (catalog.any fun p => p.word==w && B16UncappedWords.includes p.core code) ||
    endCases.any (fun e => e.matches w code)

theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (single : CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
      accepts (word D A hb cut) (centralCode D A hb cut)≠true := by
  intro h
  rcases Bool.or_eq_true_iff.mp h with direct|last
  · obtain ⟨p,mem,matchp⟩ := List.any_eq_true.mp direct
    obtain ⟨w,c⟩ := Bool.and_eq_true_iff.mp matchp
    obtain ⟨b,_,inPack⟩ := List.mem_flatMap.mp mem
    exact original D A hm hb cut s9 ten full single cap p (row_ok b.property inPack) (beq_iff_eq.mp w) c
  · obtain ⟨e,listed,hit⟩ := List.any_eq_true.mp last
    exact end_excluded D A hm hb cut s9 ten full cap e listed hit

end DiskCovering.N26.Residual.B16NineSigned
