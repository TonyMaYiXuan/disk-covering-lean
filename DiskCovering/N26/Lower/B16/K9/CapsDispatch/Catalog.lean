module

public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block003

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineCapsDispatch
open Classification Classification.ActualCentral B16Ring B16Caps.Fans
open CentralRootBlock TwoLayerBoundaryCount CompactData

def blocks : List (Subtype (fun p : Payload => checked p=true)) := [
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
  ⟨Block032.data,Block032.passed⟩,
  ⟨Block033.data,Block033.passed⟩,
  ⟨Block034.data,Block034.passed⟩,
  ⟨Block035.data,Block035.passed⟩,
  ⟨Block036.data,Block036.passed⟩,
  ⟨Block037.data,Block037.passed⟩,
  ⟨Block038.data,Block038.passed⟩,
  ⟨Block039.data,Block039.passed⟩,
  ⟨Block040.data,Block040.passed⟩,
  ⟨Block041.data,Block041.passed⟩,
  ⟨Block042.data,Block042.passed⟩,
  ⟨Block043.data,Block043.passed⟩,
  ⟨Block044.data,Block044.passed⟩,
  ⟨Block045.data,Block045.passed⟩,
  ⟨Block046.data,Block046.passed⟩,
  ⟨Block047.data,Block047.passed⟩,
  ⟨Block048.data,Block048.passed⟩,
  ⟨Block049.data,Block049.passed⟩,
  ⟨Block050.data,Block050.passed⟩,
  ⟨Block051.data,Block051.passed⟩,
  ⟨Block052.data,Block052.passed⟩,
  ⟨Block053.data,Block053.passed⟩,
  ⟨Block054.data,Block054.passed⟩,
  ⟨Block055.data,Block055.passed⟩,
  ⟨Block056.data,Block056.passed⟩,
  ⟨Block057.data,Block057.passed⟩,
  ⟨Block058.data,Block058.passed⟩,
  ⟨Block059.data,Block059.passed⟩,
  ⟨Block060.data,Block060.passed⟩]
def programs := blocks.flatMap fun b => groups b.val
def covers (w : List Nat) (c : Nat) := programs.any (fun g =>
  g.word==w && g.plans.any fun p => p.core==c)

def index := programs.toArray
def coversAt (i j : Nat) (w : List Nat) (c : Nat) : Bool :=
  (index[i]?).any (fun g => g.word==w && (g.plans.toArray[j]?).any (fun p => p.core==c))

theorem at_implies {i j : Nat} {w : List Nat} {c : Nat} (h : coversAt i j w c=true) : covers w c=true := by
  obtain ⟨g,mem,ok⟩ := select_mem (show select programs.toArray i
    (fun g => g.word==w && (g.plans.toArray[j]?).any (fun p => p.core==c))=true from h)
  obtain ⟨wordEq,inside⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,inGroup,coreEq⟩ := select_mem (show select g.plans.toArray j (fun p => p.core==c)=true from inside)
  exact List.any_eq_true.mpr ⟨g,mem,Bool.and_eq_true_iff.mpr
    ⟨wordEq,List.any_eq_true.mpr ⟨p,inGroup,coreEq⟩⟩⟩

theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (single : CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
    covers (word D A hb cut) (centralCode D A hb cut)≠true := by
  intro hit
  obtain ⟨g,mem,accepted⟩ := List.any_eq_true.mp hit
  obtain ⟨wordEq,found⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨p,inGroup,coreEq⟩ := List.any_eq_true.mp found
  obtain ⟨b,_,inside⟩ := List.mem_flatMap.mp mem
  exact excludes D A hm hb cut s9 ten full single cap g (valid b.property inside)
    (beq_iff_eq.mp wordEq) p inGroup (beq_iff_eq.mp coreEq)

end DiskCovering.N26.Residual.B16NineCapsDispatch
