module

public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Blocks.Block003

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.CapsDispatch.Residual.B16NineCapsDispatch
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Ring.Residual.B16Ring Caps.Residual.B16Caps.Fans FanPrices.Residual.B16Caps.Fans
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Exact.Certificate.CompactStream

def blocks : List (Subtype (fun p : Payload => checked p=true)) := [
  ⟨Blocks.Residual.B16NineCapsDispatch.Block000.data,Blocks.Residual.B16NineCapsDispatch.Block000.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block001.data,Blocks.Residual.B16NineCapsDispatch.Block001.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block002.data,Blocks.Residual.B16NineCapsDispatch.Block002.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block003.data,Blocks.Residual.B16NineCapsDispatch.Block003.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block004.data,Blocks.Residual.B16NineCapsDispatch.Block004.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block005.data,Blocks.Residual.B16NineCapsDispatch.Block005.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block006.data,Blocks.Residual.B16NineCapsDispatch.Block006.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block007.data,Blocks.Residual.B16NineCapsDispatch.Block007.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block008.data,Blocks.Residual.B16NineCapsDispatch.Block008.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block009.data,Blocks.Residual.B16NineCapsDispatch.Block009.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block010.data,Blocks.Residual.B16NineCapsDispatch.Block010.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block011.data,Blocks.Residual.B16NineCapsDispatch.Block011.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block012.data,Blocks.Residual.B16NineCapsDispatch.Block012.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block013.data,Blocks.Residual.B16NineCapsDispatch.Block013.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block014.data,Blocks.Residual.B16NineCapsDispatch.Block014.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block015.data,Blocks.Residual.B16NineCapsDispatch.Block015.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block016.data,Blocks.Residual.B16NineCapsDispatch.Block016.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block017.data,Blocks.Residual.B16NineCapsDispatch.Block017.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block018.data,Blocks.Residual.B16NineCapsDispatch.Block018.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block019.data,Blocks.Residual.B16NineCapsDispatch.Block019.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block020.data,Blocks.Residual.B16NineCapsDispatch.Block020.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block021.data,Blocks.Residual.B16NineCapsDispatch.Block021.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block022.data,Blocks.Residual.B16NineCapsDispatch.Block022.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block023.data,Blocks.Residual.B16NineCapsDispatch.Block023.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block024.data,Blocks.Residual.B16NineCapsDispatch.Block024.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block025.data,Blocks.Residual.B16NineCapsDispatch.Block025.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block026.data,Blocks.Residual.B16NineCapsDispatch.Block026.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block027.data,Blocks.Residual.B16NineCapsDispatch.Block027.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block028.data,Blocks.Residual.B16NineCapsDispatch.Block028.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block029.data,Blocks.Residual.B16NineCapsDispatch.Block029.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block030.data,Blocks.Residual.B16NineCapsDispatch.Block030.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block031.data,Blocks.Residual.B16NineCapsDispatch.Block031.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block032.data,Blocks.Residual.B16NineCapsDispatch.Block032.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block033.data,Blocks.Residual.B16NineCapsDispatch.Block033.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block034.data,Blocks.Residual.B16NineCapsDispatch.Block034.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block035.data,Blocks.Residual.B16NineCapsDispatch.Block035.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block036.data,Blocks.Residual.B16NineCapsDispatch.Block036.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block037.data,Blocks.Residual.B16NineCapsDispatch.Block037.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block038.data,Blocks.Residual.B16NineCapsDispatch.Block038.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block039.data,Blocks.Residual.B16NineCapsDispatch.Block039.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block040.data,Blocks.Residual.B16NineCapsDispatch.Block040.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block041.data,Blocks.Residual.B16NineCapsDispatch.Block041.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block042.data,Blocks.Residual.B16NineCapsDispatch.Block042.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block043.data,Blocks.Residual.B16NineCapsDispatch.Block043.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block044.data,Blocks.Residual.B16NineCapsDispatch.Block044.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block045.data,Blocks.Residual.B16NineCapsDispatch.Block045.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block046.data,Blocks.Residual.B16NineCapsDispatch.Block046.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block047.data,Blocks.Residual.B16NineCapsDispatch.Block047.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block048.data,Blocks.Residual.B16NineCapsDispatch.Block048.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block049.data,Blocks.Residual.B16NineCapsDispatch.Block049.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block050.data,Blocks.Residual.B16NineCapsDispatch.Block050.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block051.data,Blocks.Residual.B16NineCapsDispatch.Block051.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block052.data,Blocks.Residual.B16NineCapsDispatch.Block052.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block053.data,Blocks.Residual.B16NineCapsDispatch.Block053.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block054.data,Blocks.Residual.B16NineCapsDispatch.Block054.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block055.data,Blocks.Residual.B16NineCapsDispatch.Block055.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block056.data,Blocks.Residual.B16NineCapsDispatch.Block056.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block057.data,Blocks.Residual.B16NineCapsDispatch.Block057.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block058.data,Blocks.Residual.B16NineCapsDispatch.Block058.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block059.data,Blocks.Residual.B16NineCapsDispatch.Block059.passed⟩,
  ⟨Blocks.Residual.B16NineCapsDispatch.Block060.data,Blocks.Residual.B16NineCapsDispatch.Block060.passed⟩]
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
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
    covers (word D A hb cut) (centralCode D A hb cut)≠true := by
  intro hit
  obtain ⟨g,mem,accepted⟩ := List.any_eq_true.mp hit
  obtain ⟨wordEq,found⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨p,inGroup,coreEq⟩ := List.any_eq_true.mp found
  obtain ⟨b,_,inside⟩ := List.mem_flatMap.mp mem
  exact excludes D A hm hb cut s9 ten full single cap g (valid b.property inside)
    (beq_iff_eq.mp wordEq) p inGroup (beq_iff_eq.mp coreEq)

end DiskCovering.N26.Lower.B16.K9.CapsDispatch.Residual.B16NineCapsDispatch
