module

public import DiskCovering.N26.Lower.B16.CapWords.Blocks.Block000
meta import DiskCovering.N26.Lower.B16.CapWords.Blocks.Block000

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Caps.Residual.B16Caps.Fans Ring.Residual.B16Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Exact.Certificate.CompactStream DiskCovering.N26.Lower.Minimality

def blocks : List (Subtype (fun p : Payload => checked p=true)) := [
  ⟨Blocks.Residual.B16CapWords.Block000.data,Blocks.Residual.B16CapWords.Block000.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block001.data,Blocks.Residual.B16CapWords.Block001.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block002.data,Blocks.Residual.B16CapWords.Block002.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block003.data,Blocks.Residual.B16CapWords.Block003.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block004.data,Blocks.Residual.B16CapWords.Block004.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block005.data,Blocks.Residual.B16CapWords.Block005.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block006.data,Blocks.Residual.B16CapWords.Block006.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block007.data,Blocks.Residual.B16CapWords.Block007.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block008.data,Blocks.Residual.B16CapWords.Block008.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block009.data,Blocks.Residual.B16CapWords.Block009.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block010.data,Blocks.Residual.B16CapWords.Block010.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block011.data,Blocks.Residual.B16CapWords.Block011.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block012.data,Blocks.Residual.B16CapWords.Block012.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block013.data,Blocks.Residual.B16CapWords.Block013.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block014.data,Blocks.Residual.B16CapWords.Block014.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block015.data,Blocks.Residual.B16CapWords.Block015.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block016.data,Blocks.Residual.B16CapWords.Block016.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block017.data,Blocks.Residual.B16CapWords.Block017.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block018.data,Blocks.Residual.B16CapWords.Block018.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block019.data,Blocks.Residual.B16CapWords.Block019.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block020.data,Blocks.Residual.B16CapWords.Block020.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block021.data,Blocks.Residual.B16CapWords.Block021.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block022.data,Blocks.Residual.B16CapWords.Block022.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block023.data,Blocks.Residual.B16CapWords.Block023.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block024.data,Blocks.Residual.B16CapWords.Block024.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block025.data,Blocks.Residual.B16CapWords.Block025.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block026.data,Blocks.Residual.B16CapWords.Block026.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block027.data,Blocks.Residual.B16CapWords.Block027.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block028.data,Blocks.Residual.B16CapWords.Block028.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block029.data,Blocks.Residual.B16CapWords.Block029.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block030.data,Blocks.Residual.B16CapWords.Block030.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block031.data,Blocks.Residual.B16CapWords.Block031.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block032.data,Blocks.Residual.B16CapWords.Block032.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block033.data,Blocks.Residual.B16CapWords.Block033.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block034.data,Blocks.Residual.B16CapWords.Block034.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block035.data,Blocks.Residual.B16CapWords.Block035.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block036.data,Blocks.Residual.B16CapWords.Block036.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block037.data,Blocks.Residual.B16CapWords.Block037.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block038.data,Blocks.Residual.B16CapWords.Block038.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block039.data,Blocks.Residual.B16CapWords.Block039.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block040.data,Blocks.Residual.B16CapWords.Block040.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block041.data,Blocks.Residual.B16CapWords.Block041.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block042.data,Blocks.Residual.B16CapWords.Block042.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block043.data,Blocks.Residual.B16CapWords.Block043.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block044.data,Blocks.Residual.B16CapWords.Block044.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block045.data,Blocks.Residual.B16CapWords.Block045.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block046.data,Blocks.Residual.B16CapWords.Block046.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block047.data,Blocks.Residual.B16CapWords.Block047.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block048.data,Blocks.Residual.B16CapWords.Block048.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block049.data,Blocks.Residual.B16CapWords.Block049.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block050.data,Blocks.Residual.B16CapWords.Block050.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block051.data,Blocks.Residual.B16CapWords.Block051.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block052.data,Blocks.Residual.B16CapWords.Block052.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block053.data,Blocks.Residual.B16CapWords.Block053.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block054.data,Blocks.Residual.B16CapWords.Block054.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block055.data,Blocks.Residual.B16CapWords.Block055.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block056.data,Blocks.Residual.B16CapWords.Block056.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block057.data,Blocks.Residual.B16CapWords.Block057.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block058.data,Blocks.Residual.B16CapWords.Block058.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block059.data,Blocks.Residual.B16CapWords.Block059.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block060.data,Blocks.Residual.B16CapWords.Block060.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block061.data,Blocks.Residual.B16CapWords.Block061.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block062.data,Blocks.Residual.B16CapWords.Block062.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block063.data,Blocks.Residual.B16CapWords.Block063.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block064.data,Blocks.Residual.B16CapWords.Block064.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block065.data,Blocks.Residual.B16CapWords.Block065.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block066.data,Blocks.Residual.B16CapWords.Block066.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block067.data,Blocks.Residual.B16CapWords.Block067.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block068.data,Blocks.Residual.B16CapWords.Block068.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block069.data,Blocks.Residual.B16CapWords.Block069.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block070.data,Blocks.Residual.B16CapWords.Block070.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block071.data,Blocks.Residual.B16CapWords.Block071.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block072.data,Blocks.Residual.B16CapWords.Block072.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block073.data,Blocks.Residual.B16CapWords.Block073.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block074.data,Blocks.Residual.B16CapWords.Block074.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block075.data,Blocks.Residual.B16CapWords.Block075.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block076.data,Blocks.Residual.B16CapWords.Block076.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block077.data,Blocks.Residual.B16CapWords.Block077.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block078.data,Blocks.Residual.B16CapWords.Block078.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block079.data,Blocks.Residual.B16CapWords.Block079.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block080.data,Blocks.Residual.B16CapWords.Block080.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block081.data,Blocks.Residual.B16CapWords.Block081.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block082.data,Blocks.Residual.B16CapWords.Block082.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block083.data,Blocks.Residual.B16CapWords.Block083.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block084.data,Blocks.Residual.B16CapWords.Block084.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block085.data,Blocks.Residual.B16CapWords.Block085.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block086.data,Blocks.Residual.B16CapWords.Block086.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block087.data,Blocks.Residual.B16CapWords.Block087.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block088.data,Blocks.Residual.B16CapWords.Block088.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block089.data,Blocks.Residual.B16CapWords.Block089.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block090.data,Blocks.Residual.B16CapWords.Block090.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block091.data,Blocks.Residual.B16CapWords.Block091.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block092.data,Blocks.Residual.B16CapWords.Block092.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block093.data,Blocks.Residual.B16CapWords.Block093.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block094.data,Blocks.Residual.B16CapWords.Block094.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block095.data,Blocks.Residual.B16CapWords.Block095.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block096.data,Blocks.Residual.B16CapWords.Block096.verified⟩,
  ⟨Blocks.Residual.B16CapWords.Block097.data,Blocks.Residual.B16CapWords.Block097.verified⟩]
def programs := blocks.flatMap fun p => readPlans p.val
def geometries := programs.map Program.f
def closedWords : List (List Nat) := [[0,2,2,2,2,2,2,4],[4,2,2,2,2,2,2,0],[0,2,3,2,2,2,2,3],[3,2,2,2,2,3,2,0],[0,3,2,2,2,2,2,3],[3,2,2,2,2,2,3,0],[1,1,2,2,2,2,2,4],[4,2,2,2,2,2,1,1],[1,1,2,2,2,2,4,2],[2,4,2,2,2,2,1,1],[1,1,2,2,2,3,2,3],[3,2,3,2,2,2,1,1],[1,1,2,2,2,4,2,2],[2,2,4,2,2,2,1,1],[1,1,2,2,3,2,2,3],[3,2,2,3,2,2,1,1],[1,1,2,2,3,2,3,2],[2,3,2,3,2,2,1,1],[1,1,2,3,2,2,2,3],[3,2,2,2,3,2,1,1],[1,1,2,3,2,2,3,2],[2,3,2,2,3,2,1,1],[1,1,3,2,2,2,2,3],[3,2,2,2,2,3,1,1],[1,2,1,2,2,2,2,4],[4,2,2,2,2,1,2,1],[1,2,1,2,2,2,3,3],[3,3,2,2,2,1,2,1],[1,2,1,2,2,2,4,2],[2,4,2,2,2,1,2,1],[1,2,1,2,2,3,2,3],[3,2,3,2,2,1,2,1],[1,2,1,2,2,3,3,2],[2,3,3,2,2,1,2,1],[1,2,1,2,2,4,2,2],[2,2,4,2,2,1,2,1],[1,2,1,2,3,2,2,3],[3,2,2,3,2,1,2,1],[1,2,1,2,3,2,3,2],[2,3,2,3,2,1,2,1],[1,2,1,3,2,2,2,3],[3,2,2,2,3,1,2,1],[1,2,2,1,2,2,2,4],[4,2,2,2,1,2,2,1],[1,2,2,1,2,2,3,3],[3,3,2,2,1,2,2,1],[1,2,2,1,2,2,4,2],[2,4,2,2,1,2,2,1],[1,2,2,1,2,3,2,3],[3,2,3,2,1,2,2,1],[1,2,2,1,2,3,3,2],[2,3,3,2,1,2,2,1],[1,2,2,1,3,2,2,3],[3,2,2,3,1,2,2,1],[1,2,2,2,1,2,2,4],[4,2,2,1,2,2,2,1],[1,2,2,2,1,2,3,3],[3,3,2,1,2,2,2,1],[1,2,2,2,1,2,4,2],[2,4,2,1,2,2,2,1],[1,2,2,2,1,3,2,3],[3,2,3,1,2,2,2,1],[1,2,2,2,2,1,2,4],[4,2,1,2,2,2,2,1],[1,2,2,2,2,1,3,3],[3,3,1,2,2,2,2,1],[1,2,2,2,2,2,1,4],[4,1,2,2,2,2,2,1],[1,2,2,2,2,2,2,3],[3,2,2,2,2,2,2,1],[1,2,2,2,2,2,3,2],[2,3,2,2,2,2,2,1],[1,2,2,2,2,3,1,3],[3,1,3,2,2,2,2,1],[1,2,2,2,2,3,2,2],[2,2,3,2,2,2,2,1],[1,2,2,2,3,1,2,3],[3,2,1,3,2,2,2,1],[1,2,2,2,3,1,3,2],[2,3,1,3,2,2,2,1],[1,2,2,2,3,2,1,3],[3,1,2,3,2,2,2,1],[1,2,2,2,3,2,2,2],[2,2,2,3,2,2,2,1],[1,2,2,3,1,2,2,3],[3,2,2,1,3,2,2,1],[1,2,2,3,1,2,3,2],[2,3,2,1,3,2,2,1],[1,2,2,3,1,3,2,2],[2,2,3,1,3,2,2,1],[1,2,2,3,2,1,2,3],[3,2,1,2,3,2,2,1],[1,2,2,3,2,1,3,2],[2,3,1,2,3,2,2,1],[1,2,2,3,2,2,1,3],[3,1,2,2,3,2,2,1],[1,2,3,2,1,2,3,2],[2,3,2,1,2,3,2,1]]
def remainingWords := namedWords.filter (fun w => !closedWords.contains w)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem capDispatch : closedWords.all (fun w => (refinements w).all
    (fun f => (Minimality.FanRefinements.capCount f==0) || geometries.contains f))=true := by native_decide

theorem alternatives {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    Nonempty (CandidateMap D) ∨ ∃cut,word D A hb cut∈remainingWords := by
  classical
  rcases to_named D A hm hb s8 ten full cap with sharp|⟨cut,namedAt⟩
  · exact Or.inl sharp
  by_cases existsEar : Nonempty (OwnerFace D.center)
  · by_cases yes : word D A hb cut∈closedWords
    · have known := List.all_eq_true.mp (List.all_eq_true.mp capDispatch _ yes) _ (in_domain D hb cap hm A full cut)
      rcases Bool.or_eq_true_iff.mp known with zero|listed
      · have z := beq_iff_eq.mp zero
        rw [cap_count D A hm hb cut full cap] at z
        exact False.elim ((Nat.ne_of_gt (Fintype.card_pos_iff.mpr existsEar)) z)
      · obtain ⟨g,mem,matchFan⟩ := List.mem_map.mp (List.contains_iff_mem.mp listed)
        obtain ⟨p,_,inPack⟩ := List.mem_flatMap.mp mem
        exact False.elim (program_excludes D A hm hb cut s8 ten full cap g matchFan (checked_mem p.property inPack))
    · exact Or.inr ⟨cut,List.mem_filter.mpr ⟨namedAt,by simp [yes]⟩⟩
  · exact Or.inl (Bare.Residual.B16Bare.uncapped_forces D A hm hb s8 ten full ⟨fun x => existsEar ⟨x⟩⟩ cap)

set_option maxRecDepth 200000 in
private theorem noneRemaining : remainingWords=[] := by native_decide

/-- The full two-deep original eight-shell disk enters the certified 92-rod
candidate for every actual placement of its owner ears. -/
theorem eight_forces {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) : Nonempty (CandidateMap D) := by
  rcases alternatives D A hm hb s8 ten full cap with sharp|⟨cut,empty⟩
  · exact sharp
  · rw [noneRemaining] at empty
    exact False.elim (List.not_mem_nil empty)

end DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
