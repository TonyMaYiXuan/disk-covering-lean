module

public import DiskCovering.N26.Lower.B16.CapWords.Blocks.Block000
meta import DiskCovering.N26.Lower.B16.CapWords.Blocks.Block000

@[expose] public section

namespace DiskCovering.N26.Residual.B16CapWords
open Classification Classification.Uniform Classification.ActualCentral B16Caps.Fans B16Ring
open CentralRootBlock TwoLayerBoundaryCount CompactData Minimality

def blocks : List (Subtype (fun p : Payload => checked p=true)) := [
  ⟨Block000.data,Block000.verified⟩,
  ⟨Block001.data,Block001.verified⟩,
  ⟨Block002.data,Block002.verified⟩,
  ⟨Block003.data,Block003.verified⟩,
  ⟨Block004.data,Block004.verified⟩,
  ⟨Block005.data,Block005.verified⟩,
  ⟨Block006.data,Block006.verified⟩,
  ⟨Block007.data,Block007.verified⟩,
  ⟨Block008.data,Block008.verified⟩,
  ⟨Block009.data,Block009.verified⟩,
  ⟨Block010.data,Block010.verified⟩,
  ⟨Block011.data,Block011.verified⟩,
  ⟨Block012.data,Block012.verified⟩,
  ⟨Block013.data,Block013.verified⟩,
  ⟨Block014.data,Block014.verified⟩,
  ⟨Block015.data,Block015.verified⟩,
  ⟨Block016.data,Block016.verified⟩,
  ⟨Block017.data,Block017.verified⟩,
  ⟨Block018.data,Block018.verified⟩,
  ⟨Block019.data,Block019.verified⟩,
  ⟨Block020.data,Block020.verified⟩,
  ⟨Block021.data,Block021.verified⟩,
  ⟨Block022.data,Block022.verified⟩,
  ⟨Block023.data,Block023.verified⟩,
  ⟨Block024.data,Block024.verified⟩,
  ⟨Block025.data,Block025.verified⟩,
  ⟨Block026.data,Block026.verified⟩,
  ⟨Block027.data,Block027.verified⟩,
  ⟨Block028.data,Block028.verified⟩,
  ⟨Block029.data,Block029.verified⟩,
  ⟨Block030.data,Block030.verified⟩,
  ⟨Block031.data,Block031.verified⟩,
  ⟨Block032.data,Block032.verified⟩,
  ⟨Block033.data,Block033.verified⟩,
  ⟨Block034.data,Block034.verified⟩,
  ⟨Block035.data,Block035.verified⟩,
  ⟨Block036.data,Block036.verified⟩,
  ⟨Block037.data,Block037.verified⟩,
  ⟨Block038.data,Block038.verified⟩,
  ⟨Block039.data,Block039.verified⟩,
  ⟨Block040.data,Block040.verified⟩,
  ⟨Block041.data,Block041.verified⟩,
  ⟨Block042.data,Block042.verified⟩,
  ⟨Block043.data,Block043.verified⟩,
  ⟨Block044.data,Block044.verified⟩,
  ⟨Block045.data,Block045.verified⟩,
  ⟨Block046.data,Block046.verified⟩,
  ⟨Block047.data,Block047.verified⟩,
  ⟨Block048.data,Block048.verified⟩,
  ⟨Block049.data,Block049.verified⟩,
  ⟨Block050.data,Block050.verified⟩,
  ⟨Block051.data,Block051.verified⟩,
  ⟨Block052.data,Block052.verified⟩,
  ⟨Block053.data,Block053.verified⟩,
  ⟨Block054.data,Block054.verified⟩,
  ⟨Block055.data,Block055.verified⟩,
  ⟨Block056.data,Block056.verified⟩,
  ⟨Block057.data,Block057.verified⟩,
  ⟨Block058.data,Block058.verified⟩,
  ⟨Block059.data,Block059.verified⟩,
  ⟨Block060.data,Block060.verified⟩,
  ⟨Block061.data,Block061.verified⟩,
  ⟨Block062.data,Block062.verified⟩,
  ⟨Block063.data,Block063.verified⟩,
  ⟨Block064.data,Block064.verified⟩,
  ⟨Block065.data,Block065.verified⟩,
  ⟨Block066.data,Block066.verified⟩,
  ⟨Block067.data,Block067.verified⟩,
  ⟨Block068.data,Block068.verified⟩,
  ⟨Block069.data,Block069.verified⟩,
  ⟨Block070.data,Block070.verified⟩,
  ⟨Block071.data,Block071.verified⟩,
  ⟨Block072.data,Block072.verified⟩,
  ⟨Block073.data,Block073.verified⟩,
  ⟨Block074.data,Block074.verified⟩,
  ⟨Block075.data,Block075.verified⟩,
  ⟨Block076.data,Block076.verified⟩,
  ⟨Block077.data,Block077.verified⟩,
  ⟨Block078.data,Block078.verified⟩,
  ⟨Block079.data,Block079.verified⟩,
  ⟨Block080.data,Block080.verified⟩,
  ⟨Block081.data,Block081.verified⟩,
  ⟨Block082.data,Block082.verified⟩,
  ⟨Block083.data,Block083.verified⟩,
  ⟨Block084.data,Block084.verified⟩,
  ⟨Block085.data,Block085.verified⟩,
  ⟨Block086.data,Block086.verified⟩,
  ⟨Block087.data,Block087.verified⟩,
  ⟨Block088.data,Block088.verified⟩,
  ⟨Block089.data,Block089.verified⟩,
  ⟨Block090.data,Block090.verified⟩,
  ⟨Block091.data,Block091.verified⟩,
  ⟨Block092.data,Block092.verified⟩,
  ⟨Block093.data,Block093.verified⟩,
  ⟨Block094.data,Block094.verified⟩,
  ⟨Block095.data,Block095.verified⟩,
  ⟨Block096.data,Block096.verified⟩,
  ⟨Block097.data,Block097.verified⟩]
def programs := blocks.flatMap fun p => readPlans p.val
def geometries := programs.map Program.f
def closedWords : List (List Nat) := [[0,2,2,2,2,2,2,4],[4,2,2,2,2,2,2,0],[0,2,3,2,2,2,2,3],[3,2,2,2,2,3,2,0],[0,3,2,2,2,2,2,3],[3,2,2,2,2,2,3,0],[1,1,2,2,2,2,2,4],[4,2,2,2,2,2,1,1],[1,1,2,2,2,2,4,2],[2,4,2,2,2,2,1,1],[1,1,2,2,2,3,2,3],[3,2,3,2,2,2,1,1],[1,1,2,2,2,4,2,2],[2,2,4,2,2,2,1,1],[1,1,2,2,3,2,2,3],[3,2,2,3,2,2,1,1],[1,1,2,2,3,2,3,2],[2,3,2,3,2,2,1,1],[1,1,2,3,2,2,2,3],[3,2,2,2,3,2,1,1],[1,1,2,3,2,2,3,2],[2,3,2,2,3,2,1,1],[1,1,3,2,2,2,2,3],[3,2,2,2,2,3,1,1],[1,2,1,2,2,2,2,4],[4,2,2,2,2,1,2,1],[1,2,1,2,2,2,3,3],[3,3,2,2,2,1,2,1],[1,2,1,2,2,2,4,2],[2,4,2,2,2,1,2,1],[1,2,1,2,2,3,2,3],[3,2,3,2,2,1,2,1],[1,2,1,2,2,3,3,2],[2,3,3,2,2,1,2,1],[1,2,1,2,2,4,2,2],[2,2,4,2,2,1,2,1],[1,2,1,2,3,2,2,3],[3,2,2,3,2,1,2,1],[1,2,1,2,3,2,3,2],[2,3,2,3,2,1,2,1],[1,2,1,3,2,2,2,3],[3,2,2,2,3,1,2,1],[1,2,2,1,2,2,2,4],[4,2,2,2,1,2,2,1],[1,2,2,1,2,2,3,3],[3,3,2,2,1,2,2,1],[1,2,2,1,2,2,4,2],[2,4,2,2,1,2,2,1],[1,2,2,1,2,3,2,3],[3,2,3,2,1,2,2,1],[1,2,2,1,2,3,3,2],[2,3,3,2,1,2,2,1],[1,2,2,1,3,2,2,3],[3,2,2,3,1,2,2,1],[1,2,2,2,1,2,2,4],[4,2,2,1,2,2,2,1],[1,2,2,2,1,2,3,3],[3,3,2,1,2,2,2,1],[1,2,2,2,1,2,4,2],[2,4,2,1,2,2,2,1],[1,2,2,2,1,3,2,3],[3,2,3,1,2,2,2,1],[1,2,2,2,2,1,2,4],[4,2,1,2,2,2,2,1],[1,2,2,2,2,1,3,3],[3,3,1,2,2,2,2,1],[1,2,2,2,2,2,1,4],[4,1,2,2,2,2,2,1],[1,2,2,2,2,2,2,3],[3,2,2,2,2,2,2,1],[1,2,2,2,2,2,3,2],[2,3,2,2,2,2,2,1],[1,2,2,2,2,3,1,3],[3,1,3,2,2,2,2,1],[1,2,2,2,2,3,2,2],[2,2,3,2,2,2,2,1],[1,2,2,2,3,1,2,3],[3,2,1,3,2,2,2,1],[1,2,2,2,3,1,3,2],[2,3,1,3,2,2,2,1],[1,2,2,2,3,2,1,3],[3,1,2,3,2,2,2,1],[1,2,2,2,3,2,2,2],[2,2,2,3,2,2,2,1],[1,2,2,3,1,2,2,3],[3,2,2,1,3,2,2,1],[1,2,2,3,1,2,3,2],[2,3,2,1,3,2,2,1],[1,2,2,3,1,3,2,2],[2,2,3,1,3,2,2,1],[1,2,2,3,2,1,2,3],[3,2,1,2,3,2,2,1],[1,2,2,3,2,1,3,2],[2,3,1,2,3,2,2,1],[1,2,2,3,2,2,1,3],[3,1,2,2,3,2,2,1],[1,2,3,2,1,2,3,2],[2,3,2,1,2,3,2,1]]
def remainingWords := namedWords.filter (fun w => !closedWords.contains w)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem capDispatch : closedWords.all (fun w => (refinements w).all
    (fun f => (FanRefinements.capCount f==0) || geometries.contains f))=true := by native_decide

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
  · exact Or.inl (B16Bare.uncapped_forces D A hm hb s8 ten full ⟨fun x => existsEar ⟨x⟩⟩ cap)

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

end DiskCovering.N26.Residual.B16CapWords
