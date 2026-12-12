module

public import DiskCovering.N26.Lower.B16.Bare.Blocks
meta import DiskCovering.N26.Lower.B16.Bare.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Ring.Residual.B16Ring DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim

def blocks : List (Subtype (fun p : Exact.Certificate.CompactStream.Payload => (listNames p).all accepted=true)) := [
  ⟨Block000.code,Block000.checked⟩,
  ⟨Block001.code,Block001.checked⟩,
  ⟨Block002.code,Block002.checked⟩,
  ⟨Block003.code,Block003.checked⟩,
  ⟨Block004.code,Block004.checked⟩,
  ⟨Block005.code,Block005.checked⟩,
  ⟨Block006.code,Block006.checked⟩,
  ⟨Block007.code,Block007.checked⟩,
  ⟨Block008.code,Block008.checked⟩,
  ⟨Block009.code,Block009.checked⟩,
  ⟨Block010.code,Block010.checked⟩,
  ⟨Block011.code,Block011.checked⟩,
  ⟨Block012.code,Block012.checked⟩,
  ⟨Block013.code,Block013.checked⟩,
  ⟨Block014.code,Block014.checked⟩,
  ⟨Block015.code,Block015.checked⟩,
  ⟨Block016.code,Block016.checked⟩,
  ⟨Block017.code,Block017.checked⟩,
  ⟨Block018.code,Block018.checked⟩,
  ⟨Block019.code,Block019.checked⟩,
  ⟨Block020.code,Block020.checked⟩,
  ⟨Block021.code,Block021.checked⟩,
  ⟨Block022.code,Block022.checked⟩,
  ⟨Block023.code,Block023.checked⟩,
  ⟨Block024.code,Block024.checked⟩,
  ⟨Block025.code,Block025.checked⟩,
  ⟨Block026.code,Block026.checked⟩,
  ⟨Block027.code,Block027.checked⟩,
  ⟨Block028.code,Block028.checked⟩,
  ⟨Block029.code,Block029.checked⟩,
  ⟨Block030.code,Block030.checked⟩,
  ⟨Block031.code,Block031.checked⟩,
  ⟨Block032.code,Block032.checked⟩,
  ⟨Block033.code,Block033.checked⟩,
  ⟨Block034.code,Block034.checked⟩,
  ⟨Block035.code,Block035.checked⟩,
  ⟨Block036.code,Block036.checked⟩,
  ⟨Block037.code,Block037.checked⟩,
  ⟨Block038.code,Block038.checked⟩,
  ⟨Block039.code,Block039.checked⟩,
  ⟨Block040.code,Block040.checked⟩,
  ⟨Block041.code,Block041.checked⟩,
  ⟨Block042.code,Block042.checked⟩,
  ⟨Block043.code,Block043.checked⟩,
  ⟨Block044.code,Block044.checked⟩,
  ⟨Block045.code,Block045.checked⟩,
  ⟨Block046.code,Block046.checked⟩,
  ⟨Block047.code,Block047.checked⟩,
  ⟨Block048.code,Block048.checked⟩,
  ⟨Block049.code,Block049.checked⟩,
  ⟨Block050.code,Block050.checked⟩,
  ⟨Block051.code,Block051.checked⟩,
  ⟨Block052.code,Block052.checked⟩,
  ⟨Block053.code,Block053.checked⟩,
  ⟨Block054.code,Block054.checked⟩,
  ⟨Block055.code,Block055.checked⟩,
  ⟨Block056.code,Block056.checked⟩,
  ⟨Block057.code,Block057.checked⟩,
  ⟨Block058.code,Block058.checked⟩,
  ⟨Block059.code,Block059.checked⟩]

def domain := blocks.flatMap fun p => listNames p.val

def remaining : List (List Nat) := []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem source_covered :
    routeList domain.toArray (sourceWords 8)
      ((Exact.Certificate.CompactStream.parse Block060.code (Exact.Certificate.CompactStream.readList readRoute)).getD [])=true := by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem holes_covered : domain.all (fun e => e.1!=7 || remaining.contains e.2)=true := by native_decide

theorem cut_in_domain {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s8 : A.rim.size=8) (cap : R≤workingUpper) :
    ∃ cut e,e∈domain ∧ word D A hb cut=e.2 := by
  let cut : Fin A.rim.size := ⟨0,by omega⟩
  have real := source_complete D A hb cap hm cut
  rw [s8] at real
  obtain ⟨j,e,member,row⟩ := lookup source_covered real
  exact ⟨sector A cut j,e,member,(word_rotate D A hb cut j).symm.trans row⟩

theorem member_ok {e : Name} (member : e∈domain) : accepted e=true := by
  obtain ⟨p,_,inBlock⟩ := List.mem_flatMap.mp member
  exact List.all_eq_true.mp p.property e inBlock

theorem classified {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) :
    Nonempty (CandidateMap D) ∨ ∃ cut,word D A hb cut∈remaining := by
  let cut : Fin A.rim.size := ⟨0,by omega⟩
  have real := source_complete D A hb cap hm cut
  rw [s8] at real
  obtain ⟨j,e,member,row⟩ := lookup source_covered real
  rw [word_rotate D A hb] at row
  have each : accepted e=true := by
    obtain ⟨p,_,inBlock⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp p.property e inBlock
  rcases use_terminal D A hm hb (sector A cut j) s8 ten full uncap cap e row each with done|unknown
  · exact Or.inl done
  · have which := List.all_eq_true.mp holes_covered e member
    exact Or.inr ⟨sector A cut j,by simpa [unknown,row,List.contains_iff_mem] using which⟩

/-- Every original full eight-shell cover without an owner ear is in the sharp
uniform class. The certificate directory checks each physical advance word
after its chosen forward change of cut. -/
theorem uncapped_forces {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) : Nonempty (CandidateMap D) := by
  rcases classified D A hm hb s8 ten full uncap cap with sharp|⟨_,missing⟩
  · exact sharp
  · simp [remaining] at missing

end DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
