module

public import DiskCovering.N26.Lower.B16.ReflectedWords.Blocks
public import DiskCovering.N26.Lower.B16.PentagonWords.Complete
meta import DiskCovering.N26.Lower.B16.ReflectedWords.Blocks
meta import DiskCovering.N26.Lower.B16.PentagonWords.Complete

@[expose] public section

namespace DiskCovering.N26.Lower.B16.ReflectedWords.Residual.B16ReflectedWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open PentagonWords.Residual.B16PentagonWords DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Ring.Residual.B16Ring UncappedWords.Residual.B16UncappedWords

def blocks : List (Subtype (fun s : Slice => s.check=true)) := [
  ⟨Block000.plan,Block000.checked⟩,
  ⟨Block001.plan,Block001.checked⟩,
  ⟨Block002.plan,Block002.checked⟩,
  ⟨Block003.plan,Block003.checked⟩,
  ⟨Block004.plan,Block004.checked⟩,
  ⟨Block005.plan,Block005.checked⟩,
  ⟨Block006.plan,Block006.checked⟩,
  ⟨Block007.plan,Block007.checked⟩,
  ⟨Block008.plan,Block008.checked⟩,
  ⟨Block009.plan,Block009.checked⟩,
  ⟨Block010.plan,Block010.checked⟩,
  ⟨Block011.plan,Block011.checked⟩,
  ⟨Block012.plan,Block012.checked⟩,
  ⟨Block013.plan,Block013.checked⟩,
  ⟨Block014.plan,Block014.checked⟩,
  ⟨Block015.plan,Block015.checked⟩,
  ⟨Block016.plan,Block016.checked⟩,
  ⟨Block017.plan,Block017.checked⟩,
  ⟨Block018.plan,Block018.checked⟩,
  ⟨Block019.plan,Block019.checked⟩,
  ⟨Block020.plan,Block020.checked⟩,
  ⟨Block021.plan,Block021.checked⟩,
  ⟨Block022.plan,Block022.checked⟩,
  ⟨Block023.plan,Block023.checked⟩,
  ⟨Block024.plan,Block024.checked⟩,
  ⟨Block025.plan,Block025.checked⟩,
  ⟨Block026.plan,Block026.checked⟩,
  ⟨Block027.plan,Block027.checked⟩,
  ⟨Block028.plan,Block028.checked⟩,
  ⟨Block029.plan,Block029.checked⟩,
  ⟨Block030.plan,Block030.checked⟩,
  ⟨Block031.plan,Block031.checked⟩,
  ⟨Block032.plan,Block032.checked⟩,
  ⟨Block033.plan,Block033.checked⟩,
  ⟨Block034.plan,Block034.checked⟩,
  ⟨Block035.plan,Block035.checked⟩,
  ⟨Block036.plan,Block036.checked⟩,
  ⟨Block037.plan,Block037.checked⟩,
  ⟨Block038.plan,Block038.checked⟩,
  ⟨Block039.plan,Block039.checked⟩,
  ⟨Block040.plan,Block040.checked⟩,
  ⟨Block041.plan,Block041.checked⟩,
  ⟨Block042.plan,Block042.checked⟩,
  ⟨Block043.plan,Block043.checked⟩,
  ⟨Block044.plan,Block044.checked⟩,
  ⟨Block045.plan,Block045.checked⟩,
  ⟨Block046.plan,Block046.checked⟩,
  ⟨Block047.plan,Block047.checked⟩,
  ⟨Block048.plan,Block048.checked⟩]
def words := blocks.map (fun s => s.val.word)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem hard : blocks.all (fun s => s.val.hard.all (fun c => HardPairs.Residual.B16HardPairs.covers (model s.val.word c)))=true := by
  native_decide

theorem actual_excluded {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (uncap : IsEmpty (OwnerFace D.center)) (cap : R≤workingUpper) : word D A hb cut∉words := by
  intro found
  obtain ⟨s,mem,name⟩ := List.mem_map.mp found
  have hole := PentagonWords.Residual.B16PentagonWords.Slice.sound D A hb cut s8 ten full uncap cap s.val s.property name
  have price := List.all_eq_true.mp (List.all_eq_true.mp hard s mem) _ hole
  rw [name] at price
  have net : ∀f∈model (word D A hb cut) (centralCode D A hb cut),
      f∈centralNet (positions D A hb cut) (centralCode D A hb cut) ++fanFaces D A hb full cut := by
    intro f h
    rcases List.mem_append.mp h with inner|outer
    · exact List.mem_append_left _ (by simpa only [pins_eq] using inner)
    · exact List.mem_append_right _ (ordinary_real D A hb full uncap cut f outer)
  obtain ⟨T⟩ := full_face_realization D A hb full cut (by omega) net
  exact HardPairs.Residual.B16HardPairs.excludes hm cap T price

end DiskCovering.N26.Lower.B16.ReflectedWords.Residual.B16ReflectedWords
