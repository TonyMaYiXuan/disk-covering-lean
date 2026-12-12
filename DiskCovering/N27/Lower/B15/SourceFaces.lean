module

public import DiskCovering.N27.Lower.B15.CentralGrammar
meta import DiskCovering.N27.Lower.B15.CentralGrammar
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.CatalogExtra
meta import DiskCovering.N27.Lower.B15.Elimination.Ordinary.CatalogExtra
public import DiskCovering.N27.Lower.Candidate.Bundle00
meta import DiskCovering.N27.Lower.Candidate.Bundle00

@[expose] public section


/-! Exact equality of the maintained source face sets with the geometric
objects used by the actual classification. All center labels are shared;
only the irrelevant order of vertices inside a face is forgotten. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15SourceFaces
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar DiskCovering.N27.Lower.Residual
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def source (i : Fin 574) : Finset (Finset ℕ) :=
  ((Elimination.Ordinary.Residual.B15Ordinary.allData i).geometry.faces.toFinset).image List.toFinset

theorem chord_binding (e : Fin 107) :
    source (chordSource e)=support (chordWord e) ∪
      {{15+(chordEnds e).1.val,15+(chordEnds e).2.val}} := by
  have h : ∀ e : Fin 107,
    source (chordSource e)=support (chordWord e) ∪
      {{15+(chordEnds e).1.val,15+(chordEnds e).2.val}} := by native_decide
  exact h e

theorem pair_binding (e : Fin 178) :
    source (pairSource e)=support (pairWord e) ∪
      {{15+(pairEnds e).1.val,15+(next (pairEnds e).1).val,24},
       {15+(pairEnds e).2.val,15+(next (pairEnds e).2).val,24}} := by
  have h : ∀ e : Fin 178,
    source (pairSource e)=support (pairWord e) ∪
      {{15+(pairEnds e).1.val,15+(next (pairEnds e).1).val,24},
       {15+(pairEnds e).2.val,15+(next (pairEnds e).2).val,24}} := by native_decide
  exact h e

theorem ear_binding (e : Fin 122) :
    source (earSource e)=support (stateWord (earState e)) ∪ inner (colors (earState e)) ∪
      {{(ownerPrev (earOwner e)).val,(earOwner e).val,(ownerNext (earOwner e)).val}} := by
  have h : ∀ e : Fin 122,
    source (earSource e)=support (stateWord (earState e)) ∪ inner (colors (earState e)) ∪
      {{(ownerPrev (earOwner e)).val,(earOwner e).val,(ownerNext (earOwner e)).val}} := by native_decide
  exact h e

theorem core_binding (e : Fin 79) : source (coreSource e)=fullCore e.castSucc := by
  have h : ∀ e : Fin 79, source (coreSource e)=fullCore e.castSucc := by native_decide
  exact h e

def survivor : Finset (Finset ℕ) :=
  Finset.univ.image (fun f : Fin 37 => Finset.univ.image
    (fun j : Fin 3 => (Candidate.SurvivorData.faces f j).val))

theorem survivor_binding : fullCore 79=survivor := by native_decide





end DiskCovering.N27.Lower.B15.Classification.B15SourceFaces
