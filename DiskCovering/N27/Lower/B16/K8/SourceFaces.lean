module

public import DiskCovering.N27.Lower.B16.K8.LayerData
meta import DiskCovering.N27.Lower.B16.K8.LayerData

@[expose] public section


/-! Whole face-set identities for the B16 layer. The 116 finite maps keep
one common physical permutation of the original source's 27 labels. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData
set_option maxHeartbeats 0

abbrev source := sourceFaces
def support : Finset (Finset ℕ) := Finset.univ.image
  (fun j : Fin 8 => {16+j.val,16+(next j).val,(DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j).val})
def inner (c : Fin 8 → Fin 3) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin 8 => {16+j.val,16+(next j).val,24+(c j).val})
def shortFan (j : Fin 8) (i : Fin 16) : Bool :=
  decide ((i.val+16-(DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support (prev j)).val)%16<2)
def fan : Finset (Finset ℕ) :=
  (Finset.univ.filter (fun ij : Fin 16 × Fin 8 => shortFan ij.2 ij.1=true)).image
    (fun ij => {ij.1.val,(ownerNext ij.1).val,16+ij.2.val})
def core (c : Fin 32) : Finset (Finset ℕ) :=
  Finset.univ.image (fun f : Fin 12 => Finset.univ.image
    (fun j : Fin 3 => 16+(coreFaces c f j).val))

theorem chord_binding (e : Fin 8) : source (chordSource e)=support ∪
    {{16+(chordEnds e).1.val,16+(chordEnds e).2.val}} := by
  have h : ∀ e : Fin 8,source (chordSource e)=support ∪
    {{16+(chordEnds e).1.val,16+(chordEnds e).2.val}} := by native_decide
  exact h e

theorem pair_binding (e : Fin 12) : source (pairSource e)=support ∪
    {{16+(pairEnds e).1.val,16+(next (pairEnds e).1).val,24},
     {16+(pairEnds e).2.val,16+(next (pairEnds e).2).val,24}} := by
  have h : ∀ e : Fin 12,source (pairSource e)=support ∪
    {{16+(pairEnds e).1.val,16+(next (pairEnds e).1).val,24},
     {16+(pairEnds e).2.val,16+(next (pairEnds e).2).val,24}} := by native_decide
  exact h e

theorem path_binding (e : Fin 24) : source (pathSource e)=support ∪ core (pathCore e) := by
  have h : ∀ e : Fin 24,source (pathSource e)=support ∪ core (pathCore e) := by native_decide
  exact h e

theorem ear_binding (e : Fin 64) : source (earSource e)=support ∪ core (earCore e) ∪
    {{(ownerPrev (earOwner e)).val,(earOwner e).val,(ownerNext (earOwner e)).val}} := by
  have h : ∀ e : Fin 64,source (earSource e)=support ∪ core (earCore e) ∪
    {{(ownerPrev (earOwner e)).val,(earOwner e).val,(ownerNext (earOwner e)).val}} := by native_decide
  exact h e

theorem full_binding (e : Fin 8) : source (fullSource e)=support ∪ fan ∪ core (triangleCore e) := by
  have h : ∀ e : Fin 8,source (fullSource e)=support ∪ fan ∪ core (triangleCore e) := by native_decide
  exact h e

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces
