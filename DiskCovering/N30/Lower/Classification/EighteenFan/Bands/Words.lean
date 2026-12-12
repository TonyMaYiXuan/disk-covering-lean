module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Net
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Net

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Bands
def freq (w : I→Fin 3) (t : Fin 3) := (Finset.univ.filter fun i=>w i=t).card
def cuts (w : I→Fin 3) (t : Fin 3) := (Finset.univ.filter fun i=>
  (w i=t ∧ w (finRotate 9 i)≠t) ∨ (w i≠t ∧ w (finRotate 9 i)=t)).card
def no_shared_end (w : I→Fin 3) : Prop := ∀ i,
  ¬((w i=0 ∧ w (finRotate 9 i)=2) ∨ (w i=2 ∧ w (finRotate 9 i)=0))
instance (w : I→Fin 3) : Decidable (no_shared_end w):=by unfold no_shared_end;infer_instance

/-- All clockwise starting sites are retained. The five splits of the (2,4,3)
central frequency are unrestricted. The other two frequencies have two
nonempty middle parts and therefore no shared leaf endpoint. -/
theorem position : ∀ w : I→Fin 3,
    ((freq w 0=2 ∧ freq w 2=3) ∨
      (((freq w 0=2 ∧ freq w 2=4) ∨ (freq w 0=3 ∧ freq w 2=3)) ∧ no_shared_end w)) →
    cuts w 0≤2 → cuts w 2≤2 → ∃ k : I,∃ s : Shape,∀ i,w (k+i)=colour s i := by native_decide

theorem crossing : ∀ s : Shape,∀ j : Fin 4,
    (colour s ((finRotate 9).symm (port s j))=leaf j ∧ colour s (port s j)≠leaf j) ∨
    (colour s ((finRotate 9).symm (port s j))≠leaf j ∧ colour s (port s j)=leaf j):=by decide +kernel

theorem rotate (k i : I) : finRotate 9 (k+i)=k+finRotate 9 i:=by simp only [finRotate_apply];abel

end DiskCovering.N30.Lower.Classification.EighteenFan.Bands
