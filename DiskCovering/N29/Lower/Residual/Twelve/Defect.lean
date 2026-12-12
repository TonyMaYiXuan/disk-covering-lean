module

public import DiskCovering.N29.Lower.Residual.Fingerprint
public import DiskCovering.N29.Lower.Residual.Mother
public import DiskCovering.N29.Lower.Residual.Twelve.Exterior
public import DiskCovering.N29.Lower.Residual.Support17

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Residual.Receiver (shellDegree)
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Outside the physical receiver profiles, every earless full patch has
an actual repeated supporting owner or an identified low-degree block
site. The conclusion is stated on the original patch and graph. -/
theorem repeated_or_low (D : PhysicalDiagram d mark r) (hn : n=29) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (full : Q=Finset.univ \ positiveOwners d) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (many : 8≤(Finset.univ.image P.supporter).card) (miss : ¬DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.Hit D hb) :
    (Finset.univ.image P.supporter).card=8 ∨ ∃ x∈Q,shellDegree D.labels x≤5 := by
  by_cases small : (Finset.univ.image P.supporter).card=8
  · exact Or.inl small
  right
  by_contra fail
  have six (i) (iq : i∈Q) : 6≤shellDegree D.labels i := by
    by_contra h
    exact fail ⟨i,iq,by omega⟩
  have upper : (Finset.univ.image P.supporter).card≤P.size := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le : (Finset.univ.image P.supporter).card≤(Finset.univ : Finset (Fin P.size)).card)
  have eq : (Finset.univ.image P.supporter).card=(Finset.univ : Finset (Fin P.size)).card := by
    rw [Finset.card_univ,Fintype.card_fin]; omega
  have inj : Function.Injective P.supporter := fun i j h =>
    (Finset.card_image_iff.mp eq) (Finset.mem_univ i) (Finset.mem_univ j) h
  obtain ⟨l,⟨C⟩⟩ := DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.physical_of_high_patch D hn hb P hs full noOOO inj six
  obtain ⟨m,H⟩ := C.toShellWord.matching
  obtain ⟨start,seen⟩ := DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.views_of_match D hn hb m l H
  exact miss ⟨m,start,seen⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
