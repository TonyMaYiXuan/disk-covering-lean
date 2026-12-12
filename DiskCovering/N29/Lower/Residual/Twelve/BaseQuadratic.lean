module

public import DiskCovering.N29.Lower.Residual.Twelve.Canonical
public import DiskCovering.N29.Lower.Residual.Fingerprint
meta import DiskCovering.N29.Lower.Residual.Twelve.Canonical
meta import DiskCovering.N29.Lower.Residual.Fingerprint

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Residual.Receiver (Mark MarkMatch assigned mapped_slots slots)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical
noncomputable section

private def orientOld (m : Mark) (reverse : Bool) :=
  labelAt (reverse,0) (startAt (assigned m) (reverse,0))

private theorem checked_rows : ∀ m f,∃ t : Mark,∀ j : Fin 39,
    (slots t j).image (orientOld m f)∈sourceGraph (assigned m) := by native_decide
private theorem old_rim : ∀ m f i,orientOld m f (ownerSlot i)=
    ownerSlot (outerAt f (startAt (assigned m) (f,0)) i) := by decide

/-- The old marked receiver test now uses only the nine ordinary fan
multiplicities of an original canonical realization. The chosen
matrix orbit receives the same 39 physical triangles and directed rim. -/
theorem CanonicalDisk.old_match {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {g : Fin 9→ℕ}
    (K : CanonicalDisk D hb g) (hn : n=29) (m : Mark) (id : wordAt g K.symmetry=assigned m) :
    ∃ t : Mark,∃ l : Fin 29≃Fin n,MarkMatch t D.labels l.toEmbedding := by
  let f := K.symmetry.1
  let s := startAt (assigned m) (f,0)
  obtain ⟨t,rows⟩ := checked_rows m f
  let v := orientOld m f
  have vi : Function.Injective v := (EnergyRow.move_inj f 0 s).comp (flip_bijective f)
  let l₀ : Fin 29 ↪ Fin n := ⟨K.label ∘ v,K.label.injective.comp vi⟩
  have onto : Function.Surjective l₀ := by
    have all : Finset.univ.image l₀=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp [Finset.card_image_of_injective _ l₀.injective,hn])
    intro x
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp (all.symm ▸ Finset.mem_univ x)
    exact ⟨i,h⟩
  let l := Equiv.ofBijective l₀ ⟨l₀.injective,onto⟩
  let off := outerAt f K.shift s
  have owners (i : Slot) : l (ownerSlot i)=ownerAt D hb (off+i) := by
    change K.label (orientOld m f (ownerSlot i))=_
    rw [old_rim,K.rim]
    congr 1
    change outerAt f K.shift (outerAt f s i)=outerAt f K.shift s+i
    cases f <;> simp [outerAt] <;> abel
  refine ⟨t,l,fun i => ?_,fun j => ?_⟩
  · change (l (ownerSlot i),l (ownerSlot (next i)))∈D.labels.2
    rw [owners,owners,(rim17 D hb).2.2]
    exact Finset.mem_image.mpr ⟨off+i,Finset.mem_univ _,by dsimp [nextOwner,next]; congr 2; abel⟩
  · have src : (slots t j).image v∈sourceGraph (wordAt g K.symmetry) := id.symm ▸ rows j
    have act := K.faces _ src
    rw [mapped_slots]
    change (slots t j).image (K.label ∘ v)∈D.labels.1
    simpa only [Finset.image_image] using act

theorem CanonicalDisk.different_old {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {g : Fin 9→ℕ}
    (K : CanonicalDisk D hb g) (hn : n=29) (no : ¬DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.Hit D hb) :
    ∀ m : Mark,wordAt g K.symmetry≠assigned m := by
  intro m eq
  obtain ⟨t,l,H⟩ := K.old_match hn m eq
  obtain ⟨i,h⟩ := DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.views_of_match D hn hb t l H
  exact no ⟨t,i,h⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
