module

public import DiskCovering.N29.Lower.B16.Ear.ElevenGrid
meta import DiskCovering.N29.Lower.B16.Ear.ElevenGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven

def rowCheck (block : Fin 48) : Prop :=
    ∀ (b : Bool) (i : Fin 8) (j : Bin), test b ⟨8*block.val+i.val, by omega⟩ j = true

instance (block : Fin 48) : Decidable (rowCheck block) := by
  unfold rowCheck
  infer_instance

def firstRow (i : Fin 8) : Prop :=
  ∀ (b : Bool) (j : Bin), test b ⟨i.val,by omega⟩ j = true

instance (i : Fin 8) : Decidable (firstRow i) := by
  unfold firstRow
  infer_instance

attribute [local irreducible] test in
theorem firstRows (collected : ∀ i : Fin 8, firstRow i) : rowCheck 0 := by
  unfold rowCheck
  intro b i j
  have row := collected i
  unfold firstRow at row
  simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] using row b j

end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
