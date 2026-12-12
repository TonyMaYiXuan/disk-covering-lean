module

public import DiskCovering.N29.Lower.B16.Ear.QuietGrid
meta import DiskCovering.N29.Lower.B16.Ear.QuietGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid

def rowCheck (block : Fin 16) : Prop :=
    ∀ (b l : Bool) (i : Fin 8) (j : Bin), check b (l,⟨8*block.val+i.val, by omega⟩) j = true

instance (block : Fin 16) : Decidable (rowCheck block) := by
  unfold rowCheck
  infer_instance

def rowHalf (block : Fin 16) (half : Fin 2) : Prop :=
  ∀ (b l : Bool) (i : Fin 4) (j : Bin), check b (l,⟨8*block.val+4*half.val+i.val, by omega⟩) j = true

instance (block : Fin 16) (half : Fin 2) : Decidable (rowHalf block half) := by
  unfold rowHalf
  infer_instance

def rowPair (block : Fin 16) (part : Fin 4) : Prop :=
  ∀ (b l : Bool) (i : Fin 2) (j : Bin), check b (l,⟨8*block.val+2*part.val+i.val, by omega⟩) j = true

instance (block : Fin 16) (part : Fin 4) : Decidable (rowPair block part) := by
  unfold rowPair
  infer_instance

def rowSingle (block : Fin 16) (off : Fin 8) : Prop :=
  ∀ (b l : Bool) (j : Bin), check b (l,⟨8*block.val+off.val, by omega⟩) j = true

instance (block : Fin 16) (off : Fin 8) : Decidable (rowSingle block off) := by
  unfold rowSingle
  infer_instance

def firstRow (i : Fin 8) : Prop :=
  ∀ (b l : Bool) (j : Bin), check b (l,⟨i.val,by omega⟩) j = true

instance (i : Fin 8) : Decidable (firstRow i) := by
  unfold firstRow
  infer_instance

def firstQuadrant (part : Fin 4) : Prop :=
  ∀ (jump left right : Bool) (j : Fin 32),
    check jump (left, ⟨0,by decide⟩) (right, ⟨32*part.val+j.val,by omega⟩) = true

instance (part : Fin 4) : Decidable (firstQuadrant part) := by
  unfold firstQuadrant
  infer_instance

attribute [local irreducible] check in
theorem rowCheck_of_halves {block : Fin 16} (h0 : rowHalf block 0) (h1 : rowHalf block 1) :
    rowCheck block := by
  intro b l i j
  by_cases hi : i.val < 4
  · have hit := h0 b l ⟨i.val, hi⟩ j
    have addr : 8 * block.val + 4 * 0 + i.val = 8 * block.val + i.val := by omega
    simpa only [Fin.val_zero, addr] using hit
  · have hit := h1 b l ⟨i.val - 4, by omega⟩ j
    have addr : 8 * block.val + 4 * 1 + (i.val - 4) = 8 * block.val + i.val := by omega
    simpa only [Fin.val_one, addr] using hit

attribute [local irreducible] check in
theorem rowCheck_of_pairs {block : Fin 16} (proved : ∀ part : Fin 4, rowPair block part) :
    rowCheck block := by
  intro b l i j
  have hit := proved ⟨i.val / 2, by omega⟩ b l ⟨i.val % 2, by omega⟩ j
  have addr : 8 * block.val + 2 * (i.val / 2) + i.val % 2 = 8 * block.val + i.val := by omega
  simpa only [addr] using hit

attribute [local irreducible] check in
theorem rowPair_of_singles {block : Fin 16} {part : Fin 4}
    (h0 : rowSingle block ⟨2 * part.val, by omega⟩)
    (h1 : rowSingle block ⟨2 * part.val + 1, by omega⟩) :
    rowPair block part := by
  intro b l i j
  fin_cases i
  · have addr : 8 * block.val + 2 * part.val + 0 = 8 * block.val + 2 * part.val := by omega
    simpa only [Fin.val_zero, addr] using h0 b l j
  · have addr : 8 * block.val + 2 * part.val + 1 = 8 * block.val + (2 * part.val + 1) := by omega
    simpa only [Fin.val_one, addr] using h1 b l j

attribute [local irreducible] check in
theorem firstRow_of_quadrants (proved : ∀ part : Fin 4, firstQuadrant part) : firstRow 0 := by
  rintro jump left ⟨right,j⟩
  have segment := proved ⟨j.val/32,by omega⟩
  unfold firstQuadrant at segment
  have hit := segment jump left right ⟨j.val%32,by omega⟩
  have address : 32*(j.val/32)+j.val%32 = j.val := by omega
  simpa only [address, Fin.eta, Fin.val_zero] using hit

attribute [local irreducible] check in
theorem firstRows (collected : ∀ i : Fin 8, firstRow i) : rowCheck 0 := by
  unfold rowCheck
  intro b l i j
  have row := collected i
  unfold firstRow at row
  simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] using row b l j

end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
