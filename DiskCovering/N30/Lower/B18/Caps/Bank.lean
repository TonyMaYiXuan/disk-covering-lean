module

public import DiskCovering.N30.Lower.B18.Caps.PriceBank.Block000
public import DiskCovering.N30.Lower.B18.Caps.PriceBank.Block001
meta import DiskCovering.N30.Lower.B18.Caps.PriceBank.Block000
meta import DiskCovering.N30.Lower.B18.Caps.PriceBank.Block001
meta import DiskCovering.N30.Lower.B18.Caps.Decode

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank
open PriceBank.B18Actual.CapBank (block0 block1)

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice

structure Family where
  center : Center
  choice : Array Nat
  deriving Inhabited

def classes : Array Family := #[
  ⟨⟨[1, 1, 0, 0, 0, 0, 0, 0], 0, false⟩, #[98, 97, 96, 95, 94, 93, 92, 91, 90]⟩,
  ⟨⟨[1, 1, 0, 0, 0, 0, 0, 0], 2, false⟩, #[89, 88, 87, 86, 85, 84, 83, 82, 81]⟩,
  ⟨⟨[1, 0, 1, 0, 0, 0, 0, 0], 0, false⟩, #[80, 79, 78, 77, 76, 75, 74, 73, 72]⟩,
  ⟨⟨[1, 0, 0, 1, 0, 0, 0, 0], 4, false⟩, #[71, 70, 69, 68, 67, 66, 65, 64, 63]⟩,
  ⟨⟨[1, 0, 0, 0, 1, 0, 0, 0], 0, false⟩, #[62, 61, 60, 59, 58, 57, 56, 55, 54]⟩,
  ⟨⟨[1, 0, 0, 0, 0, 1, 0, 0], 0, false⟩, #[53, 52, 51, 50, 49, 48, 47, 46, 45]⟩,
  ⟨⟨[0, 1, 0, 1, 0, 0, 0, 0], 4, false⟩, #[44, 43, 42, 41, 40, 39, 38, 37, 36]⟩,
  ⟨⟨[-2, 0, 0, 0, 0, 0, 0, 0], 0, false⟩, #[35, 34, 33, 32, 31, 30, 29, 28, 27]⟩,
  ⟨⟨[-2, 0, 0, 0, 0, 0, 0, 0], 3, true⟩, #[26, 25, 24, 23, 22, 21, 20, 19, 18]⟩,
  ⟨⟨[0, 2, 0, 0, 0, 0, 0, 0], 1, false⟩, #[17, 16, 15, 14, 13, 12, 11, 10, 9]⟩,
  ⟨⟨[0, 0, 0, 0, 0, 2, 0, 0], 5, false⟩, #[8, 7, 6, 5, 4, 3, 2, 1, 0]⟩,
  ⟨⟨[1, 1, 0, 1, 0, 0, 0], 2, false⟩, #[121, 112, 111, 110, 109, 108, 120, 119, 118]⟩,
  ⟨⟨[1, 1, 0, 1, 0, 0, 0], 5, false⟩, #[170, 169, 167, 168, 166, 165, 164, 163, 162]⟩,
  ⟨⟨[1, 1, 0, 0, 1, 0, 0], 2, false⟩, #[121, 112, 111, 110, 109, 108, 120, 119, 118]⟩,
  ⟨⟨[1, 1, 0, 0, 0, 1, 0], 2, false⟩, #[121, 112, 111, 110, 109, 108, 120, 119, 118]⟩,
  ⟨⟨[1, 0, 1, 1, 0, 0, 0], 0, false⟩, #[134, 127, 128, 133, 126, 125, 124, 123, 122]⟩,
  ⟨⟨[1, 0, 1, 0, 1, 0, 0], 0, false⟩, #[134, 127, 128, 133, 126, 125, 124, 123, 122]⟩,
  ⟨⟨[1, 0, 1, 0, 1, 0, 0], 5, true⟩, #[134, 127, 128, 133, 126, 125, 124, 123, 122]⟩,
  ⟨⟨[1, 0, 0, 1, 1, 0, 0], 4, false⟩, #[132, 131, 117, 130, 114, 115, 116, 129, 113]⟩,
  ⟨⟨[1, 0, 0, 1, 1, 0, 0], 6, true⟩, #[107, 100, 106, 105, 103, 104, 102, 99, 101]⟩,
  ⟨⟨[1, 0, 0, 1, 0, 1, 0], 4, false⟩, #[132, 131, 117, 130, 114, 115, 116, 129, 113]⟩,
  ⟨⟨[1, 0, 0, 1, 0, 0, 1], 4, false⟩, #[132, 131, 117, 130, 114, 115, 116, 129, 113]⟩,
  ⟨⟨[1, 0, 0, 0, 1, 1, 0], 7, false⟩, #[143, 135, 142, 141, 140, 139, 138, 136, 137]⟩,
  ⟨⟨[1, 0, 0, 0, 0, 1, 1], 8, false⟩, #[107, 100, 106, 105, 103, 104, 102, 99, 101]⟩,
  ⟨⟨[0, 1, 0, 1, 1, 0, 0], 6, true⟩, #[107, 100, 106, 105, 103, 104, 102, 99, 101]⟩,
  ⟨⟨[0, 1, 0, 0, 1, 1, 0], 7, false⟩, #[143, 135, 142, 141, 140, 139, 138, 136, 137]⟩,
  ⟨⟨[1, -2, 0, 0, 0, 0, 0], 2, true⟩, #[161, 160, 159, 158, 157, 156, 155, 154, 153]⟩,
  ⟨⟨[0, 0, 0, 1, -2, 0, 0], 5, true⟩, #[152, 151, 150, 149, 148, 147, 146, 145, 144]⟩]

def bank := Exact.Certificate.IndexedBlocks.ofCheckedLists accepts [block0, block1]

def family (m : Fin 28) := classes.getD m.val default
def choice (m : Fin 28) (j : Fin 9) := (family m).choice.getD j.val bank.val.size
def get (k : Nat) : Packet := if h : k<bank.val.size then bank.val.get ⟨k,h⟩ else default

theorem valid (k : Nat) (hk : k<bank.val.size) : accepts (get k)=true := by
  unfold get
  rw [dite_eq_left hk]
  exact bank.property ⟨k,hk⟩

def paid (m : Fin 28) (j : Fin 9) :=
  decide (choice m j<bank.val.size) && supports (get (choice m j)) (faces (family m).center (balanced j))

theorem all_ears : ∀ (m : Fin 28) (j : Fin 9), paid m j=true := by native_decide

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank
