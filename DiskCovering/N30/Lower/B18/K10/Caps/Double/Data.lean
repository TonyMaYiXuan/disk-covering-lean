module

public import DiskCovering.N30.Lower.B18.K10.Caps.Double.NetworkBank
meta import DiskCovering.N30.Lower.B18.K10.Caps.Double.NetworkBank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.Double.B18Actual.TenCapDouble

def booksArr : Array Planar.Phases.B18Actual.PhasePaths.Network := #[net0,net1,net2,net3,net4,net5,net6,net7,net8,net9,net10,net11,net12,net13,net14,net15,net16,net17,net18,net19,net20,net21,net22,net23,net24,net25,net26,net27]
theorem booksArr_size : booksArr.size = 28 := rfl
def books (j : Fin 28) : Planar.Phases.B18Actual.PhasePaths.Network := booksArr[j.val]'(by rw [booksArr_size]; exact j.isLt)
theorem paid (j : Fin 28) : Planar.Phases.B18Actual.PhasePaths.paid atlas.val (books j)=true:=by
  match j with
  | ⟨0, _⟩ => exact paid0
  | ⟨1, _⟩ => exact paid1
  | ⟨2, _⟩ => exact paid2
  | ⟨3, _⟩ => exact paid3
  | ⟨4, _⟩ => exact paid4
  | ⟨5, _⟩ => exact paid5
  | ⟨6, _⟩ => exact paid6
  | ⟨7, _⟩ => exact paid7
  | ⟨8, _⟩ => exact paid8
  | ⟨9, _⟩ => exact paid9
  | ⟨10, _⟩ => exact paid10
  | ⟨11, _⟩ => exact paid11
  | ⟨12, _⟩ => exact paid12
  | ⟨13, _⟩ => exact paid13
  | ⟨14, _⟩ => exact paid14
  | ⟨15, _⟩ => exact paid15
  | ⟨16, _⟩ => exact paid16
  | ⟨17, _⟩ => exact paid17
  | ⟨18, _⟩ => exact paid18
  | ⟨19, _⟩ => exact paid19
  | ⟨20, _⟩ => exact paid20
  | ⟨21, _⟩ => exact paid21
  | ⟨22, _⟩ => exact paid22
  | ⟨23, _⟩ => exact paid23
  | ⟨24, _⟩ => exact paid24
  | ⟨25, _⟩ => exact paid25
  | ⟨26, _⟩ => exact paid26
  | ⟨27, _⟩ => exact paid27
  | ⟨_ + 28, h⟩ => omega
def chosen (w : List Nat) (cut : Nat) : List (Fin 28) :=
  (match (w.take 5).sum with
    | 6=>[(if cut≤11 then 4 else 5)]
    | 7=>[(if (w.take 2).sum≤2 then 0 else 1)]
    | 8=>[(if (w.take 2).sum≤2 then 2 else 3)]
    | _=>[])++
  (match (w.take 5).sum with
    | 8=>[(if (w.take 8).sum≤12 then 11 else 12)]
    | 9=>[6]
    | 10=>[(if (w.take 3).sum≤4 then (if cut≤5 then (if cut≤4 then 7 else 8) else 9) else 10)]
    | _=>[])++
  (match (w.take 4).sum with
    | 6=>[(if (w.take 7).sum≤10 then 16 else 17)]
    | 7=>[(if (w.take 2).sum≤2 then 13 else 14)]
    | 8=>[15]
    | _=>[])++
  (match (w.take 5).sum with
    | 6=>[(if (w.take 7).sum≤10 then 21 else 22)]
    | 7=>[(if (w.take 2).sum≤2 then 18 else 19)]
    | 8=>[20]
    | _=>[])++
  (match (w.take 3).sum with
    | 6=>[(if (w.take 6).sum≤10 then 26 else 27)]
    | 7=>[(if (w.take 1).sum≤2 then 23 else 24)]
    | 8=>[25]
    | _=>[])

end DiskCovering.N30.Lower.B18.K10.Caps.Double.B18Actual.TenCapDouble
