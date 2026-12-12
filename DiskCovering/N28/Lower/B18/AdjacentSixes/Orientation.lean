module

public import DiskCovering.N28.Lower.B18.AdjacentSixes.Domain
public import DiskCovering.N28.Lower.Energy.BandWords
meta import DiskCovering.N28.Lower.B18.AdjacentSixes.Domain
meta import DiskCovering.N28.Lower.Energy.BandWords

@[expose] public section

namespace DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords

def atMark (r : Move) (i : Fin 8) : Nat := (r.turn+(if r.flip then 8-i.val else i.val))%8
def pairKey (i j : Nat) := ascii (toString (min i j) ++ "_" ++ toString (max i j))

def choices : List Move := [⟨false,0⟩,⟨false,4⟩,⟨true,0⟩,⟨true,4⟩]
def move (i j : Fin 8) : Move :=
  (choices.find? fun r => DiskCovering.N28.Lower.B18.AdjacentSixes.Domain.sourceKeys.contains (pairKey (atMark r i) (atMark r j))).getD default

theorem original_pairs : ∀ i j : Fin 8,i≠j →
    ((move i j).turn=0 ∨ (move i j).turn=4) ∧
    pairKey (atMark (move i j) i) (atMark (move i j) j) ∈ DiskCovering.N28.Lower.B18.AdjacentSixes.Domain.sourceKeys := by native_decide

theorem at_pair (i j : Fin 8) (h : i≠j) : ∃ r : Move, (r.turn=0 ∨ r.turn=4) ∧
    ∃ b ∈ blocks, ∃ row ∈ b.2.rows, row.key = pairKey (atMark r i) (atMark r j) ∧
      (∀ z : Site → Point, ¬ (∀ q ∈ row.charges, q.Physical z)) := by
  obtain ⟨hmove,hk⟩ := original_pairs i j h
  exact ⟨move i j,hmove,DiskCovering.N28.Lower.B18.AdjacentSixes.Domain.at_source _ hk⟩

end DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation
