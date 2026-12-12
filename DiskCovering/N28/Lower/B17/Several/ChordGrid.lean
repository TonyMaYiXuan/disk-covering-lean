module

public import DiskCovering.N28.Lower.B16.OwnerCaps.Price
public import DiskCovering.N28.Lower.B17.Several.ChordData
meta import DiskCovering.N28.Lower.B16.OwnerCaps.Price
meta import DiskCovering.N28.Lower.B17.Several.ChordData

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open B16.OwnerCaps.Radial.Grid (Cell r ang read num upperA)
open B16.OwnerCaps (energy maxTurn)
open scoped BigOperators
def pathData :=read ChordData.values
attribute [irreducible] pathData
def V (n : Nat) (i : Cell) :=num pathData (256*n+i.val)
theorem end_cash : ∀ i j : Cell,V 0 i+V 0 j≤energy i j (maxTurn i j) 12 :=by native_decide
private theorem step (n : Fin 14) : ∀ i j : Cell,V (n.val+1) i≤
    energy i j (ang i+ang j) 12+V n.val j :=by revert n; native_decide
theorem amount (m : Fin 2) : ∀ i : Cell,((35-m.val:Nat):ℚ)*upperA<
    V 0 i+V (14-m.val) i+24*(3141592/10^6) :=by revert m; native_decide

theorem chain {n : Nat} (hn : n≤14) (s : Nat→Cell) :
    V n (s 0)≤(∑ j∈Finset.range n,energy (s j) (s (j+1)) (ang (s j)+ang (s (j+1))) 12)+V 0 (s n) :=by
  induction n generalizing s with
  | zero=>simp
  | succ n ih=>
    have t:=step ⟨n,by omega⟩ (s 0) (s 1)
    have b:=ih (by omega) (fun i=>s (i+1))
    rw [Finset.sum_range_succ']
    linarith only [t,b]
end DiskCovering.N28.Lower.B17.Several
