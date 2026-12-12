module

public import DiskCovering.N28.Lower.B16.LowDegree.RingDomain
public import DiskCovering.N28.Lower.Classification.ClippedAnnulus

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SupportHistogram
open Geometry.Basic (length)
open Classification.AnnularOrbit
open scoped BigOperators
def endpoint (w : List Nat) (i : Fin w.length) : Fin 16 := Fin.ofNat 16 ((w.take (i.val+1)).sum)
def frequency (w : List Nat) (a : Fin 16) := (Finset.univ.filter (fun i => endpoint w i=a)).card
def singles (w : List Nat) := (Finset.univ.filter (fun a => frequency w a=1)).card
def multiples (w : List Nat) := (Finset.univ.filter (fun a => 2≤frequency w a)).card

open scoped Classical
noncomputable section

theorem card_comp {α β : Type*} [Fintype α] [Fintype β] (e : α≃β)
    (P : β→Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a => P (e a))).card=(Finset.univ.filter P).card := by
  rw [Finset.card_filter,Finset.card_filter]
  exact e.sum_comp (fun b => if P b then 1 else 0)

end
end DiskCovering.N28.Lower.B16.LowDegree.SupportHistogram
