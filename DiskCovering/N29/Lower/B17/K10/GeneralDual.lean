module

public import DiskCovering.N29.Lower.B17.K10.DrawnContacts
public import DiskCovering.N29.Lower.B17.K10.SparsePriceExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s}

def sourceEdges (s : Central.Classification.SeventeenCentral.SourceRods.Word) : List (Nat × Nat) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rodList s
def sourceCheck (s : Central.Classification.SeventeenCentral.SourceRods.Word) (f : PriceForm) (codes : List Nat) := positive f && budget f && routes f (sourceEdges s) codes

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
theorem no_dual (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (f : PriceForm) (codes : List Nat) :
    sourceCheck s f codes=false := by
  cases h : sourceCheck s f codes with
  | false=>rfl
  | true=>
    simp only [sourceCheck,routes,Bool.and_eq_true] at h
    have full:=h.2.2
    apply False.elim;apply exclude_energy_general P L cap f h.1.1 h.1.2
    apply priced_energy_bound L.covering.1
    intro e inc
    obtain ⟨i,index⟩:=List.mem_iff_getElem?.mp inc
    have path:=List.all_eq_true.mp full (e,i) (List.mk_mem_zipIdx_iff_getElem?.mpr index)
    apply checkPath_sound L.covering.1 _ path
    intro uv yes
    exact P.bounds uv (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.mem_rodList (sheet := s) (uv := uv) |>.mp yes)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
