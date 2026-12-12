module

public import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral
public import DiskCovering.N29.Lower.B17.Central.FaceOrder
public import DiskCovering.N29.Lower.B17.Central.AnnularFrame

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {sheet : Central.Classification.SeventeenCentral.SourceRods.Word} {A : Layout D sheet}
def sitePoint (P : Drawn A) (v : Fin 29) :=P.points (17+v.val)
theorem face (P : Drawn A) (i : Fin 39) (a : Fin 29) (m : a∈Central.Classification.SeventeenCentral.SourceRods.row sheet i) :
    length (vsub (P.points (46+i.val)) (sitePoint P a))≤r :=
  P.bounds _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,m,rfl⟩⟩))
theorem adjacent (P : Drawn A) (j : Slot) (a : Fin 29) (whereAt : a=Central.Classification.SeventeenCentral.Annular.o j ∨ a=Central.Classification.SeventeenCentral.Annular.o (j+1)) :
    length (vsub (P.points j.val) (sitePoint P a))≤r := by
  apply P.bounds (j.val,17+a.val)
  apply Finset.mem_union_left
  refine Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,?_⟩
  rcases whereAt with rfl|rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
theorem three (P : Drawn A) (i : Fin 39) (a b : Fin 29) (j : Slot)
    (m : a∈Central.Classification.SeventeenCentral.SourceRods.row sheet i) (q : b∈Central.Classification.SeventeenCentral.SourceRods.row sheet i) (atEnd : a=Central.Classification.SeventeenCentral.Annular.o j ∨ a=Central.Classification.SeventeenCentral.Annular.o (j+1)) :
    length (vsub (P.points j.val) (sitePoint P b))≤3*r := by
  let z:=P.points (46+i.val)
  have first:=adjacent P j a atEnd;have second:=face P i a m;have third:=face P i b q
  rw [length_vsub_swap] at second
  linarith only [first,second,third,length_vsub_triangle (P.points j.val) (sitePoint P a) z,
    length_vsub_triangle (P.points j.val) z (sitePoint P b)]
theorem last_row (w : Central.Classification.SeventeenCentral.SourceRods.Word) (i : Fin 12) :
    Central.Classification.SeventeenCentral.SourceRods.row w ⟨27+i.val,by have h:=i.isLt;omega⟩=(Central.Classification.SeventeenCentral.Network.faceAt w.shape i).image Central.Classification.SeventeenCentral.Annular.inner := by
  have a : ¬27+i.val<17:=by omega
  have b : ¬27+i.val<27:=by omega
  simp only [Central.Classification.SeventeenCentral.SourceRods.row,ite_eq_right a,ite_eq_right b,Nat.add_sub_cancel_left,Central.Classification.SeventeenCentral.Network.faceAt,Central.Classification.SeventeenCentral.Network.wordAt]
  apply Finset.image_congr;intro v _;exact (by decide : ∀ v : Fin 12,Central.Classification.SeventeenCentral.SourceRods.site (17+v.val)=Central.Classification.SeventeenCentral.Annular.inner v) v

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General
