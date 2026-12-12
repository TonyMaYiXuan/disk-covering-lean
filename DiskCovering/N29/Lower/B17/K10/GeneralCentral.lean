module

public import DiskCovering.N29.Lower.B17.K10.DrawnContacts
public import DiskCovering.N29.Lower.B17.K10.EightFilter

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {sheet : Central.Classification.SeventeenCentral.SourceRods.Word} {A : Layout D sheet}
theorem central_edge (P : Drawn A) (a b : Central.Classification.SeventeenCentral.Annular.ShellSlot) (shared : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shared sheet.shape a b=true) :
    length (vsub (sitePoint P (Central.Classification.SeventeenCentral.Annular.sh a)) (sitePoint P (Central.Classification.SeventeenCentral.Annular.sh b)))≤2*r := by
  obtain ⟨j,_,t⟩:=List.any_eq_true.mp shared
  obtain ⟨left,right⟩:=of_decide_eq_true t
  let i : Fin 39:=⟨27+j.val,by have h:=j.isLt;omega⟩
  have bound (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (m : Fin.castAdd 2 s∈Central.Classification.SeventeenCentral.Network.faceAt sheet.shape j) :
      length (vsub (P.points (46+i.val)) (sitePoint P (Central.Classification.SeventeenCentral.Annular.sh s)))≤r:=by
    apply face P;rw [show Central.Classification.SeventeenCentral.SourceRods.row sheet i=_ from last_row sheet j]
    exact Finset.mem_image_of_mem _ m
  have l:=bound a left;rw [length_vsub_swap] at l
  linarith only [l,bound b right,length_vsub_triangle (sitePoint P (Central.Classification.SeventeenCentral.Annular.sh a)) (P.points (46+i.val)) (sitePoint P (Central.Classification.SeventeenCentral.Annular.sh b))]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General
