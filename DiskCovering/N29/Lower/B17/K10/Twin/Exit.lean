module

public import DiskCovering.N29.Lower.B17.K10.Twin.OriginalCosts

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner inner perpendicular radial ratio)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (limit)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
open DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem excluded (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (inner : Inner D Q) (adjacent : Adjacent D Q) :
    (origins D hb).card≠2:=by
  intro two
  rcases from_original C M cap inner adjacent two with five|live
  · exact TwinFive.excludes C M A C.patch coarse cap hn inner two five
  obtain ⟨t,used,x,y,distinct,deep,_,_,chord,_,drawn⟩:=live
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  obtain ⟨b,dir⟩:=Frame.orientation C t A M hn full coarse cap T
  obtain ⟨s,selected⟩:=Placed.select C M A hn full coarse cap t used drawn (chord hb two).1 distinct b (two_site_disk inner deep)
  obtain ⟨W⟩:=Placed.contacts C M cap t used drawn selected
  have ⟨limit,budget⟩:=Frame.totals W drawn M A hn full coarse cap T pos dir two
  have pieces:=Regions.pays (Regions.for_drawn t used s W.active W.same_left W.same_right) limit budget.le
  obtain ⟨probes,vacancies,equalities⟩:=Costs.contact_rules W
  obtain ⟨near,perpendicular,ratio⟩:=Costs.deep_rules W drawn distinct M
  have radial:=Costs.radius_rules W M cap
  have moment:=Costs.moment_rule W M cap
  apply Form.impossible s W.active W.centers
  intro fee hit
  simp only [Form.Row.rules,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hit
  rcases hit with c|rfl|c|rfl|c|c|c|c|c
  · exact probes _ c
  · exact near
  · exact pieces _ c
  · exact moment
  · exact perpendicular _ c
  · exact radial _ c
  · exact vacancies _ c
  · exact ratio _ c
  · exact equalities _ c
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
