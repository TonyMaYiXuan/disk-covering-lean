module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical
public import DiskCovering.N29.Lower.B17.K10.Zero.ProfileExit
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset columns word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Zero.Classification.SeventeenTen.FanLength.ZeroSource B16.Classification.SixteenRoleBudget DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped Classical BigOperators Fin.NatCast

def endOwner (w : Central.Classification.SeventeenCentral.SourceRods.Word) (s : Fin 10) : Slot :=
  ((Central.Classification.SeventeenCentral.SourceRods.read w (((s.val+10-w.ear.val)%10+1)%10)%17).toNat:Nat)
def ownerLabel (i : Slot) : Fin 29:=Central.Classification.SeventeenCentral.SourceRods.site i.val
def shellLabel (i : Fin 10) := Central.Classification.SeventeenCentral.SourceRods.shellAt i.val
def ownerCount (w : Central.Classification.SeventeenCentral.SourceRods.Word) (i : Slot) := (Finset.univ.filter (fun s=>endOwner w s=i)).card
def wrongProfile (w : Central.Classification.SeventeenCentral.SourceRods.Word) := decide
    ((∀ s : Fin 10,∃ j : Fin 39,{shellLabel s,shellLabel (s+1),ownerLabel (endOwner w s)}=Central.Classification.SeventeenCentral.SourceRods.row w j) ∧
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.histogram (ownerCount w)∉Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.allowed)

private theorem site_classes : Function.Injective ownerLabel ∧ Function.Injective shellLabel ∧
    (∀ i : Slot,(ownerLabel i).val<17) ∧ ∀ s : Fin 10,¬(shellLabel s).val<17:=by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

/-- Supplier multiplicities are recovered by counting the actual one-owner faces incident to each original owner. -/
theorem profile (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) : wrongProfile (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p)=false := by
  let w:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p
  obtain ⟨z,who,rows⟩:=labeled C M cap E ok p agrees
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨chosen,absent⟩:=of_decide_eq_true h
  let O:=positiveOwners d
  let x:=z ∘ shellLabel
  let y:=z ∘ ownerLabel
  let o:=y ∘ endOwner w
  have inj : Function.Injective y:=z.injective.comp site_classes.1
  have sy (i) : y i∈O:=(who _).2 (site_classes.2.2.1 i)
  have nx (i) : x i∉O:=fun h=>site_classes.2.2.2 i ((who _).1 h)
  have actual (s : Fin 10) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.triples x o s∈D.labels.1:=by
    obtain ⟨j,id⟩:=chosen s
    have got:=rows j
    change (Central.Classification.SeventeenCentral.SourceRods.row w j).map z∈D.labels.1 at got
    rw [←id] at got
    simpa [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.triples,x,y,o,Finset.map_insert,Finset.map_singleton] using got
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ e=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le e
  have count:=(columns C.toTour.toChart full A hn short).2
  have size : (shell Q O D.labels.1).card=10 := by
    change (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)).card=10
    rw [←C.patch.vertex_set,Finset.card_image_of_injective _ C.patch.vertices.injective,
      Finset.card_univ,Fintype.card_fin,C.size]
  have attach : n<O.card+Q.card+4:=by
    have total:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
    rw [←full,Finset.card_univ,Fintype.card_fin] at total;omega
  obtain ⟨v0,o0,law,fee⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.original A cap hb attach size
  have no0 (i) : v0 i∉O:=by
    have mem:=Finset.mem_image_of_mem v0 (Finset.mem_univ i)
    rw [law.2.1] at mem;exact (Finset.mem_sdiff.mp (full ▸ (Finset.mem_filter.mp mem).1)).2
  have face0 (i) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.triples v0 o0 i∈D.labels.1:=by
    simpa only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.triples,show ∀ j : Fin 10,finRotate 10 j=j+1 by decide] using law.2.2.2 i
  let f:=fun i : Slot=>(⟨y i,sy i⟩:↥O)
  have finj : Function.Injective f:=fun i j eq=>inj (congrArg Subtype.val eq)
  have surj : Finset.univ.image f=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simp only [Finset.card_image_of_injective _ finj,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,O,hb,le_refl])
  let e : Slot≃↥O:=Equiv.ofBijective f ⟨finj,fun a=>by
    obtain ⟨i,_,hit⟩:=Finset.mem_image.mp (surj.symm ▸ Finset.mem_univ a);exact ⟨i,hit⟩⟩
  have align (i) : multiplicity O o0 (e i)=ownerCount w i:=by
    rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.original_fiber v0 o0 law.1 no0 law.2.2.1 face0 count,
      ←Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.original_fiber x o (z.injective.comp site_classes.2.1) nx (fun t=>sy (endOwner w t)) actual count]
    change (Finset.univ.filter (fun t=>y (endOwner w t)=y i)).card=_
    simp only [inj.eq_iff,ownerCount]
  have equal (pred : Nat→Prop) [DecidablePred pred] :
      (Finset.univ.filter (fun a : ↥O=>pred (multiplicity O o0 a))).card=
      (Finset.univ.filter (fun j : Slot=>pred (ownerCount w j))).card:=by
    simp only [Finset.card_filter]
    rw [←e.sum_comp (fun a=>if pred (multiplicity O o0 a) then (1:Nat) else 0)]
    simp only [align]
  change Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.enough (Finset.univ.filter (fun a : ↥O=>multiplicity O o0 a=1)).card
    (Finset.univ.filter (fun a : ↥O=>2≤multiplicity O o0 a)).card at fee
  rw [equal (·=1),equal (2≤·)] at fee
  have total : (∑ i,ownerCount w i)=10:=by simp only [ownerCount,Finset.card_filter];rw [Finset.sum_comm];simp
  exact absent (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.classes _ total fee).2

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
