module

public import DiskCovering.N29.Lower.B17.K10.Zero.EarlyExit
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainExit
public import DiskCovering.N29.Lower.B17.K10.Single.Eight
public import DiskCovering.N29.Lower.B17.K10.Single.FiveTickets
meta import DiskCovering.N29.Lower.B17.K10.Single.FiveTickets
public import DiskCovering.N29.Lower.B17.K10.Single.ChordWallet
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordWallet
public import DiskCovering.N29.Lower.B17.K10.Single.Nine
meta import DiskCovering.N29.Lower.B17.K10.Single.Nine
public import DiskCovering.N29.Lower.B17.K10.Single.PairExit
public import DiskCovering.N29.Lower.B17.K10.Single.Sharp
public import DiskCovering.N29.Lower.B17.K10.Single.SevenCashBank
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenCashBank
public import DiskCovering.N29.Lower.B17.K10.Single.SevenCashPay
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenCashPay
public import DiskCovering.N29.Lower.B17.K10.Single.SevenStarMap
public import DiskCovering.N29.Lower.B17.K10.SecondAreaSign
public import DiskCovering.N29.Lower.B17.K10.WordPatchExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainExit
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenStarMap

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.Classification.OriginalArea K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

theorem closed (A:Source C) (AU:Autonomous d m r D.labels S) (M:CappedMinimum 29 n r d)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (one:(origins D hb).card=1) (key:C.key=470) (star:RealStars A.chart):False:=by
  let slot:Nat:=(if A.chart.swap then 2 else 0)+(if A.reverse then 1 else 0)
  have allowed:slot∈([0,1,2,3]:List Nat):=by cases h:A.chart.swap <;> cases b:A.reverse <;> simp [slot,h,b]
  have offer:=List.all_eq_true.mp (List.all_eq_true.mp coverage A.ticket A.listed) slot allowed
  obtain ⟨sheet,record,matchAt⟩:=List.any_eq_true.mp offer
  obtain ⟨zero,ordinary,pose,atMost⟩:=of_decide_eq_true matchAt
  have sw:sheet.model.swap=A.chart.swap:=by rw [Model.swap,pose];cases h:A.chart.swap <;> cases b:A.reverse <;> simp [slot,h,b]
  have rv:sheet.model.rev=A.reverse:=by rw [Model.rev,pose];cases h:A.chart.swap <;> cases b:A.reverse <;> simp [slot,h,b]
  obtain ⟨base,num⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid sheet record)
  obtain ⟨positive,fees⟩:=Bool.and_eq_true_iff.mp base
  obtain ⟨_,n1,n2⟩:=of_decide_eq_true num
  obtain ⟨G⟩:=actual_chart A M AU coarse cap key sheet.model zero ordinary sw rv ⟨n1,n2⟩
  have sourcePaid : A.ticket.valid=true := List.all_eq_true.mp bank_ok _ A.listed
  have sourceBill : A.ticket.bill<0 := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sourcePaid).1).1
  obtain ⟨signedRows,schur⟩:=Bool.and_eq_true_iff.mp positive
  have bill : sheet.book.bill<0 := lt_of_le_of_lt atMost sourceBill
  apply impossible sheet.book (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true bill,(Bool.and_eq_true_iff.mp signedRows).2⟩,schur⟩) G.V
  intro row mem
  obtain ⟨⟨a,w⟩,inSheet,rfl⟩:=List.mem_map.mp mem
  exact physical A AU M hn full coarse cap inner one key sheet.model sw G star a
    (List.all_eq_true.mp fees (a,w) inSheet)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleFive
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Zero.Classification.SeventeenTen.FanLength.ZeroSource

def ticket (i : Fin 55) : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Ticket := tickets[i.val]'(by rw [count];exact i.isLt)

theorem selected : ∀ k : Fin 471, Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=5 →
    ∃ i : Fin 55, DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tk (ticket i)=k ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.rate (ticket i)=0 := by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (inner : Inner D Q) (one : (origins D hb).card=1) : ¬(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=5) := by
  rintro ⟨lo,hi⟩
  obtain ⟨i,align,zero⟩:=selected C.key lo hi
  have ok : SingleChord.Physical.check (ticket i)=true:=List.all_eq_true.mp paid _ (List.getElem_mem _)
  let k : SingleChord.Physical.Model:=⟨ticket i,ok⟩
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have upper:=SingleChord.Physical.total C A M hn coarse cap inner k align T pos (by simp [k,zero])
  have lower:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.weighted_nine M A C.patch hn coarse cap T pos one
  linarith only [lower,upper]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleFive
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

theorem excluded (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (A:Autonomous d m r D.labels S) (M:CappedMinimum 29 n r d)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (near:Adjacent D S) (link:decide (∃ f∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key,10∈f ∧ 11∈f)=true) (one:(origins D hb).card=1)
    (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=7) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):False:=by
  have key:=only_sevens C.key lo hi
  obtain ⟨src⟩:=original C A M hn coarse cap inner near link one lo hi
  apply Cash.closed src A M hn full coarse cap inner one key
  intro i marked b
  simpa only [key] using Stars.mapped src.chart M A inner cap key i marked b
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset aligned four high paidRun source_member word)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner inner innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem linked (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (inner : Inner D Q) (near : Adjacent D Q) :
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked C.key=true := by
  obtain ⟨x,y,xy,set,_,adj,_⟩:=near
  let v:=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose
  have d10: v 10∈Q\shell Q (positiveOwners d) D.labels.1:=(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner 10 (by decide)).1
  have d11: v 11∈Q\shell Q (positiveOwners d) D.labels.1:=(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner 11 (by decide)).1
  obtain ⟨f,fm,pair⟩:=Finset.mem_biUnion.mp (mem_neighbors.mp adj)
  have both:= (Finset.mem_powersetCard.mp pair).1
  have xmem:x∈f:=both (by simp)
  have ymem:y∈f:=both (by simp)
  have deep : x∈B15.Classification.FifteenOuter.deep D Q := by
    change x∈Q\shell Q (positiveOwners d) D.labels.1
    rw [set]
    exact Finset.mem_insert_self _ _
  have src : f∈onBlock D.labels.1 Q :=
    Finset.mem_filter.mpr ⟨fm,(Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.original_block C M A).incident_in A deep fm xmem⟩
  obtain ⟨t,tm,tf⟩:=Finset.mem_image.mp ((Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key C.pose C.agrees).symm ▸ src)
  have member (k : Fin 12) (h : v k∈f) : k∈t := by
    rw [←tf] at h
    obtain ⟨j,jm,eq⟩:=Finset.mem_map.mp h
    exact v.injective eq ▸ jm
  rw [set] at d10 d11
  simp only [Finset.mem_insert,Finset.mem_singleton] at d10 d11
  apply decide_eq_true
  exact ⟨t,tm,member 10 (d10.elim (fun eq=>eq.symm ▸ xmem) (fun eq=>eq.symm ▸ ymem)),
     member 11 (d11.elim (fun eq=>eq.symm ▸ xmem) (fun eq=>eq.symm ▸ ymem))⟩

def address (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) := recover p (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)
def sheetAt (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) := packet C.key (address C E p) (usedWord (oriented C.cumulative p) (word E))

/-- The original marked shell vertex chooses a chart on any matching catalogue pose. -/
theorem geometry (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
    let b:=oriented C.cumulative p
    ∃ H : PhysicalDiagram (centers b d) (marks b mark) r, H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧
      ∃ Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheetAt C E p), Z.label=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p := by
  let b:=oriented C.cumulative p
  let e:=address C E p
  let w:=usedWord b (word E)
  have aligned : act p e=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked := (inverse p _ e).1
  obtain ⟨H,faces,edges⟩:=actual_diagram D M cap b
  obtain ⟨t,listed,family⟩:=boundary C E b
  have sync:=boundary_labels C E e p aligned
  have charts (j : Fin 39) : (Central.Classification.SeventeenCentral.SourceRods.row (sheetAt C E p) j).map (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p)∈H.labels.1 := by
    rw [faces]
    by_cases q : j.val<27
    · exact outer_face C E ok e p aligned ⟨j.val,q⟩
    · let i : Fin 12:=⟨j.val-27,by omega⟩
      have eq : (⟨27+i.val,by omega⟩:Fin 39)=j := Fin.ext (by dsimp [i];omega)
      rw [←eq];exact central_face C E e p agrees w i
  let Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheetAt C E p):=⟨DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p,t,by rw [sync,edges];exact listed,by rw [sync];exact family,charts⟩
  exact ⟨H,faces,edges,Z,rfl⟩

theorem physical (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
    let b:=oriented C.cumulative p
    ∃ H : PhysicalDiagram (centers b d) (marks b mark) r,
      H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧
      ∃ Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheetAt C E p), Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn Z) := by
  obtain ⟨H,faces,edges,Z,_⟩:=geometry C M cap E ok p agrees
  let b:=oriented C.cumulative p
  have minimum : CappedMinimum 29 n r (centers b d) := by
    cases eq : b with
    | false => simpa only [centers,eq,Bool.false_eq_true,ite_false] using M
    | true => simpa only [centers,eq,ite_true] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  exact ⟨H,faces,edges,Z,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.draw Z minimum⟩

def Live (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) :=
  5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked C.key=true ∧
  ∀ E : EarOffset (origins D hb) C.frame C.cumulative,∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p →
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed (sheetAt C E p) DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank=false ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.result (sheetAt C E p)=false

theorem original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29)
    (coarse : 10/49≤r) (inner : Inner D Q) (near : Adjacent D Q)
    (one : (origins D hb).card=1) (short : ∀ j,paidRun C.cumulative j≤3) : Live C := by
  have bound (v : Fin 12) (big : 10≤v.val) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key v≤8 := by
    obtain ⟨inside,eq⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner v big
    have size:=C.degrees _ inside;omega
  have link:=linked C M A inner near
  obtain ⟨x,y,_,deepSet,_,_,_,_,_,_,four,_⟩:=near
  have lower (v : Fin 12) (big : 10≤v.val) : 5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key v := by
    obtain ⟨h,e⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner v big
    rw [e]
    exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.degree M A P hn coarse cap one four (deepSet ▸ h)
  have lo : 5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key:=le_min (lower 10 (by decide)) (lower 11 (by decide))
  have hi : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤8:=max_le (bound 10 (by decide)) (bound 11 (by decide))
  refine ⟨lo,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.degree_max C M A hn coarse cap inner one lo hi,link,?_⟩
  intro E p agrees
  obtain ⟨_,_,_,Z,⟨T⟩⟩:=physical C M cap E (source_member E short) p agrees
  exact ⟨DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.graph_closed _ _ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.verified T.winds M.covering.1 cap T.disk T.bounds,
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_cycle T.winds M.covering.1 cap T.bounds⟩

def coordinates (S : Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover :=
  S.toCoordinates

structure Supply (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover where
  second_circle : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Original (coordinates toSource)
  frontier : ∃ (F : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Frame D Q) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F (coordinates toSource)), DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.chordsSeparated W ∧ ∀ i,0≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.oriented W i
  one_ear : (origins D hb).card=1
  one_live : (origins D hb).card=1 → Live (coordinates toSource)
  one_quarter : (origins D hb).card=1 → ∀ T:Orientation D.labels,(∀f,0<tripleArea d (T.val f)) →
    (2483165/100000:ℝ)<(∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)-(1/4:ℝ)*(∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle d f)
  one_nine : (origins D hb).card=1 → ∀ T:Orientation D.labels,(∀f,0<tripleArea d (T.val f)) →
    (232218/10000:ℝ)<(∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)-(9/20:ℝ)*(∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle d f)
  one_area : (origins D hb).card=1 → ∀ T:Orientation D.labels,(∀f,0<tripleArea d (T.val f)) →
    (268416/10000:ℝ)<∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f
  one_degrees : (origins D hb).card=1 → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low (coordinates toSource).key=6 ∧
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high (coordinates toSource).key≤7 ∧ (coordinates toSource).key∉DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.firstSixes

theorem supply (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r)
    (inner : Inner D Q) (near : Adjacent D Q) (full : Q=Finset.univ\positiveOwners d) (src : Nonempty (Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb M.covering)) :
    Nonempty (Supply D Q hb M.covering) := by
  obtain ⟨S⟩:=src
  let C:=coordinates S
  have link : Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked C.key=true := linked C M A inner near
  have joint : ∃ f∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key,10∈f ∧ 11∈f := by
    unfold Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked at link
    exact of_decide_eq_true link
  refine ⟨⟨S,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.original C M cap near,?_,?_,fun one=>original C M cap A P hn coarse inner near one (S.single one),
    fun one T pos=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.weighted_quarter M A P hn coarse cap T pos one,
    fun one T pos=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.weighted_nine M A P hn coarse cap T pos one,
    fun one T pos=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp.lower_area D M A P hb hn coarse cap T pos one,
    ?_⟩⟩
  · obtain ⟨F⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.frame M cap near
    obtain ⟨R⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.original F C inner (decide_eq_true joint)
    obtain ⟨W⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.winding C F R M cap
    exact ⟨F,W,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.separated W M,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.order W M cap⟩
  · have no_zero : (origins D hb).card≠0:=fun z=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain.excluded S M A hn full cap z link
    have no_two:=S.fewer_ears inner near
    have lim:=DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap hn.le
    omega
  · intro one
    have live:=original C M cap A P hn coarse inner near one (S.single one)
    have five:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleFive.original C M A hn coarse cap inner one
    have paid:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.original_closed C M A hn full coarse cap inner near (decide_eq_true joint) one
    have order : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key:=(min_le_left ..).trans (le_max_left ..)
    have low:=live.1;have high:=live.2.1
    have noFive : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≠5:=by
      intro eq
      rcases (show Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=5 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7 by omega) with h|h|h
      · exact five ⟨eq,h⟩
      · exact paid (Or.inl ⟨eq,Or.inl h⟩)
      · exact paid (Or.inl ⟨eq,Or.inr h⟩)
    have noSeven : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≠7:=fun eq=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.excluded C A M hn full coarse cap inner near
      (decide_eq_true joint) one eq (by omega)
    change Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 ∧ C.key∉DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.firstSixes
    exact ⟨by omega,high,fun h=>paid (Or.inr h)⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree
