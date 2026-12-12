module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWindow
public import DiskCovering.N29.Lower.B17.K10.BoxSchur
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset checked word)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 DiskCovering.Exact.Certificate

structure Header where
  key:Fin 471
  earIndex:Fin 10
  box:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Window
  deriving DecidableEq,Inhabited

def Header.from (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record):Header:=⟨c.key,c.earIndex,c.data.box⟩

structure Page where
  source:CompactStream.Payload
  count:Nat
  priced:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.completeBlockStream source count=true
  keys:Array Header
  keys_eq:keys=(((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.rowsStream source).getD []).map Header.from).toArray

def Page.ofStream (src:CompactStream.Payload) (n:Nat)
    (paid:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.completeBlockStream src n=true):Page:=
  ⟨src,n,paid,(((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.rowsStream src).getD []).map Header.from).toArray,rfl⟩

theorem Page.recover (p:Page) {i:Nat} {h:Header} (atIndex:p.keys[i]?=some h):
    ∃ c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record,Header.from c=h ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.checked c=true:=by
  have paid:=p.priced
  unfold DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.completeBlockStream at paid
  cases read:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.rowsStream p.source with
  | none=>simp [read] at paid
  | some cs=>
    have names:p.keys=(cs.map Header.from).toArray:=by simpa [read] using p.keys_eq
    rw [names] at atIndex
    have member:h∈(cs.map Header.from).toArray:=Array.mem_of_getElem? atIndex
    have listed:h∈cs.map Header.from:=by simpa using member
    obtain ⟨c,mem,eq⟩:=List.mem_map.mp listed
    exact ⟨c,eq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.member_checked_stream p.priced read mem⟩

def «matches» (k:Fin 471) (e:Fin 10) (w:List Int) (h:Header):Bool:=
  decide (h.key=k ∧ h.earIndex=e) && (List.finRange 11).all (fun i=>decide (h.box.lo.get i≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w i.val ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w i.val≤h.box.hi.get i))

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
theorem rejected (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (ok:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (page:Page) (i:Nat) (hdr:Header)
    (record:page.keys[i]?=some hdr):«matches» C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p)
      (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)) hdr=false:=by
  apply Bool.eq_false_iff.mpr;intro hit
  obtain ⟨c,rfl,paid⟩:=page.recover record
  obtain ⟨pair,cuts⟩:=Bool.and_eq_true_iff.mp hit
  obtain ⟨key,ear⟩:=of_decide_eq_true pair
  exact excluded C M cap E ok p agrees c paid key.symm ear.symm
    (fun j=>of_decide_eq_true (List.all_eq_true.mp cuts j (List.mem_finRange _)))
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window
