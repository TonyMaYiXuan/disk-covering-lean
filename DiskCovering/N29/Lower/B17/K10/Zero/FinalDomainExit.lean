module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group00
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group01
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group02
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group03
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group04
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group00
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group01
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group02
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group03
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group04

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check high)
def sheets : List (List (Fin 471 × DiskCovering.Exact.Certificate.CompactStream.Payload)) := [DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group00.pages, DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group01.pages, DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group02.pages, DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group03.pages, DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group04.pages]
def pages := sheets.flatten

theorem pages_paid : ∀ p ∈ pages, check p.1 (words (kind p.1)) (array p.2) = true := by
  intro p mem
  obtain ⟨group, member, onPage⟩ := List.mem_flatten.mp mem
  simp only [sheets, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group00.priced p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group01.priced p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group02.priced p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group03.priced p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group04.priced p onPage

theorem linked_pages : ∀ (k : Fin 471), DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked k = true → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k ≤ 8 → pages.any (fun p => decide (p.1 = k)) = true := by native_decide

theorem closed_data : pages.all (fun p => !((array p.2).contains 0)) = true := by
  apply List.all_eq_true.mpr
  intro p mem
  obtain ⟨group, member, onPage⟩ := List.mem_flatten.mp mem
  simp only [sheets, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group00.closed p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group01.closed p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group02.closed p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group03.closed p onPage
  · exact DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainGroups.Group04.closed p onPage

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check checked original word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

attribute [local irreducible] pages words array

private theorem zero_mem_of_check {k : Fin 471} {w fees : Array Nat} {v : Nat}
    (ok : check k w fees=true) (hit : present w v=true)
    (selected : fees.getD (index w v) 0=0) : 0∈fees := by
  have pos : w[index w v]?=some v := of_decide_eq_true hit
  have bound : index w v<w.size := by
    by_contra! tooBig
    rw [Array.getElem?_eq_none tooBig] at pos
    cases pos
  change (decide (w.size=fees.size) && _)=true at ok
  have len : w.size=fees.size := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have paidIndex : index w v<fees.size := bound.trans_eq len
  have got : fees[index w v]=0 :=
    (Array.getElem_eq_getD (h:=paidIndex) 0).trans selected
  exact got ▸ Array.getElem_mem paidIndex

theorem located (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (cap : r≤(Root.cap:ℝ)) (zero : (origins D hb).card=0) (link : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked (actual S).key=true) :
    ∃ p∈pages, p.1=(actual S).key ∧ 0∈array p.2 := by
  let k:=(actual S).key
  have hit : pages.any (fun p=>decide (p.1=k))=true := linked_pages k link X.upper
  obtain ⟨p,mem,key⟩:=List.any_eq_true.mp hit
  have eq:p.1=k:=of_decide_eq_true key
  let w:=words (kind p.1)
  let v:=digitWord (spun X.word X.shift X.reverse)
  have originalWord:=original S X M hn full cap zero
  have inWords : present w v=true:=by
    change present (words (kind p.1)) v=true
    rw [eq]
    exact dictionary _ _ originalWord X.shift X.reverse
  have checked : check p.1 w (array p.2)=true := pages_paid p mem
  have selected:=remaining S X M A hn full cap zero p.1 w (array p.2) eq checked inWords
  exact ⟨p,mem,eq,zero_mem_of_check checked inWords selected⟩

/-- Every physical zero-ear disk selects a fully priced original word and pose. -/
theorem excluded (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (cap : r≤(Root.cap:ℝ)) (zero : (origins D hb).card=0)
    (link : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked (actual S).key=true) : False := by
  obtain ⟨X⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.original S zero
  obtain ⟨p,m,_,gap⟩:=located S X M A hn full cap zero link
  have clear : !((array p.2).contains 0)=true := List.all_eq_true.mp closed_data p m
  have present : (array p.2).contains 0=true := Array.contains_eq_true_of_mem gap
  rw [present] at clear
  exact Bool.false_ne_true clear

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
