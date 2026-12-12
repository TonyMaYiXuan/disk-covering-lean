module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Zero.EarlyExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Zero.EarlyExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (word)
open Central.Classification.SeventeenCentral
def groups : List (List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat)) := [FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block000Charts.pages, FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block001Charts.pages, FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block002Charts.pages, FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block003Charts.pages]
def pages := groups.flatten

theorem pages_ok : ∀ p ∈ pages, chartCheck p.1 p.2 = true := by
  intro p mem
  obtain ⟨grp, hgrp, hp⟩ := List.mem_flatten.mp mem
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hgrp
  rcases hgrp with rfl | rfl | rfl | rfl
  · exact FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block000Charts.paid p hp
  · exact FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block001Charts.paid p hp
  · exact FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block002Charts.paid p hp
  · exact FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block003Charts.paid p hp

def chartBank := pages.flatMap (fun p => chartRows p.1)
/-- A sorted integer key permits binary lookup of every actual (central type, raw exterior). -/
def chartIds := (chartBank.map (fun row => row.shape.val * 6197 + row.word.val)).mergeSort (· ≤ ·) |>.toArray
def locateChart (v : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | fuel + 1, l, h => if l ≥ h then l else
    let m := (l + h) / 2
    if chartIds.getD m 0 < v then locateChart v fuel (m + 1) h else locateChart v fuel l m
def present (v : Nat) := chartIds[locateChart v 16 0 chartIds.size]? = some v
instance (v : Nat) : Decidable (present v) := by unfold present; infer_instance
theorem sourceAddress : ∀ rt ∈ records, ∀ item ∈ sourceWords rt.family, present (rt.pattern * 6197 + item.1) := by native_decide
theorem chart_positive : ∀ row ∈ chartBank, ∀ s b, choice row s b ≠ 0 := by native_decide
theorem hasChart {v : Nat} (h : present v) : ∃ row ∈ chartBank, row.shape.val * 6197 + row.word.val = v := by
  have mem : v ∈ chartIds := Array.mem_of_getElem? h
  have sorted : v ∈ (chartBank.map (fun row => row.shape.val * 6197 + row.word.val)).mergeSort (· ≤ ·) := by simpa [chartIds] using mem
  exact List.mem_map.mp (List.mem_mergeSort.mp sorted)
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (four high word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem sparse_out (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ))
    (zero : (origins D hb).card=0) : ¬DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.sparse (actual S) X.word:=by
  rintro ⟨rt,hit,_,lookup,_⟩
  obtain ⟨inBank,shape⟩:=List.mem_filter.mp hit
  have key : rt.pattern=(actual S).key.val:=of_decide_eq_true shape
  obtain ⟨row,member,code⟩:=hasChart (sourceAddress rt inBank _ lookup)
  rw [key] at code
  have i:=row.word.isLt;have j:=X.word.isLt
  have same : row.shape=(actual S).key:=Fin.ext (by omega)
  have word : row.word=X.word:=Fin.ext (by omega)
  obtain ⟨p,page,mem⟩:=List.mem_flatMap.mp member
  have free:=chart_remaining S X M hn full cap zero p.1 p.2 (pages_ok p page) row mem same word
  exact (chart_positive row (List.mem_flatMap.mpr ⟨p,page,mem⟩) X.shift X.reverse) free

theorem nonsparse_grade (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ)) (zero : (origins D hb).card=0) :
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass (actual S).key≤1 ∨
    (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass (actual S).key=3 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.marks X.word%2=1) ∨
    (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass (actual S).key=4 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.marks X.word/2≠0):=by
  have four:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Early.word_four X
  have noSparse:=sparse_out S X M hn full cap zero
  rcases X.route with early|⟨_,small|five|high|sp⟩
  · omega
  · have h:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass (actual S).key≠2:=by
      have grade:=X.upper
      unfold DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass;split_ifs <;> omega
    exact Or.inl (by omega)
  · exact Or.inr (Or.inl five)
  · exact Or.inr (Or.inr ⟨high.1,by rcases high.2 with l|u <;> omega⟩)
  · exact (noSparse sp).elim
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
