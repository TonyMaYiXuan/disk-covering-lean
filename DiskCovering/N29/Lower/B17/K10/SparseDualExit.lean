module

public import DiskCovering.N29.Lower.B17.K10.SparsePriceExit
meta import DiskCovering.N29.Lower.B17.K10.SparsePriceExit
public import DiskCovering.N29.Lower.B17.SparseProbe
meta import DiskCovering.N29.Lower.B17.SparseProbe

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
def paidWord : List Int:=[0, 2, 2, 4, 6, 9, 10, 12, 14, 15, 17]
def wordIndex : Nat:=2762
def sourcePaths : List Nat:=[18560, 18688, 18689, 18817, 18818, 18946, 18947, 19075, 19076, 19204, 19205, 19333, 19334, 19462, 19463, 19591, 19592, 19720, 19721, 19849, 19850, 19978, 19979, 20107, 20108, 20236, 20237, 20365, 20366, 20494, 20495, 20623, 20624, 18576, 18606, 18734, 18862, 20783, 18607, 18863, 20799, 20927, 310413759, 20928, 21056, 310413760, 21057, 21185, 2165441, 21186, 21314, 318868418, 21315, 21443, 19779, 21444, 21572, 19908, 21573, 21701, 20165, 21702, 21830, 20422, 21831, 21959, 20551, 21960, 20808, 18632, 20809, 20937, 21065, 20810, 21066, 22090, 20811, 21963, 22091, 21068, 21196, 22092, 21197, 21325, 21453, 21198, 21454, 22222, 21199, 22095, 22223, 21456, 21584, 22224, 21585, 21713, 22225, 21714, 21842, 22226, 21843, 21971, 22099, 21844, 22100, 22228, 342870448, 18864, 18992, 342889009, 18993, 19121, 3164850, 19122, 19250, 21171, 19251, 19379, 3181492, 19380, 19508, 3183413, 19509, 19637, 21302, 19638, 19766, 21431, 19767, 19895, 21560, 19896, 20024, 21561, 20025, 20153, 21690, 20154, 20282, 21691, 20283, 20411, 21820, 20412, 20540, 21949, 20541, 20669, 21950, 20670, 18622]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open scoped Classical
noncomputable section
def rowForm (s : SparseRow) : PriceForm:=⟨sparsePrices s,s.scale,s.ownerPrice,s.diagonal,false⟩
theorem matching (s : SparseRow) : positive (rowForm s) = B17Unit22.SparseMatrix.check s := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, positive, B17Unit22.SparseMatrix.check, decide_eq_true_eq,
    rowForm, Bool.false_eq_true, ite_false]
  have shapes : Shape (rowForm s) ↔ B17Unit22.SparseMatrix.Shape s := Iff.rfl
  exact and_congr ((Iff.of_eq decide_eq_true_eq).trans shapes) Iff.rfl
def booked := rowForm DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!
theorem sample : positive booked=true ∧ containsWord DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]! paidWord=true ∧ words[wordIndex]?=some paidWord ∧
    budget booked=true ∧ routes booked (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.edges originalKey (ear singleSource) paidWord) sourcePaths=true ∧
    routes booked (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.edges originalKey (ear singleSource) paidWord) (2::sourcePaths.drop 1)=false := by
  refine ⟨(matching DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!).trans B17Unit22.SparseProbe.row9_matrix, ?_⟩
  native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
theorem sample_excluded {T : Placed D src} (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (record : src=singleSource) (same : T.word=paidWord) : False := by
  have key : T.pattern=originalKey:=Fin.ext (by rw [←T.original_shape,record];decide)
  have legs:=sample.2.2.2.2.1
  apply exclude P L cap booked sourcePaths sample.1 sample.2.2.2.1
  rw [key, congrArg ear record, same]
  exact legs

structure Guarded (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.Filtered D Q hb cover where
  dual_empty : ∀ E : EarOffset (origins D hb) frame cumulative,
    let C:=toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    ∀ src∈entries key (actualIndex C E),∃ (b : Bool) (H : PhysicalDiagram (centers b d) (marks b mark) r),
      H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧ ∃ T : Placed H src,T.word=usedWord b (word E) ∧
        Nonempty (Drawn T) ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate T.pattern (ear src) T.word=false ∧
        (∀ form paths,accepted form T.pattern (ear src) T.word paths=false) ∧
        (src=singleSource → T.word≠paidWord)

theorem original_guard (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (bank : Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.Filtered D Q hb cover)) : Nonempty (Guarded D Q hb cover) := by
  obtain ⟨C⟩ := bank
  refine ⟨⟨C, ?_⟩⟩
  intro E
  dsimp only
  intro src hit
  obtain ⟨b,H,faces,edges,T,id,⟨P⟩,noShortcut,_,_⟩:=C.paid E src hit
  have L' : CappedMinimum 29 n r (centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  exact ⟨b,H,faces,edges,T,id,⟨P⟩,noShortcut,reject P L' cap,sample_excluded P L' cap⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
