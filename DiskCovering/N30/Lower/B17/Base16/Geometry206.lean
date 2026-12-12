module

public import DiskCovering.N30.Lower.B17.Base16.Geometry204
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M R rev)

def SideHyp (mode : ℕ) : Prop:= 3≤mode → mode≠7 →
  let u:=if left mode then T.y else T.z
  u∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5 ∧ T.y≠T.z ∧
    (mode≤4 → (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4)

theorem one_missing (hn : (((Classification.MinimumStress.original M).val).m)=30) (hb : (((Classification.MinimumStress.original M).val).B)=16) {f : (((Classification.MinimumStress.original M).val).Face)} {u : Fin (((Classification.MinimumStress.original M).val).m)} (hf : f∉collarSet R)
    (deep : u∈deepSites (((Classification.MinimumStress.original M).val).center)) (low : (neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5) (clear : u∉f.val) (mode : ℕ)
    (four : mode≤4 → (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4) :
    (∑s,shellCross M R s)/2-B15.PositiveCells.OriginalRows.originalArea M f≤
      ((25-(R.K:ℝ))*(triCap:ℝ)-(tax mode:ℝ))*r₀^2:=by
  let H : Finset (((Classification.MinimumStress.original M).val).Face):=Finset.univ\collarSet R
  have sub : {f}⊆H:=Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hf⟩)
  have covers : DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u⊆H\{f}:=by
    intro i hi
    have mem:=(mem_star _ _).mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inner_only M R deep mem⟩,
      fun bad=>clear (Finset.mem_singleton.mp bad ▸ mem)⟩
  have cap:=region M (Finset.mem_sdiff.mp deep).1 low _ covers
  have total:=(diagram_faces (Classification.MinimumStress.original M).val).2
  have count : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42:=by have e : Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card):=Fintype.card_coe _;omega
  have size:=R.size
  have cardH : H.card=26-R.K:=by
    dsimp only [H]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, count, collar_size R hb];omega
  have cut:=Finset.sum_sdiff sub (f:=B15.PositiveCells.OriginalRows.originalArea M)
  rw [Finset.sum_singleton] at cut
  have got:=(inner_ledger M R hb hn).1
  change (∑s,shellCross M R s)/2=∑i∈H,B15.PositiveCells.OriginalRows.originalArea M i at got
  rw [Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),cardH,Finset.card_singleton,Nat.cast_one,
    Nat.cast_sub (by omega : R.K≤26)] at cap
  by_cases high : mode≤4
  · rw [tax,ite_eq_left high]
    rw [ite_eq_left (four high)] at cap
    push_cast at cap ⊢
    nlinarith only [cap,cut,got]
  · rw [tax,ite_eq_right high]
    push_cast at cap ⊢
    split at cap <;> nlinarith only [cap,cut,got,sq_nonneg r₀]

variable (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.points M R K hb T
local notation "v" => fun j : ℕ=>R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
theorem single_paid (hn : (((Classification.MinimumStress.original M).val).m)=30) {m : ℕ} (large : 3≤m) (single : m≠7) (ok : Hyp M R T m) (side : SideHyp M R T m) :
    Fits Z r₀ (sideCharge R.K m):=by
  let u:=if left m then T.y else T.z
  obtain ⟨deep,low,yz,four⟩:=side large single
  have mode : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear M R T=false:=ok.1.trans (by simp [earMode,show m≠1 by omega])
  have sz:=R.size
  have p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.named_shell M R K hb T 3 (by omega)
  have c:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.named_shell M R K hb T 4 (by omega)
  have q:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.named_shell M R K hb T 5 (by omega)
  change Z (node 35)=placed M rev (v 3) at p
  change Z (node 32)=placed M rev (v 4) at c
  change Z (node 36)=placed M rev (v 5) at q
  dsimp only at p c q
  simp only [Fits,sideCharge,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  dsimp only [valuation]
  rw [value_append,neg,value_scale,Int.cast_neg,Int.cast_one]
  change valuation Z (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm R.K) + -1 * valuation Z (triangle (singleTri m)) ≤ _
  rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.shell_value]
  by_cases leftSide : left m=true
  · simp only [leftSide,ite_true] at deep low four
    have clear : T.y∉T.right.val:=by
      rw [mark_names T.rightMark,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
      exact fun e=>e.elim (off_shell M R deep _) (fun a=>a.elim (off_shell M R deep _) yz)
    have payment:=one_missing M R hn hb T.right_inner deep low clear m four
    have b:=cap_bill M T.rightMark c q (show Z (node 71)=placed M rev T.z from rfl)
      (show Z (node 73)=witness M rev T.right from rfl)
    rw [singleTri,ite_eq_left leftSide,triangle_value]
    push_cast
    nlinarith only [payment,b.area]
  · simp only [leftSide] at deep low four
    have clear : T.z∉T.left.val:=by
      rw [mark_names T.leftMark,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
      exact fun e=>e.elim (off_shell M R deep _) (fun a=>a.elim (off_shell M R deep _) yz.symm)
    have payment:=one_missing M R hn hb T.left_inner deep low clear m four
    have b:=cap_bill M T.leftMark p c (show Z (node 70)=placed M rev T.y from rfl)
      (show Z (node 72)=witness M rev T.left from by simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.points,node,mode])
    rw [singleTri,ite_eq_right leftSide,triangle_value]
    push_cast
    nlinarith only [payment,b.area]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
end
