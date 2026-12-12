module

public import DiskCovering.N30.Lower.B17.Base16.Geometry061
public import DiskCovering.N30.Lower.B17.Base16.Geometry144
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (original M).val.B=16)
local notation "array" => z M K hb
local notation "r" => optimalRadius M.count

def labels := [K.faces 0,K.faces 1,K.faces 2,K.left.face,K.right.face]

theorem label_set : (labels M K).toFinset=Double.PairedTen.five (original M).val P f g:=by
  dsimp only [Double.PairedTen.five];rw [←cap_list M K]
  cases rev <;>
    (ext x;simp only [labels,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
      Finset.mem_insert,K.left_name,K.right_name];tauto)

include hb in
theorem off_labels (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val P 0) {e : (((original M).val).Face)}
    (pure : IsOwnerFace (original M).val e) : e∉(labels M K).toFinset:=by
  rw [label_set];dsimp only [Double.PairedTen.five];rw [Finset.mem_insert,Finset.mem_insert]
  have non : P.middle∉(((original M).val).boundaryOwners):=(Finset.mem_sdiff.mp P.inside).2
  rintro (rfl|rfl|inside)
  · exact non (pure F.fmark.middle)
  · exact non (pure F.gmark.middle)
  · exact (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.no_ear_iff (original M).val P hb fill).mp rfl _ inside pure

theorem base_value (B : Wired M array cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face]) :
    (baseFaces.map (fun t=>valuation array (triangle t))).sum=
    ((labels M K).map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum:=by
  let cost:=fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e
  have ct:=row_sum (fun t : Tri×ℕ=>valuation array (triangle t.1)) cost
    (fun _ _ (h : CapBill M (z:=array) _ _ _)=>(triangle_value array _ _ _).trans h.area) B.capRows
  have rt:=row_sum (fun t : RootFace=>valuation array (triangle t.tri)) cost
    (fun _ _ (h : RootBill M (z:=array) _ _)=>(triangle_value array _ _ _).trans h.area) B.rootRows
  have fst:=List.zipIdx_map_fst 37 cap.faces
  have pay:=congrArg (List.map (fun t=>valuation array (triangle t))) fst
  simp only [List.map_map,Function.comp_def] at pay
  rw [pay] at ct
  change (baseFaces.map (fun t=>valuation array (triangle t))).sum=
    (([K.faces 0,K.faces 1,K.faces 2]++[K.left.face,K.right.face]).map cost).sum
  simp only [baseFaces,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  exact congrArg₂ (·+·) ct rt

theorem nonneg (t : (((original M).val).Face)) : 0≤B15.PositiveCells.OriginalRows.originalArea M t:=by
  let q:=positiveTriangle t
  have valid:=positiveTriangle_valid (((original M).val).normalizedCover) t
  have A : Mark (original M).val false t q.a q.b q.c:=⟨by simp [q,directedEdges],positiveTriangle_vertices t ▸
    (show q.c∈q.vertices by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),valid.2.2.1,valid.2.1.1.symm⟩
  exact div_nonneg (positive M A).le (by norm_num)

theorem residual_on (o : Fin 16) (dir : Bool) (y : Site→Point) (hn : M.diagram.m=30) (ts : List Tri) (ls : List (((original M).val).Face)) (card : ls.toFinset.card=ts.length)
    (unique : ls.toFinset.card=ls.length)
    (amount : (ts.map (fun t=>valuation (circleChart M hb o dir y) (triangle t))).sum=(ls.map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits (circleChart M hb o dir y) r (cut ts) ∧ 0≤valuation (circleChart M hb o dir y) (cut ts).form:=by
  have cost:=residual_price M hb o dir y ls.toFinset
  have whole:=owner_total M hb o dir y
  have available:=(diagram_faces (original M).val).2
  have n : (((original M).val).m)=30:=M.trace_initial.symm ▸ hn
  have count : Fintype.card (((original M).val).Face)=42:=by have h : Fintype.card (((original M).val).Face)=(((original M).val).faces.card):=Fintype.card_coe _;omega
  have room : ts.length≤42:=by simpa only [card,Finset.card_univ,count] using Finset.card_le_card (Finset.subset_univ ls.toFinset)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ ls.toFinset),Finset.card_univ,count,card,Nat.cast_sub room] at cost
  have pay:=sum_unique (B15.PositiveCells.OriginalRows.originalArea M) ls unique
  have amount' : valuation (circleChart M hb o dir y) (cut ts).form=valuation (circleChart M hb o dir y) (cycle own)-8*∑f∈ls.toFinset,B15.PositiveCells.OriginalRows.originalArea M f:=by
    change valuation (circleChart M hb o dir y) (cycle own++neg (ts.flatMap triangle))=_
    dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation (circleChart M hb o dir y) (cycle own)+(-1:ℤ)*valuation (circleChart M hb o dir y) (ts.flatMap triangle)=valuation (circleChart M hb o dir y) (cycle own)-8*∑f∈ls.toFinset,B15.PositiveCells.OriginalRows.originalArea M f
    rw [sum_value,amount,pay];simp only [Int.cast_neg,Int.cast_one];ring
  have pos:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ls.toFinset)
    (fun f _ _=>nonneg M f)
  constructor
  · simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,cut,SixRing.Bank.cut,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation (circleChart M hb o dir y) (cut ts).form≤8*(0+r^2*(((42-(ts.length:ℚ))*triCap:ℚ):ℝ))
    rw [amount']
    push_cast
    change valuation (circleChart M hb o dir y) (cycle own)-8*∑f∈ls.toFinset,B15.PositiveCells.OriginalRows.originalArea M f≤_ at cost
    simp only [Nat.cast_ofNat] at cost
    linarith only [cost]
  · rw [amount',show valuation (circleChart M hb o dir y) (cycle own)=_ from whole]
    linarith only [pos]

theorem residual (hn : M.diagram.m=30) (ts : List Tri) (ls : List (((original M).val).Face)) (card : ls.toFinset.card=ts.length)
    (unique : ls.toFinset.card=ls.length)
    (amount : (ts.map (fun t=>valuation array (triangle t))).sum=(ls.map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits array r (cut ts) ∧ 0≤valuation array (cut ts).form:=by
  exact residual_on M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (data M K) hn ts ls card unique amount

theorem areas (hn : M.diagram.m=30) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val P 0)
    (B : Wired M array cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face])
    {k : ℕ} {e : (((original M).val).Face)} (pure : IsOwnerFace (original M).val e)
    (ear : valuation array (triangle (startFace k))=8*B15.PositiveCells.OriginalRows.originalArea M e) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits array r (cut baseFaces) ∧ 0≤valuation array (cut baseFaces).form ∧
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits array r (cut []) ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits array r (cut (baseFaces++[startFace k])):=by
  have card : (labels M K).toFinset.card=5:=(congrArg Finset.card (label_set M K)).trans (Double.PairedTen.five_eq M F fill hb)
  have amount:=base_value M K hb B
  have first:=residual M K hb hn baseFaces (labels M K) card card amount
  have empty:=residual M K hb hn [] [] (by simp) (by simp) rfl
  have unique : ((labels M K)++[e]).toFinset.card=6:=by
    rw [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.union_comm,Finset.insert_union,
      Finset.empty_union,Finset.card_insert_of_notMem (off_labels M K hb fill pure),card]
  have last:=residual M K hb hn (baseFaces++[startFace k]) ((labels M K)++[e]) unique unique
    (by simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,amount,ear])
  exact ⟨first.1,first.2,empty.1,last.1⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end
