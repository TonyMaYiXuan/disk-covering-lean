module

public import DiskCovering.N30.Lower.B17.Base16.Geometry182
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle)
local notation "v" => fun j : ℕ=>R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)

structure Sides (rev : Bool) where
  left : (((Classification.MinimumStress.original M).val).Face)
  right : (((Classification.MinimumStress.original M).val).Face)
  y : Fin (((Classification.MinimumStress.original M).val).m)
  z : Fin (((Classification.MinimumStress.original M).val).m)
  leftMark : Mark (Classification.MinimumStress.original M).val rev left (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev 3)) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev 4)) y
  rightMark : Mark (Classification.MinimumStress.original M).val rev right (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev 4)) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev 5)) z
  left_inner : left∉collarSet R
  right_inner : right∉collarSet R

theorem sides : Nonempty (Sides M R rev):=by
  obtain ⟨l,y,inside,m⟩:=chart_edge R rev 3
  obtain ⟨r,z,inner,t⟩:=chart_edge R rev 4
  exact ⟨⟨l,r,y,z,m,t,inside,inner⟩⟩

variable (T : Sides M R rev)
def ear := decide (T.left=T.right)

theorem slot_apart {i j : ℕ} (hi : i<R.K) (hj : j<R.K) (ne : i≠j) :
    v i≠v j:=by
  intro e
  have a:=congrArg Fin.val ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.tour R rev).injective (R.shell.injective e))
  change i%R.K=j%R.K at a
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at a
  exact ne a

theorem shared (eq : ear M R T=true) : T.y=v 5 ∧ T.z=v 3:=by
  have same : T.left=T.right:=of_decide_eq_true eq
  have joins:=congrArg Subtype.val same
  rw [mark_names T.leftMark,mark_names T.rightMark] at joins
  have sz:=R.size
  have fifth : v 5∈({v 3,v 4,T.y}:Finset _):=by rw [joins];simp
  have third : v 3∈({v 4,v 5,T.z}:Finset _):=by rw [←joins];simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at fifth third
  exact ⟨((fifth.resolve_left (slot_apart M R (by omega) (by omega) (by decide))).resolve_left
    (slot_apart M R (by omega) (by omega) (by decide))).symm,
    ((third.resolve_left (slot_apart M R (by omega) (by omega) (by decide))).resolve_left
    (slot_apart M R (by omega) (by omega) (by decide))).symm⟩

def retained : Finset (((Classification.MinimumStress.original M).val).Face):={T.left,T.right}
def coreFaces : List (((Classification.MinimumStress.original M).val).Face):=if ear M R T then [T.right] else [T.left,T.right]

theorem core_nodup : (coreFaces M R T).Nodup:=by
  by_cases same : T.left=T.right
  · simp [coreFaces,ear,same]
  · simp [coreFaces,ear,same]

theorem core_set : (coreFaces M R T).toFinset=retained M R T:=by
  by_cases same : T.left=T.right <;> simp [coreFaces,ear,retained,same]

theorem remaining_price (hn : (((Classification.MinimumStress.original M).val).m)=30) (hb : (((Classification.MinimumStress.original M).val).B)=16) :
    (∑s,shellCross M R s)/2-(∑i∈retained M R T,B15.PositiveCells.OriginalRows.originalArea M i)≤
    (26-(R.K:ℝ)-((coreFaces M R T).length:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2:=by
  let inner : Finset (((Classification.MinimumStress.original M).val).Face):=Finset.univ\collarSet R
  let paid:=retained M R T
  have sub : paid⊆inner:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with l|r
    · exact l ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,T.left_inner⟩
    · exact (Finset.mem_singleton.mp r) ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,T.right_inner⟩
  have cardPaid : paid.card=(coreFaces M R T).length:=by
    change (retained M R T).card=_
    rw [←core_set,List.toFinset_card_of_nodup (core_nodup M R T)]
  have total:=(diagram_faces (Classification.MinimumStress.original M).val).2
  have all : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42:=by have eq:Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card):=Fintype.card_coe _;omega
  have size:=R.size
  have cardInner : inner.card=26-R.K:=by
    dsimp only [inner]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, all, collar_size R hb];omega
  have cut:=Finset.sum_sdiff sub (f:=B15.PositiveCells.OriginalRows.originalArea M)
  have got:=(inner_ledger M R hb hn).1
  have cap:=Finset.sum_le_sum (s:=inner\paid) (fun i _=>(B15.PositiveCells.OriginalRows.face_upper_precise M i).trans
    (mul_le_mul_of_nonneg_right (by norm_num [B15.Annulus.tri,triCap] : (B15.Annulus.tri:ℝ)≤(triCap:ℝ)) (sq_nonneg _)))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),
    cardPaid,cardInner,Nat.cast_sub (by omega : R.K≤26)] at cap
  change (∑s,shellCross M R s)/2=∑i∈inner,B15.PositiveCells.OriginalRows.originalArea M i at got
  change (∑s,shellCross M R s)/2-(∑i∈paid,B15.PositiveCells.OriginalRows.originalArea M i)≤_
  rw [Nat.cast_ofNat,←mul_assoc] at cap
  linarith only [got,cut,cap]

def InteriorDebits (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃H : FullReadings M C h,((∀s,s≠H.rim.mark → H.rim.count s≤2) → ∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir∈Windows.Domain.exceptions) ∧
    ∀dir : Bool,∃T : Sides M H.rim dir,(ear M H.rim T=true → T.y=H.rim.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index H.rim dir 5) ∧ T.z=H.rim.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index H.rim dir 3)) ∧
      (∑s,shellCross M H.rim s)/2-(∑i∈retained M H.rim T,B15.PositiveCells.OriginalRows.originalArea M i)≤
      (26-(H.rim.K:ℝ)-((coreFaces M H.rim T).length:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2

theorem original_debits (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    InteriorDebits M w:=by
  intro C h two
  obtain ⟨H,known⟩:=Windows.Domain.on_model M hn hb S A C h two
  refine ⟨H,known,?_⟩
  intro dir
  obtain ⟨T⟩:=sides M H.rim (rev:=dir)
  exact ⟨T,shared M H.rim T,remaining_price M H.rim T (M.trace_initial.symm ▸ hn) (M.trace_initial.symm ▸ hb)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
end
