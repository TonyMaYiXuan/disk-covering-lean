module

public import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.Geometry125
public import DiskCovering.N30.Lower.B17.Base16.Geometry137
public import DiskCovering.N30.Lower.B17.Base16.Geometry210
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced census cost extract_cell from_census holes kind loadedPins minimum_packing minimum_price originalRuns physical positive_count)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.OwnerWindows Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

def shortProfile (c : DiskCovering.N30.Lower.B16.LongCellPacking.Counts) (p : ℕ) : Prop:=
  (c=⟨0,0,0,0,0⟩ ∧ p=16) ∨ (c=⟨1,0,0,0,0⟩ ∧ p=14) ∨
    (c=⟨0,0,1,0,0⟩ ∧ p=13)

structure ShortRuns (w : Leg (original M).val→ℝ) : Prop extends SingleRuns M w where
  width : ∀ d∈originalRuns M w,d.2.val≤2
  holes : (∑d∈originalRuns M w,d.2.val+1)≤3
  reactions : 13≤(loadedPins M w).card
  possibilities : ∃ (e : Fin (originalRuns M w).card ≃ ↥(originalRuns M w))
      (l : Fin (originalRuns M w).card→LengthBand),
    (∀ i,Priced (l i) (e i).val.2.val (sweep M (e i).val.1 ((e i).val.2.val+2))) ∧
    shortProfile (census fun i=>kind (l i) (e i).val.2.val) (loadedPins M w).card
  six_plain : SixRing.Bank.PlainSix M w
  outside_rows : SixPlain.Readings M w
  no_outer : SixPlain.NoOuter M w
  six_ring : SixPlain.OriginalRing M w
  triple_fans : SixPlain.MarkedFans M w
  far_faces : SixPlain.FarFans M w
  common_rows : SixPlain.Strips.CoreReadings M w
  survivor_words : SixPlain.Strips.Windows.Survivors M w
  single_triple : SixPlain.Strips.Windows.Domain.Original M w
  inner_faces : SixPlain.Strips.Inside.InteriorDebits M w
  eleven_words : SixPlain.Strips.Inside.Restricted M w
  plain_domain : SixPlain.Strips.Pairs.Fork M w
  five_rings : SixPlain.Strips.Pairs.Chain.Five M w
  eleven_debit : SixPlain.Strips.Eleven.Original M w

theorem short_runs (hn : M.diagram.m=30) (hb : M.diagram.B=16) (N : M.count≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ ShortRuns M w:=by
  obtain ⟨w,S,A⟩:=single_runs M hb hn N
  let R:=originalRuns M w
  have width (d) (mem : d∈R) : d.2.val≤2:=by
    obtain ⟨G,_,gs⟩:=(Finset.mem_filter.mp mem).2
    obtain ⟨C,_,cs⟩:=extract_cell M hb S G
    have fee:=minimum_price M hb S C
    have no:=Eight.Strip.impossible M hn hb S C
    have cap : C.inside≤2:=by
      rcases fee with h|h|h|h|h
      · rw [h.2.1];decide
      · rw [h.2.1];decide
      · exact h.2.1.le
      · exact (no h.1).elim
      · exact (no h.1).elim
    omega
  have sum:=Finset.sum_le_sum (s:=R) (g:=fun _=>2) (fun d h=>width d h)
  have n : R.card≤1:=A.count
  have h3 : (∑d∈R,d.2.val+1)≤3:=by
    simp only [Finset.sum_const,smul_eq_mul] at sum
    omega
  have sum3 : (∑d∈R,(d.2.val+1))≤3:=by
    have hs:=Finset.sum_le_sum (s:=R) (g:=fun _=>3) (fun d h=>show d.2.val+1≤3 from Nat.succ_le_succ (width d h))
    simp only [Finset.sum_const,smul_eq_mul] at hs
    omega
  have pay:=positive_count M hb S A.common.anchors
  have atLeast : 13≤(loadedPins M w).card:=by change (loadedPins M w).card+(∑ d∈R,(d.2.val+1))=16 at pay;omega
  obtain ⟨e,_,_,_⟩:=A.rows
  have originalCell (i : Fin R.card) : ∃ C : MinimumCell M w,C.first=(e i).val.1 ∧ C.inside=(e i).val.2.val:=by
    obtain ⟨G,gf,gs⟩:=(Finset.mem_filter.mp (e i).property).2
    obtain ⟨C,cf,cs⟩:=extract_cell M hb S G
    exact ⟨C,cf.trans gf,cs.trans gs⟩
  choose X xf xs using originalCell
  let g (i : Fin R.card):=kind (X i).band (e i).val.2.val
  have mark (i : Fin R.card) : g i≠1:=by
    have fee:=minimum_price M hb S (X i)
    have no6:=SixOne.impossible M hb hn.le S (X i)
    have no8:=Eight.Strip.impossible M hn hb S (X i)
    change kind (X i).band (e i).val.2.val≠1
    rw [←xs i]
    rcases fee with ⟨f,k,_⟩|⟨f,k,_⟩|⟨f,k,_⟩|⟨f,_,_⟩|⟨f,_,_⟩
    · rw [f,k];decide
    · exact (no6 f k).elim
    · rw [f,k];decide
    · exact (no8 f).elim
    · exact (no8 f).elim
  have sparse : (census g).sixOne=0:=by
    change (Finset.univ.filter (g ·=1)).card=0
    simp [mark]
  have paid (i : Fin R.card) : Priced (X i).band (e i).val.2.val (sweep M (e i).val.1 ((e i).val.2.val+2)):=by
    simpa only [xf,xs] using minimum_price M hb S (X i)
  have cnt : R.card≤1:=A.count
  have accepted : DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census g):=by
    have all:=minimum_packing M hb S X (fun i j ne=>False.elim (ne (Fin.ext (by
      have h:=i.isLt;have k:=j.isLt;omega))))
    simpa only [g,xs] using all
  have fee (i) : cost (g i)=(e i).val.2.val+1:=by
    rcases paid i with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;>
      dsimp only [g] <;> rw [a,b] <;> decide
  have amount : (∑ i : Fin R.card,cost (g i))=∑ d∈R,(d.2.val+1):=by
    simp only [fee]
    exact (e.sum_comp (fun d=>d.val.2.val+1)).trans (Finset.sum_coe_sort R (fun d=>d.2.val+1))
  have actual:=from_census accepted (m:=(loadedPins M w).card) (by rw [amount];exact pay)
  have survivors : shortProfile (census g) (loadedPins M w).card:=by
    rcases actual with h|h|h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [h.1] at sparse;cases sparse
    · exact Or.inr (Or.inr h)
    all_goals have eq:=h.2;omega
  exact ⟨w,S,A,width,h3,atLeast,⟨e,fun i=>(X i).band,paid,survivors⟩,
    SixRing.Bank.only_plain M hn hb S A.common.anchors,SixPlain.physical M hn hb S A.common.anchors,
    SixPlain.no_outer M hn hb S A.common.anchors,SixPlain.original M hn hb S A.common.anchors,
    SixPlain.actual_fans M hn hb S A.common.anchors,SixPlain.far M hn hb S A.common.anchors,
    SixPlain.Strips.installed M hn hb S A.common.anchors,SixPlain.Strips.Windows.survivors M hn hb S A.common.anchors,
    SixPlain.Strips.Windows.Domain.on_model M hn hb S A.common.anchors,
    SixPlain.Strips.Inside.original_debits M hn hb S A.common.anchors,
    SixPlain.Strips.Inside.restricted M hn hb S A.common.anchors,
    SixPlain.Strips.Pairs.original_fork M hn hb S A.common.anchors,
    SixPlain.Strips.Pairs.Chain.only_five M hn hb S A.common.anchors,
    SixPlain.Strips.Eleven.original M hn hb S A.common.anchors⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

inductive Kind where
  | plain | disjointEar | disjointNonEar | chordFirst | chordSecond | adjacentEar | adjacentNonEar
  | eulerMinus | eulerMinusTouch | eulerPlus | eulerPlusTouch
  deriving DecidableEq, Inhabited

/-- The signed face sum is in the orientation of the original rim. The
complement flag includes the whole central boundary exactly once. -/
structure FaceBill where
  complement : Bool
  faces : List Tri
  rate : ℚ
  deriving DecidableEq, Inhabited

def FaceBill.charge (b : FaceBill) : Charge :=
  let faceSum := b.faces.flatMap triangle
  ⟨if b.complement then DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm 11 ++ neg faceSum else faceSum, 0, b.rate, false⟩

/-- Every chart retains the actual rotated word, original rim slot, full
degree, unit-root rods and the selected oriented face sums. -/
structure Chart where
  wordCode : ℕ
  slot : ℕ
  degree : ℕ
  kind : Kind
  extraRods : List (List (ℕ × ℤ))
  faceBills : List FaceBill
  deriving Inhabited

def Chart.word (c : Chart) := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 c.wordCode

def Chart.extra (c : Chart) : List Charge :=
  (c.extraRods.map (fun rod => chargeRod (rod.map (fun e => (node e.1, e.2))))) ++
    c.faceBills.map FaceBill.charge

def Chart.bills (c : Chart) := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited c.word ++ c.extra

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end
