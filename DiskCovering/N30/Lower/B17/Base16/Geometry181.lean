module

public import DiskCovering.N30.Lower.B17.Base16.Geometry180
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Domain
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open scoped BigOperators Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable (R : Ring D a x)

theorem reverse_digits : opposite (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false)=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R true:=by
  have : NeZero R.K:=⟨by have :=R.size;omega⟩
  have pos : 0<R.K:=NeZero.pos _
  have size (b : Bool) : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R b).length=R.K:=List.length_ofFn
  apply List.ext_getElem (by simp [opposite,size])
  intro j _ bj
  have small : j<R.K:=by simpa only [size] using bj
  have v:=Nat.mod_lt (R.K+8-j) pos
  have ofNat (u : ℕ) : (⟨u%R.K,Nat.mod_lt _ pos⟩:Fin R.K)=(u:Fin R.K):=Fin.ext rfl
  have mark : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.markPos R=(4:Fin R.K):=Fin.ext (Nat.mod_eq_of_lt (by have :=R.size;omega)).symm
  have equal : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false ((R.K+8-j)%R.K)=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true j:=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.cycleIndex]
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.tour,Bool.false_eq_true,ite_false,ite_true,Equiv.coe_fn_mk,ofNat,
      Nat.cast_sub (by omega : j≤R.K+8),Nat.cast_add,Fin.natCast_self,zero_add,mark]
    change R.mark-4+(8-(j:Fin R.K))=R.mark+4-(j:Fin R.K)
    ring
  simp only [opposite,List.getElem_map,List.getElem_range,size]
  rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R false v,equal,←DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R true small,getElem!_pos (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R true) j bj]

theorem residual (ok : ∀b : Bool,Admissible (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R b))
    (unique : ∀s,s≠R.mark → R.count s≤2) : ∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R dir∈exceptions:=by
  let w:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false
  have sz : w.length=R.K:=List.length_ofFn
  have mass : w.sum=16:=by dsimp only [w]; rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits, List.sum_ofFn, (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.tour R false).sum_comp, R.mass]
  have allow (j : ℕ) (hj : j<w.length) : w[j]!∈alphabet j:=by
    have lt : j<R.K:=sz ▸ hj
    rw [show w[j]! = R.count (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false j) from DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R false lt]
    by_cases same : j=4
    · subst j;simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.mark_index,R.center,alphabet,ite_true,List.mem_singleton]
    · have cap:=unique _ (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.off_mark R false lt same)
      simp only [alphabet,ite_eq_right same,List.mem_cons,List.not_mem_nil,or_false]
      omega
  rcases resolved (w:=w) (by simpa only [sz] using R.size) mass allow with yes|yes
  · exact ⟨false,receipt_sound yes (ok false)⟩
  · change receipt (opposite (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false))=true at yes
    rw [reverse_digits] at yes
    exact ⟨true,receipt_sound yes (ok true)⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
def Original (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃H : FullReadings M C h,(∀s,s≠H.rim.mark → H.rim.count s≤2) → ∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir∈exceptions
theorem on_model (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    Original M w:=by
  intro C h two
  obtain ⟨H,ok⟩:=survivors M hn hb S A C h two
  exact ⟨H,residual H.rim ok⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Domain
end
