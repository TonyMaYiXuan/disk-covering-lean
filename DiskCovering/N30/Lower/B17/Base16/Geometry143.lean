module

public import DiskCovering.N30.Lower.B17.Base16.Geometry142
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram
open DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (original M).val.B=16)

def realStart (b : Bool) (i : Fin 6) : ℕ:=if b then 17-(3+i.val) else 3+i.val

theorem canonical {k : ℕ} (lo : 3≤k) (hi : k≤14) : ∃ (rev : Bool) (i : Fin 6),k=realStart rev i:=by
  by_cases h : k≤8
  · exact ⟨false,⟨k-3,by omega⟩,by dsimp [realStart];omega⟩
  · exact ⟨true,⟨14-k,by omega⟩,by dsimp [realStart];omega⟩

def inOrder (b : Bool) (k i : ℕ) := if b then k+2-i else k+i
def onPin (b : Bool) (k i : ℕ) := if b then k+1-i else k+i

private theorem names : ∀b : Bool,∀i : Fin 6,
    ((List.range 3).all fun j=>decide ((if b then 3-((3+i.val+j:ℕ):Fin 16) else ((3+i.val+j:ℕ):Fin 16))=
      ((inOrder b (realStart b i) j:ℕ):Fin 16)))=true ∧
    ((List.range 2).all fun j=>decide ((if b then 3-((3+i.val+j+1:ℕ):Fin 16) else ((3+i.val+j+1:ℕ):Fin 16)-1)=
      ((onPin b (realStart b i) j:ℕ):Fin 16)))=true:=by decide +kernel

theorem original_rows {e : (original M).val.Face} (i : Fin 6) (L : OriginalEar M C e (realStart rev i)) :
    let k:=3+i.val
    let array:=z M K hb
    (∀v∈[reflected k (k+2),reflected (k+1) k],valuation array (formRod v)≤8*(optimalRadius M.count)^2) ∧
      valuation array (triangle (startFace k))=8*B15.PositiveCells.OriginalRows.originalArea M e:=by
  let a:=z M K hb
  let k:=3+i.val
  let actual:=realStart rev i
  have site (v : ℕ) (hv : v<3) : a (own (k+v))=reflect rev (point M C (inOrder rev actual v)):=
    read_owner M K hb (k+v) _ (of_decide_eq_true (List.all_eq_true.mp (names rev i).1 v (List.mem_range.mpr hv)))
  have pinning (v : ℕ) (hv : v<2) : a (pin (k+v+1))=reflect rev (knot M C (onPin rev actual v)):=
    read_pin M K hb (k+v+1) _ (of_decide_eq_true (List.all_eq_true.mp (names rev i).2 v (List.mem_range.mpr hv)))
  have charge (j l : ℕ) : valuation a (formRod (reflected j l))=8*sqDist (a (own l))
      (SixRing.Bank.other (a (own j)) (a (own (j+1))) (a (pin (j+1)))):=by
    dsimp only [valuation];rw [reflected,formRod,incidence_value]
    simp [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,SixRing.Bank.other,sqDist];ring
  have mirror (p q t : Point) : SixRing.Bank.other (reflect rev p) (reflect rev q) (reflect rev t)=
      reflect rev (SixRing.Bank.other p q t):=(reflect_mirror rev p q t).symm
  have flip (p q t : Point) : SixRing.Bank.other p q t=SixRing.Bank.other q p t:=by
    unfold SixRing.Bank.other;rw [add_comm p.1 q.1,add_comm p.2 q.2]
  have s0:=site 0 (by decide)
  have s1:=site 1 (by decide)
  have s2:=site 2 (by decide)
  have p0:=pinning 0 (by decide)
  have p1:=pinning 1 (by decide)
  simp only [Nat.add_zero] at s0 p0
  have o:=source_area M L.face
  change orient (point M C actual) (point M C (actual+1)) (point M C (actual+2))/2=_ at o
  dsimp only
  constructor
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · rw [charge,s0,s1,s2,p0,mirror,reflect_dist]
      cases rev
      · simpa [inOrder,onPin] using mul_le_mul_of_nonneg_left L.first (by norm_num : (0:ℝ)≤8)
      · simp only [inOrder,onPin,ite_true,Nat.add_sub_cancel,Nat.sub_zero,
          show actual+2-1=actual+1 by omega]
        rw [flip];exact mul_le_mul_of_nonneg_left L.second (by norm_num)
    · rw [charge,s0,s1,s2,p1,mirror,reflect_dist]
      cases rev
      · simpa [inOrder,onPin] using mul_le_mul_of_nonneg_left L.second (by norm_num : (0:ℝ)≤8)
      · simp only [inOrder,onPin,ite_true,Nat.add_sub_cancel,Nat.sub_zero,
          show actual+2-1=actual+1 by omega]
        rw [flip];exact mul_le_mul_of_nonneg_left L.first (by norm_num)
  · change valuation a (triangle (16+k%16,16+(k+1)%16,16+(k+2)%16))=_
    rw [triangle_value]
    change 4*orient (a (own k)) (a (own (k+1))) (a (own (k+2)))=_
    rw [s0,s1,s2,reflect_turn]
    cases rev
    · simp only [inOrder,Bool.false_eq_true,ite_false,Nat.add_zero]
      linarith only [o]
    · simp only [inOrder,ite_true,Nat.add_sub_cancel,Nat.sub_zero]
      have rot (p q t : Point) : orient q t p=orient p q t:=by dsimp [orient,cross,vsub];ring
      rw [show actual+2-1=actual+1 by omega,rot];linarith only [o]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end
