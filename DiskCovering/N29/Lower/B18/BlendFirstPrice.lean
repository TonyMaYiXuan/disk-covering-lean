module

public import DiskCovering.N29.Lower.B18.BlendFirstData
public import DiskCovering.N29.Lower.B18.BlendGeometry
public import DiskCovering.N29.Lower.B18.PortExit
meta import DiskCovering.N29.Lower.B18.BlendFirstData
meta import DiskCovering.N29.Lower.B18.BlendGeometry
meta import DiskCovering.N29.Lower.B18.PortExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree
open scoped BigOperators

def wg (e : Fin 60) : ℚ := (weight.get e:ℚ)/den
def bill (i : Fin 9) (lo : ℚ) : ℚ :=
  max ((lo-1-realPart.get i)^2) ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-realPart.get i)^2)+(imagPart.get i)^2
def leaf (i : Fin 9) (B : Bounds) : Bool :=
  let row := angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q && decide (B.hi≤DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ lastWeight wg i*bill i B.lo+price*row.upper≤caps.get i)
def run (i : Fin 9) (B : Bounds) : ℕ→Bool
  | 0 => leaf i B
  | k+1 => leaf i B || (run i (leftHalf B) k && run i (rightHalf B) k)

theorem checked_prices :
    (∀ i,run i ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) ∧
      fixedCost wg+(∑ i,caps.get i)-price*(3141592/1000000-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)<1427/1000 := by
  native_decide

theorem signs : 0≤price ∧ ∀ e,0≤wg e := by native_decide

noncomputable section
def trueBill (i : Fin 9) (V : ℝ) : ℝ :=
  max ((V-1-(realPart.get i:ℝ))^2) (((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-(realPart.get i:ℝ))^2)+(imagPart.get i:ℝ)^2

def rodBill {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n) (e : Fin 60) : ℝ :=
  if h : e.val<51 then 1 else
    let i : Fin 9 := ⟨e.val-51,by omega⟩
    trueBill i (radial (d (o i)))

theorem unit_price (i : Fin 9) {V : ℝ} (hV : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤V ∧ V≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) :
    (lastWeight wg i:ℝ)*trueBill i V+(price:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V≤(caps.get i:ℝ) := by
  let goal := (lastWeight wg i:ℝ)*trueBill i V+(price:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V≤(caps.get i:ℝ)
  have leafOk {B : Bounds} (ok : leaf i B=true) (mem : Contains B V) : goal := by
    obtain ⟨foot,norm⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,pay⟩ := of_decide_eq_true norm
    have arc := (angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).sound foot mem
    let a : ℝ := realPart.get i
    let b : ℝ := imagPart.get i
    have m : max ((V-1-a)^2) (((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-a)^2)+b^2≤
        max (((B.lo:ℝ)-1-a)^2) (((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-a)^2)+b^2 := by
      apply add_le_add_left
      apply max_le
      · have limb := leg_cap (lo:=(B.lo:ℝ)-1) (hi:=(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) (ρ:=V-1)
          ⟨by linarith only [mem.1],by linarith only [hV.2]⟩ a 0
        simpa using limb
      · exact le_max_right _ _
    have lhs : trueBill i V≤(bill i B.lo:ℝ) := by
      simpa [trueBill,bill,a,b] using m
    have wp : 0≤(lastWeight wg i:ℝ) := by exact_mod_cast signs.2 (Fin.natAdd 51 i)
    have lp : 0≤(price:ℝ) := by exact_mod_cast signs.1
    have top : (lastWeight wg i:ℝ)*(bill i B.lo:ℝ)+(price:ℝ)*(angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).upper≤(caps.get i:ℝ) := by
      exact_mod_cast pay
    exact (add_le_add (mul_le_mul_of_nonneg_left lhs wp) (mul_le_mul_of_nonneg_left arc lp)).trans top
  have valid (k : ℕ) (B : Bounds) (ok : run i B k=true) (mem : Contains B V) : goal := by
    induction k generalizing B with
    | zero => exact leafOk ok mem
    | succ k ih =>
      rcases Bool.or_eq_true_iff.mp ok with h|sub
      · exact leafOk h mem
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp sub
        rcases midpoint_cases mem with h|h
        · exact ih _ l h
        · exact ih _ r h
  exact valid _ _ (checked_prices.1 i) (by simpa [Contains] using hV)

theorem budget {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (rad : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))) :
    (∑ e : Fin 60,(wg e:ℝ)*rodBill d o e)<1427/1000 := by
  have split : (∑ e : Fin 60,(wg e:ℝ)*rodBill d o e)=
      (fixedCost wg:ℝ)+∑ i,(lastWeight wg i:ℝ)*trueBill i (radial (d (o i))) := by
    change (∑ e : Fin (51+9),_)=_
    rw [Fin.sum_univ_add]
    congr 1
    · rw [fixedCost,Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [rodBill,Fin.castAdd,i.isLt]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit_price i (rad i))
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have fixed : (fixedCost wg:ℝ)+(∑ i,(caps.get i:ℝ))-(price:ℝ)*(3141592/1000000-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ))<1427/1000 := by
    have cast := (Rat.cast_lt.mpr checked_prices.2 : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ))
    simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sum] using cast
  have θ : (3141592/1000000:ℝ)-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i))) := by linarith only [foot,Real.pi_gt_d6]
  rw [split]
  linarith only [fixed,total,mul_le_mul_of_nonneg_left θ (show 0≤(price:ℝ) by exact_mod_cast signs.1)]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First
