module

public import DiskCovering.N29.Lower.B18.PortAngle
meta import DiskCovering.N29.Lower.B18.PortAngle

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
open scoped BigOperators

def fixedCost (w : Fin 60→ℚ) : ℚ := ∑ i : Fin 51,w (i.castAdd 9)
abbrev unitCost := fixedCost normalizedWeight
def lastWeight (w : Fin 60→ℚ) (i : Fin 9) := w (Fin.natAdd 51 i)
abbrev rimWeight := lastWeight normalizedWeight
def allowance (i : Fin 9) : ℚ := ownerCap.get i+1/100000
def capLeaf (w angleWeight a : ℚ) (B : Bounds) : Bool :=
  let row := angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q && decide (B.hi≤DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧
    w*(1+DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-B.lo)^2+angleWeight*row.upper≤a)
def capRun (w angleWeight a : ℚ) (B : Bounds) : ℕ→Bool
  | 0 => capLeaf w angleWeight a B
  | k+1 => capLeaf w angleWeight a B || (capRun w angleWeight a (leftHalf B) k && capRun w angleWeight a (rightHalf B) k)

abbrev radiusRun (i : Fin 9) := capRun (rimWeight i) lambda (allowance i)

theorem checked_prices :
    (∀ i,radiusRun i ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) ∧
    (unitCost + (∑ i,allowance i)-lambda*(3141592/1000000-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)<1457/1000) ∧
    0≤lambda ∧ ∀ i,0≤rimWeight i := by native_decide

noncomputable section
theorem cap_price {w angleWeight a : ℚ}
    (run : capRun w angleWeight a ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) (wp : 0≤w) (lp : 0≤angleWeight) {V : ℝ} (hV : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤V ∧ V≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) :
    (w:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V)^2 + (angleWeight:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V ≤ (a:ℝ) := by
  let goal := (w:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V)^2+(angleWeight:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V≤(a:ℝ)
  have leaf {B : Bounds} (h : capLeaf w angleWeight a B=true) (hb : Contains B V) : goal := by
    obtain ⟨foot,ok⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,pay⟩ := of_decide_eq_true ok
    have θ := (angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).sound foot hb
    have lpos : 0≤(angleWeight:ℝ) := by exact_mod_cast lp
    have wpos : 0≤(w:ℝ) := by exact_mod_cast wp
    have pow := pow_le_pow_left₀ (show 0≤1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V by linarith [hV.2])
      (show 1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V≤1+DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-(B.lo:ℝ) by linarith [hb.1]) 2
    have cost : (w:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-(B.lo:ℝ))^2+
        (angleWeight:ℝ)*(angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).upper≤(a:ℝ) := by exact_mod_cast pay
    exact (add_le_add (mul_le_mul_of_nonneg_left pow wpos) (mul_le_mul_of_nonneg_left θ lpos)).trans cost
  have all (k : ℕ) (B : Bounds) (run : capRun w angleWeight a B k=true) (mem : Contains B V) : goal := by
    induction k generalizing B with
    | zero => exact leaf run mem
    | succ k ih =>
      rcases Bool.or_eq_true_iff.mp run with ok|both
      · exact leaf ok mem
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
        rcases midpoint_cases mem with h|h
        · exact ih _ left h
        · exact ih _ right h
  exact all _ _ run (by simpa [Contains] using hV)

theorem owner_price {i : Fin 9} {V : ℝ} (hV : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤V ∧ V≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) :
    (rimWeight i:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V)^2 + (lambda:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V ≤ (allowance i:ℝ) := cap_price (checked_prices.1 i) (checked_prices.2.2.2 i) checked_prices.2.2.1 hV

theorem cap_total {n : ℕ} (w : Fin 60→ℚ) (d : Fin n→Point) (o : Fin 9→Fin n) :
    (∑ e : Fin 60,(w e:ℝ)*rodCap d o e) =
      (fixedCost w:ℝ)+∑ i : Fin 9,(lastWeight w i:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-radial (d (o i)))^2 := by
  change (∑ e : Fin (51+9),_) = _
  rw [Fin.sum_univ_add]
  congr 1
  · rw [fixedCost,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [rodCap,Fin.castAdd,i.isLt]

theorem budget_for {n : ℕ} (w : Fin 60→ℚ) (angleWeight cutoff : ℚ) (a : Fin 9→ℚ)
    (tests : ∀ i,capRun (lastWeight w i) angleWeight (a i) ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true)
    (upper : fixedCost w+(∑ i,a i)-angleWeight*(3141592/1000000-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)<cutoff)
    (wp : ∀ i,0≤lastWeight w i) (lp : 0≤angleWeight) (d : Fin n→Point) (o : Fin 9→Fin n)
    (rad : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))) :
    (∑ e : Fin 60,(w e:ℝ)*rodCap d o e)<(cutoff:ℝ) := by
  have prices := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cap_price (tests i) (wp i) lp (rad i))
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at prices
  have fixed : (fixedCost w:ℝ)+(∑ i,(a i:ℝ))-(angleWeight:ℝ)*(3141592/1000000-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ))<(cutoff:ℝ) := by
    have cast := (Rat.cast_lt.mpr upper : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ))
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_sum] using cast
  rw [cap_total]
  have θ : (3141592/1000000:ℝ)-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap ≤ ∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i))) := by linarith only [foot,Real.pi_gt_d6]
  linarith only [fixed,prices,mul_le_mul_of_nonneg_left θ (show 0≤(angleWeight:ℝ) by exact_mod_cast lp)]

theorem budget_below {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (rad : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))) :
    (∑ e : Fin 60,(normalizedWeight e:ℝ)*rodCap d o e)<1457/1000:= by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    budget_for normalizedWeight lambda (1457/1000) allowance checked_prices.1 checked_prices.2.1 checked_prices.2.2.2 checked_prices.2.2.1 d o rad foot
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
