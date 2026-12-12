module

public import DiskCovering.N29.Lower.B18.BlendBank

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree
open scoped BigOperators

def prev (i : Fin 9) := (finRotate 9).symm i
def charge (r : Row) (i : Fin 9) := κ r i+κ r (prev i)
def cone (B : Bounds) : ℚ := proposeAngle (lowerRoot (1-(1/(B.lo-1))^2))
def guardWith (r : Row) (i : Fin 9) (lam : ℚ) (B : Bounds) : Bool :=
  let row := angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  let θ := cone B
  let bill := max ((B.lo-1-a r i)^2) ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-a r i)^2)+(b r i)^2
  (row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q && Exact.Interval.InverseTrigUpper.asinCheck (1/(B.lo-1)) θ) &&
    decide (1<B.lo ∧ lastWeight (weight r) i*bill+lam*row.upper+charge r i*θ≤ownerCap r i)

def runWith (r : Row) (i : Fin 9) (lam : ℚ) (B : Bounds) : ℕ→Bool
  | 0 => guardWith r i lam B
  | k+1 => guardWith r i lam B || (runWith r i lam (leftHalf B) k && runWith r i lam (rightHalf B) k)
abbrev radiusRun (r : Row) (i : Fin 9) := runWith r i (angleWeight r)
def prices (r : Row) : Bool := decide (∀ i,radiusRun r i ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true)

noncomputable section
def legBill (r : Row) (i : Fin 9) (V : ℝ) :=
  max ((V-1-(a r i:ℝ))^2) (((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-(a r i:ℝ))^2)+(b r i:ℝ)^2
def rodBill {n : ℕ} (r : Row) (d : Fin n→Point) (o : Fin 9→Fin n) (e : Fin 60) :=
  if h : e.val<51 then 1 else
    let i : Fin 9 := ⟨e.val-51,by omega⟩
    legBill r i (radial (d (o i)))

theorem priceWith_sound (r : Row) (i : Fin 9) (lam : ℚ) (nonneg : 0≤lam)
    (ok : runWith r i lam ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) {V : ℝ}
    (range : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤V ∧ V≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) :
    (lastWeight (weight r) i:ℝ)*legBill r i V+(lam:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V+
      (charge r i:ℝ)*step V≤(ownerCap r i:ℝ) := by
  let goal := (lastWeight (weight r) i:ℝ)*legBill r i V+(lam:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V+
    (charge r i:ℝ)*step V≤(ownerCap r i:ℝ)
  have leaf {B : Bounds} (h : guardWith r i lam B=true) (mem : Contains B V) : goal := by
    obtain ⟨checks,payment⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨foot,angle⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨pos,bill⟩ := of_decide_eq_true payment
    have pos' : 1<(B.lo:ℝ) := by exact_mod_cast pos
    have inv : 1/(V-1)≤((1/(B.lo-1):ℚ):ℝ) := by
      push_cast
      exact one_div_le_one_div_of_le (by linarith) (sub_le_sub_right mem.1 1)
    have turns := Exact.Interval.InverseTrigUpper.asin_sound angle inv
    have width := (angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).sound foot mem
    let lo := B.lo
    let hi : ℝ := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
    have leg : legBill r i V≤max (((lo:ℝ)-1-(a r i:ℝ))^2) ((hi-(a r i:ℝ))^2)+(b r i:ℝ)^2 := by
      unfold legBill
      apply add_le_add_left
      apply max_le
      · have hh := DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.leg_cap (lo:=(lo:ℝ)-1) (hi:=hi) (ρ:=V-1)
          ⟨sub_le_sub_right mem.1 1,by dsimp [hi]; linarith only [range.2]⟩ (a r i:ℝ) 0
        simpa using hh
      · exact le_max_right _ _
    have w0 : 0≤(lastWeight (weight r) i:ℝ) := by unfold lastWeight weight; positivity
    have l0 : 0≤(lam:ℝ) := by exact_mod_cast nonneg
    have c0 : 0≤(charge r i:ℝ) := by unfold charge κ; positivity
    have top : (lastWeight (weight r) i:ℝ)*(max (((lo:ℝ)-1-(a r i:ℝ))^2) ((hi-(a r i:ℝ))^2)+(b r i:ℝ)^2)+
        (lam:ℝ)*(angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).upper+(charge r i:ℝ)*cone B≤(ownerCap r i:ℝ) := by
      have castBill := Rat.cast_le (K:=ℝ).mpr bill
      push_cast at castBill
      exact castBill
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left leg w0) (mul_le_mul_of_nonneg_left width l0))
      (mul_le_mul_of_nonneg_left turns c0)).trans top
  have all (k : ℕ) (B : Bounds) (hh : runWith r i lam B k=true) (mem : Contains B V) : goal := by
    induction k generalizing B with
    | zero => exact leaf hh mem
    | succ k ih =>
      rcases Bool.or_eq_true_iff.mp hh with h|both
      · exact leaf h mem
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
        rcases midpoint_cases mem with h|h
        · exact ih _ l h
        · exact ih _ r h
  exact all _ _ ok (by simpa [Contains] using range)

theorem price_sound (r : Row) (ok : prices r=true) (i : Fin 9) {V : ℝ}
    (range : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤V ∧ V≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) :
    (lastWeight (weight r) i:ℝ)*legBill r i V+(angleWeight r:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q V+
      (charge r i:ℝ)*step V≤(ownerCap r i:ℝ) :=
  priceWith_sound r i (angleWeight r) (by unfold angleWeight; positivity) ((of_decide_eq_true ok) i) range

theorem paid {n : ℕ} (r : Row) (h : prices r=true) (d : Fin n→Point) (o : Fin 9→Fin n) (w : Fin 9→Point)
    (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i))))
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) :
    (∑ e : Fin 60,(weight r e:ℝ)*rodBill r d o e)+(∑ i,(κ r i:ℝ)*turn w i)≤(ceiling r:ℝ) := by
  let V := fun i => radial (d (o i))
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => price_sound r h i (range i))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have b : (3141592/1000000:ℝ)-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (V i) := by linarith only [foot,Real.pi_gt_d6]
  have rot : (∑ i,(κ r i:ℝ)*step (V (finRotate 9 i)))=∑ i,(κ r (prev i):ℝ)*step (V i) := by
    simpa only [prev,Equiv.symm_apply_apply] using (Equiv.sum_comp (finRotate 9) (fun i => (κ r (prev i):ℝ)*step (V i)))
  have turns := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (stepCap i)) (show 0≤(κ r i:ℝ) by dsimp [κ]; positivity))
  change (∑ i,(κ r i:ℝ)*turn w i)≤∑ i,(κ r i:ℝ)*(step (V i)+step (V (finRotate 9 i))) at turns
  simp_rw [mul_add] at turns
  rw [Finset.sum_add_distrib,rot,←Finset.sum_add_distrib] at turns
  simp_rw [←add_mul] at turns
  have split : (∑ e : Fin 60,(weight r e:ℝ)*rodBill r d o e)=(fixedCost (weight r):ℝ)+
      ∑ i,(lastWeight (weight r) i:ℝ)*legBill r i (V i) := by
    change (∑ e : Fin (51+9),_)=_
    rw [Fin.sum_univ_add]
    congr 1
    rw [fixedCost,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [rodBill,Fin.castAdd,i.isLt]
  rw [split]
  simp only [ceiling,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat]
  simp only [charge,Rat.cast_add] at total
  linarith only [total,turns,mul_le_mul_of_nonneg_left b (show 0≤(angleWeight r:ℝ) by unfold angleWeight; positivity)]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
