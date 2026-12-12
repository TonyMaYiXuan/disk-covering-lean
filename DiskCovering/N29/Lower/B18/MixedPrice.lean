module

public import DiskCovering.N29.Lower.B18.MixedBank
meta import DiskCovering.N29.Lower.B18.MixedBank

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval Geometry.Circle.HarmonicCapTree
open scoped BigOperators Classical

def shift (b : Bool) : ℚ := if b then 0 else 1
def argument (b : Bool) (v : ℚ) : ℚ := if b then 2/v else 1/(v-1)
def halfUpper (b : Bool) (v : ℚ) := proposeAngle (lowerRoot (1-(argument b v)^2))
def guard (t : Fin 648) (i : Port t) (B : Bounds) : Bool :=
  let b := double t i
  let row := angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  let A := halfUpper b B.lo
  (row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q && Exact.Interval.InverseTrigUpper.asinCheck (argument b B.lo) A) &&
    decide (1<B.lo ∧ last t i*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-B.lo+shift b)^2+lam t*row.upper+charge t i*A≤upper t i)
def run (t : Fin 648) (i : Port t) (B : Bounds) : ℕ→Bool
  | 0 => guard t i B
  | k+1 => guard t i B || (run t i (leftHalf B) k && run t i (rightHalf B) k)
def radialCheck (t : Fin 648) := decide (∀ i,run t i ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true)
def verified (t : Fin 648) : Bool :=
  let E := elimination t
  (gram t E && radialCheck t) && angular t (filled t E)
def probe : Fin 648 := 0
theorem probe_input : ear probe=∅ ∧ fan probe=3 ∧ repeatMask probe={0} ∧ (layouts.get probe).template=10 := by native_decide
theorem probe_checked : verified probe=true := by native_decide

noncomputable section
theorem radius_sound (t : Fin 648) (ok : radialCheck t=true) (i : Port t) {v : ℝ}
    (range : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤v ∧ v≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) :
    (last t i:ℝ)*(radiusLeg (double t i) v)^2+(lam t:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q v+(charge t i:ℝ)*half (double t i) v≤(upper t i:ℝ) := by
  let b := double t i
  let goal := (last t i:ℝ)*(radiusLeg b v)^2+(lam t:ℝ)*beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q v+(charge t i:ℝ)*half b v≤(upper t i:ℝ)
  have leaf {B : Bounds} (h : guard t i B=true) (mem : Contains B v) : goal := by
    obtain ⟨checks,cost⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨foot,cone⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨pos,price⟩ := of_decide_eq_true cost
    have pp : 1<(B.lo:ℝ) := by exact_mod_cast pos
    have a : half b v≤(halfUpper b B.lo:ℝ) := by
      cases e : b
      · have c := Exact.Interval.InverseTrigUpper.asin_sound cone (x:=1/(v-1)) (by
          change 1/(v-1)≤(argument b B.lo:ℝ)
          rw [e]; simp only [argument,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
          exact one_div_le_one_div_of_le (by linarith) (sub_le_sub_right mem.1 1))
        change Real.arcsin _≤(halfUpper b B.lo:ℝ) at c
        simpa only [e, half, step, Bool.false_eq_true, ite_false, ite_true] using c
      · have c := Exact.Interval.InverseTrigUpper.asin_sound cone (x:=2/v) (by
          change 2/v≤(argument b B.lo:ℝ)
          rw [e]; simp only [argument,ite_true,Rat.cast_div,Rat.cast_ofNat]
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) mem.1)
        change Real.arcsin _≤(halfUpper b B.lo:ℝ) at c
        simpa only [e, half, ite_true] using c
    have leg0 : 0≤radiusLeg b v := by cases b <;> simp [radiusLeg] <;> linarith only [range.2]
    have leg : radiusLeg b v≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-(B.lo:ℝ)+(shift b:ℝ) := by
      cases b <;> simp [radiusLeg,shift] <;> linarith only [mem.1]
    have w0 : 0≤(last t i:ℝ) := by unfold last weight; positivity
    have l0 : 0≤(lam t:ℝ) := by unfold lam; positivity
    have k0 : 0≤(charge t i:ℝ) := by unfold charge κ; positivity
    have top : (last t i:ℝ)*((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-(B.lo:ℝ)+(shift b:ℝ))^2+(lam t:ℝ)*(angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).upper+
        (charge t i:ℝ)*(halfUpper b B.lo:ℝ)≤(upper t i:ℝ) := by exact_mod_cast price
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ leg0 leg 2) w0)
      (mul_le_mul_of_nonneg_left ((angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).sound foot mem) l0)) (mul_le_mul_of_nonneg_left a k0)).trans top
  have all (k : ℕ) (B : Bounds) (h : run t i B k=true) (mem : Contains B v) : goal := by
    induction k generalizing B with
    | zero => exact leaf h mem
    | succ k ih =>
      rcases Bool.or_eq_true_iff.mp h with a|c
      · exact leaf a mem
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp c
        rcases midpoint_cases mem with p|p
        · exact ih _ l p
        · exact ih _ r p
  exact all _ _ ((of_decide_eq_true ok) i) (by simpa [Contains] using range)

theorem paid {n : ℕ} (t : Fin 648) (ok : radialCheck t=true) (d : Fin n→Point) (o : Fin 9→Fin n)
    (V : Port t→ℝ) (atV : ∀ i,V i=radial (d (o (start (repeatMask t) i))))
    (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤V i ∧ V i≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (c : Port t→Point) (foot : Real.pi-((18-m t:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (V i))
    (lim : ∀ i,|gap c i|≤half (double t i) (V i)+half (double t (finRotate (m t) i)) (V (finRotate (m t) i))) :
    (∑ e : Rod t,(weight t e:ℝ)*bill (support t) d o e)+(∑ i,(κ t i:ℝ)*gap c i)≤(price t:ℝ) := by
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => radius_sound t ok i (range i))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at q
  have πlo : (3141592/1000000:ℝ)-((18-m t:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (V i) := by linarith only [foot,Real.pi_gt_d6]
  let cost (i : Port t) := half (double t i) (V i)
  have rotate : (∑ i,(κ t i:ℝ)*cost (finRotate (m t) i))=∑ i,(κ t ((finRotate (m t)).symm i):ℝ)*cost i := by
    simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp (finRotate (m t)) (fun i => (κ t ((finRotate (m t)).symm i):ℝ)*cost i)
  have turns := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (lim i)) (show 0≤(κ t i:ℝ) by unfold κ; positivity))
  change (∑ i,(κ t i:ℝ)*gap c i)≤∑ i,(κ t i:ℝ)*(cost i+cost (finRotate (m t) i)) at turns
  simp_rw [mul_add] at turns
  rw [Finset.sum_add_distrib,rotate,←Finset.sum_add_distrib] at turns
  simp_rw [←add_mul] at turns
  have split : (∑ e : Rod t,(weight t e:ℝ)*bill (support t) d o e)=(fixedBill t:ℝ)+
      ∑ i,(last t i:ℝ)*radiusLeg (double t i) (V i)^2 := by
    change (∑ e : Fin (fixed t+m t),_)=_
    rw [Fin.sum_univ_add]
    congr 1
    · rw [fixedBill,Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp [bill,Fin.castAdd,fixed,support,e.isLt]
    · apply Finset.sum_congr rfl
      intro i _
      simp [bill,Fin.natAdd,fixed,support,last,double,atV]
  rw [split]
  simp only [price,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
  simp only [charge,Rat.cast_add] at q
  dsimp [cost] at turns
  linarith only [q,turns,mul_le_mul_of_nonneg_left πlo (show 0≤(lam t:ℝ) by unfold lam; positivity)]
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
