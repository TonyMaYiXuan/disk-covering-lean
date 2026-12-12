module

public import DiskCovering.N29.Lower.B18.OffsetEnvelope
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree
open scoped BigOperators

noncomputable def fixedMass (t : ℝ) : ℝ := ∑ i,(price i:ℝ)*beta (radius i) t

@[noinline] def table (T : Bounds) := Vector.ofFn (fun i : Fin 36 => angleRow T (radius i))
def rowPrice (rows : Vector AngleRow 36) := ∑ i,price i*(rows.get i).upper
def rowCheck (T : Bounds) (rows : Vector AngleRow 36) :=
  decide (∀ i,(rows.get i).check T (radius i)=true)
def paid (T : Bounds) := rowPrice (table T)
def checkedRows (T : Bounds) := rowCheck T (table T)

def root (S : Bounds) : Bounds := ⟨lowerRoot (1-S.hi^2/4),lowerRoot (1-S.lo^2/4)+1/rootScale⟩
def sineBox (S : Bounds) : Bounds := ⟨1-S.hi^2/4,1-S.lo^2/4⟩
def movingPrice (T S : Bounds) := movingPriceWith T S (root S) (proposeAngle (S.lo/2))

@[noinline] def radialData (T : Bounds) : ℚ × Bool :=
  let rows := table T
  (rowPrice rows, rowCheck T rows)

def distanceData (S : Bounds) : ℚ × Bounds × Bool :=
  let a := proposeAngle (S.lo/2)
  let R := root S
  (a, R, decide (0<S.lo ∧ S.hi≤2 ∧ CheckSqrt (sineBox S) R) && Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) a)

def acceptWith (T S : Bounds) (radial : ℚ × Bool) (distance : ℚ × Bounds × Bool) : Bool :=
  decide (offsetLimit≤T.lo) &&
    ((decide (radial.1+movingPriceWith T S distance.2.1 distance.1≤shellCap) && radial.2) && distance.2.2)

def accept (T S : Bounds) : Bool := acceptWith T S (radialData T) (distanceData S)

theorem fixed_sound {T : Bounds} {t : ℝ} (rows : checkedRows T=true) (ht : Contains T t) :
    fixedMass t≤(paid T:ℝ) := by
  unfold checkedRows rowCheck at rows
  have rr : ∀ i,((table T).get i).check T (radius i)=true := of_decide_eq_true rows
  simp only [fixedMass,paid,rowPrice,Rat.cast_sum,Rat.cast_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (((table T).get i).sound (rr i) ht) (by exact_mod_cast (prices.1 i).2.2.le))

set_option maxHeartbeats 1000000 in
theorem accept_sound {T S : Bounds} (H : accept T S=true) {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s) (lo : (7/20:ℝ)^2≤y)
    (hi : y≤(49/100:ℝ)^2) (dy : (t-s)^2≤y) : fixedMass t+paidCap t s y≤(shellCap:ℝ) := by
  have parts (radial : ℚ × Bool) (distance : ℚ × Bounds × Bool)
      (ok : acceptWith T S radial distance = true) :
      offsetLimit ≤ T.lo ∧
      radial.1 + movingPriceWith T S distance.2.1 distance.1 ≤ shellCap ∧
      radial.2 = true ∧ distance.2.2 = true := by
    unfold acceptWith at ok
    obtain ⟨domain, tests⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨fixed, moving⟩ := Bool.and_eq_true_iff.mp tests
    obtain ⟨cost, rows⟩ := Bool.and_eq_true_iff.mp fixed
    exact ⟨of_decide_eq_true domain, of_decide_eq_true cost, rows, moving⟩
  unfold accept at H
  obtain ⟨domain, cost, rows, moving⟩ := parts (radialData T) (distanceData S) H
  simp only [distanceData] at moving
  obtain ⟨arith,ak⟩ := Bool.and_eq_true_iff.mp moving
  obtain ⟨sp,_,rt⟩ := of_decide_eq_true arith
  have sp' : (0:ℝ)<S.lo := by exact_mod_cast sp
  have sr := Exact.Interval.sqrt rt (x:=1-s^2/4) (by
    constructor <;> dsimp [sineBox] <;> push_cast <;>
      nlinarith only [pow_le_pow_left₀ sp'.le hs.1 2,pow_le_pow_left₀ (sp'.trans_le hs.1).le hs.2 2])
  have ar := Exact.Interval.InverseTrigUpper.acos_sound ak (show ((S.lo/2:ℚ):ℝ)≤s/2 by push_cast; linarith [hs.1])
  have tlo : (offsetLimit:ℝ)≤T.lo := Rat.cast_le.mpr domain
  have lo' : (offsetFloor:ℝ)^2≤y := by simpa [offsetFloor] using lo
  have hi' : y≤(offsetLimit:ℝ)^2 := by simpa [offsetLimit] using hi
  have hb : paidCap t s y≤(movingPrice T S:ℝ) := moving_bound tlo sp' ht hs lo' hi' dy sr ar
  have priceQ : paid T + movingPrice T S ≤ shellCap := by
    simpa only [radialData, distanceData, movingPrice, paid] using cost
  have price : (paid T:ℝ)+(movingPrice T S:ℝ)≤(shellCap:ℝ) := by
    simpa only [Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 priceQ
  exact (add_le_add (fixed_sound (by simpa only [radialData, checkedRows] using rows) ht) hb).trans price

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
