module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.N29.Lower.B17.K11.Supply
public import DiskCovering.N29.Lower.Classification.TenInnerReplay
meta import DiskCovering.N29.Lower.B17.K11.Supply

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
def centers : Vector ℕ 3 := #v[260000,274286,451125]
def fixedPrice : Vector ℕ 3 := #v[198719219,62096066,372331269]
def movingPrice : Vector ℕ 3 := #v[0,279412533,170031312]
def advancePrice : ℕ := 800000000
def facePrice : Vector ℤ 3 := #v[257556279,364569130,380533087]
def tolerance : Vector ℕ 3 := #v[1060000,1800000,2800000]
def normalPrice : Vector ℤ 10 := #v[0,0,0,145862375,0,0,7899401,-16751595,106263460,92131091]
def markPrice : Vector ℤ 10 := #v[-118579940,451068677,-33401187,-98568717,-308973040,-4180744,-3548400,81467953,282277167,53506432]
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open Geometry.Basic (length sqNorm vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Exact.Interval
open scoped BigOperators Classical

def w (i : Fin 3) : ℚ := (fixedPrice.get i:ℚ)/10^8
def m (i : Fin 3) : ℚ := (movingPrice.get i:ℚ)/10^8
def R (i : Fin 3) : ℚ := (centers.get i:ℚ)/10^5
def cost (i : Fin 3) : ℚ := (facePrice.get i:ℚ)/10^8
def tol (i : Fin 3) : ℚ := (tolerance.get i:ℚ)/10^8
def adv : ℚ := (advancePrice:ℚ)/10^8
def demand : ℚ := w 0+w 1+w 2+m 1+m 2
def bound (B : Bounds) (i : Fin 3) := (angleRow B (R i)).upper
def fixedCap (B : Bounds) := w 0*bound B 0+w 1*bound B 1+w 2*bound B 2
def ownerBox : Bounds := ⟨B18.Classification.Eighteen.Chord.q-1,B18.Classification.Eighteen.Chord.q⟩
def budgetOverrun (e : ℕ) : ℚ := ((17-2*e:ℕ):ℚ)*(cost 0+tol 0)+11*(cost 1+tol 1)+
  (e:ℚ)*(cost 2+tol 2)+(e:ℚ)*fixedCap ownerBox-(3141592/1000000)*(2*adv+demand)

theorem price_checks :
    (∀ i,0≤w i ∧ 0≤m i ∧ (angleRow ownerBox (R i)).check ownerBox (R i)=true) ∧
    (R 2=B18.Classification.Eighteen.Chord.q ∧ (∀ i : Fin 2,1+eccentricity<R (i.castAdd 1) ∧ R (i.castAdd 1)≤B18.Classification.Eighteen.Chord.q)) ∧
    0≤2*adv+demand ∧ budgetOverrun 0<0 ∧ budgetOverrun 1<0 := by native_decide

noncomputable section
def shellPay (s : ℝ) : ℝ := (w 0:ℝ)*beta (R 0) s+(w 1:ℝ)*beta (R 1) s
def ownerPay (s : ℝ) : ℝ := shellPay s+(w 2:ℝ)*beta (R 2) s
def markPay (s t y : ℝ) : ℝ := (m 1:ℝ)*capMass (-2) 1 s t y+(m 2:ℝ)*capMass (-5/2) (3/2) s t y
def totalPay {n : ℕ} (d : Fin n→Point) (S O N : Finset (Fin n)) (x : Fin n) : ℝ :=
  (∑ i∈S,shellPay (length (scaled d i)))+(∑ i∈O,ownerPay (length (scaled d i)))+
    ∑ i∈N,markPay (length (scaled d i)) (length (vsub (scaled d i) (scaled d x))) (sqNorm (scaled d x))

theorem owner_bound {B : Bounds} {v : ℝ} (hv : Contains B v)
    (hh : ∀ i,(angleRow B (R i)).check B (R i)=true) : ownerPay v≤(fixedCap B:ℝ) := by
  unfold ownerPay shellPay fixedCap
  push_cast
  have each (i : Fin 3) := mul_le_mul_of_nonneg_left ((angleRow B (R i)).sound (hh i) hv)
    (show 0≤(w i:ℝ) by exact_mod_cast (price_checks.1 i).1)
  exact add_le_add (add_le_add (each 0) (each 1)) (each 2)

theorem needed {n : ℕ} {d : Fin n→Point} {S O N : Finset (Fin n)} {x : Fin n}
    (h : Supply d S O N x) (disjoint : Disjoint S O) : Real.pi*(demand:ℝ)≤totalPay d S O N x := by
  obtain ⟨_,_,_,_,_,first,target,moving⟩ := h
  let Z := scaled d
  have lo (i : Fin 2) : 1+(eccentricity:ℝ)<(R (i.castAdd 1):ℝ) := by exact_mod_cast (price_checks.2.1.2 i).1
  have hi (i : Fin 2) : (R (i.castAdd 1):ℝ)≤(B18.Classification.Eighteen.Chord.q:ℝ) := by exact_mod_cast (price_checks.2.1.2 i).2
  have F (i : Fin 2) := mul_le_mul_of_nonneg_left (first _ (lo i) (hi i))
    (show 0≤(w (i.castAdd 1):ℝ) by exact_mod_cast (price_checks.1 _).1)
  have f0 := F 0
  have f1 := F 1
  change (w 0:ℝ)*Real.pi≤(w 0:ℝ)*∑ i∈S∪O,beta (R 0) (length (Z i)) at f0
  change (w 1:ℝ)*Real.pi≤(w 1:ℝ)*∑ i∈S∪O,beta (R 1) (length (Z i)) at f1
  rw [Finset.sum_union disjoint] at f0 f1
  rw [←price_checks.2.1.1] at target
  have f2 := mul_le_mul_of_nonneg_left target (show 0≤(w 2:ℝ) by exact_mod_cast (price_checks.1 2).1)
  have g1 := mul_le_mul_of_nonneg_left (moving (-2) 1 (by norm_num) (by norm_num [densityMinimum,minimumPoint,max_def,min_def]))
    (show 0≤(m 1:ℝ) by exact_mod_cast (price_checks.1 1).2.1)
  have g2 := mul_le_mul_of_nonneg_left (moving (-5/2) (3/2) (by norm_num) (by norm_num [densityMinimum,minimumPoint,max_def,min_def]))
    (show 0≤(m 2:ℝ) by exact_mod_cast (price_checks.1 2).2.1)
  unfold totalPay shellPay ownerPay markPay demand
  simp only [shellPay,Finset.sum_add_distrib,←Finset.mul_sum,Rat.cast_add]
  dsimp only [Z] at f0 f1
  linarith only [f0,f1,f2,g1,g2]

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
