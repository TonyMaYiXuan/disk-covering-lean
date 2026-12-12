module

public import DiskCovering.N29.Lower.B17.K11.JetDual
public import DiskCovering.N29.Lower.B17.K11.Affine

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators

def sumForms {n : ℕ} (a : Vector Form n) : Form :=
  ⟨∑ i,(a.get i).center,Vector.ofFn (fun j=>∑ i,(a.get i).grad.get j),∑ i,(a.get i).error⟩
theorem sum_sound {n : ℕ} {a : Vector Form n} {x : Fin 5→ℝ} {s : Fin n→ℝ} (h : ∀ i,Holds (a.get i) x (s i)) :
    Holds (sumForms a) x (∑ i,s i) := by
  have linear : lpart (sumForms a) x=∑ i,lpart (a.get i) x := by
    simp only [sumForms,lpart,get_ofFn,Rat.cast_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have diff : (∑ i,s i)-(((sumForms a).center:ℝ)+lpart (sumForms a) x)=
      ∑ i,(s i-(((a.get i).center:ℝ)+lpart (a.get i) x)) := by
    rw [linear];simp [sumForms,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold Holds;rw [diff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [sumForms] using Finset.sum_le_sum (fun i _=>h i))

def termForms (s v u : Form) :=
  let x:=times (1/3) (sub s (val (B18.Classification.Eighteen.Chord.q-3)));let y:=sub v (val (B18.Classification.Eighteen.Chord.q-1));let z:=times (100/61) u
  features (val 1) x y z prod
def potForm (b : Bool) (s v u : Form) := sumForms (Vector.ofFn (fun j : Fin 10=>times (coeff b j) ((termForms s v u).get j)))
theorem pot_sound {s v u : Form} {x : Fin 5→ℝ} {S V U : ℝ} (unit : Unit x)
    (hs : Holds s x S) (hv : Holds v x V) (hu : Holds u x U) (b : Bool) :
    Holds (potForm b s v u) x (pot b S V U) := by
  let H:=times_sound (1/3) (sub_sound hs (val_sound (B18.Classification.Eighteen.Chord.q-3) x))
  let A:=sub_sound hv (val_sound (B18.Classification.Eighteen.Chord.q-1) x)
  let B:=times_sound (100/61) hu
  have each (j : Fin 10) : Holds ((termForms s v u).get j) x ((realFeatures S V U).get j) := by
    fin_cases j
    · with_unfolding_all change Holds (val 1) x (1:ℝ)
      simpa only [Rat.cast_one] using val_sound 1 x
    · with_unfolding_all
        change Holds _ x ((S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ))
        rw [mul_comm]
        exact H
    · with_unfolding_all exact A
    · with_unfolding_all
        change Holds _ x (U*(100/61:ℚ))
        rw [mul_comm]
        exact B
    · with_unfolding_all
        change Holds _ x (((S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ))*((S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ)))
        rw [mul_comm (S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))]
        exact prod_sound unit H H
    · with_unfolding_all exact prod_sound unit A A
    · with_unfolding_all
        change Holds _ x ((U*(100/61:ℚ))*(U*(100/61:ℚ)))
        rw [mul_comm U]
        exact prod_sound unit B B
    · with_unfolding_all
        change Holds _ x (((S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ))*(V-((B18.Classification.Eighteen.Chord.q-1:ℚ):ℝ)))
        rw [mul_comm (S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))]
        exact prod_sound unit H A
    · with_unfolding_all
        change Holds _ x (((S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ))*(U*(100/61:ℚ)))
        rw [mul_comm (S-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ)), mul_comm U]
        exact prod_sound unit H B
    · with_unfolding_all
        change Holds _ x ((V-((B18.Classification.Eighteen.Chord.q-1:ℚ):ℝ))*(U*(100/61:ℚ)))
        rw [mul_comm U]
        exact prod_sound unit A B
  unfold potForm pot;apply sum_sound
  intro j
  rw [get_ofFn, mul_comm]
  exact times_sound (coeff b j) (each j)

def incomeForm (k : Kind) (p q : Bool) (b : FaceBox) :=
  let h:=input b 0;let a:=input b 1;let z:=input b 2;let u:=input b 3;let v:=input b 4
  if k=.shell then sub (plus (val (cost 1)) (potForm q z h v)) (potForm p a h u)
  else sub (sub (plus (val (cost (tag k))) (potForm p h z v)) (potForm p h a u)) (times adv (sub v u))
theorem income_sound (k : Kind) (p q : Bool) {B : FaceBox} {t : Vars} (h : Inside B t) :
    Holds (incomeForm k p q B) (normalized B t) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t) := by
  obtain ⟨unit,all⟩:=normalizes h
  by_cases shell : k=.shell
  · simp only [incomeForm,DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,ite_eq_left shell]
    exact sub_sound (plus_sound (val_sound _ _) (pot_sound unit (all 2) (all 0) (all 4) q)) (pot_sound unit (all 1) (all 0) (all 3) p)
  · simp only [incomeForm,DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,ite_eq_right shell]
    exact sub_sound (sub_sound (plus_sound (val_sound _ _) (pot_sound unit (all 0) (all 2) (all 4) p))
      (pot_sound unit (all 0) (all 1) (all 3) p)) (times_sound adv (sub_sound (all 4) (all 3)))

def charged (k : Kind) (p q : Bool) (B : FaceBox) (price : Vector ℚ 5) :=
  sub (incomeForm k p q B) (sumForms (Vector.ofFn (fun i=>times (price.get i) ((forms B).get i))))
theorem income_lower {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} (h : Inside B t) (e : Edges t)
    (price : Vector ℚ 5) (positive : ∀ i,0≤price.get i) :
    (lower (charged k p q B price):ℝ)≤DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t := by
  let vals : Fin 5→ℝ:=fun i=>(price.get i:ℝ)*(rows t).get i
  have all : Holds (sumForms (Vector.ofFn (fun i=>times (price.get i) ((forms B).get i)))) (normalized B t) (∑ i,vals i) := by
    apply sum_sound
    intro i
    simpa only [get_ofFn,vals] using times_sound (price.get i) (enclose h i)
  have h0:=sub_sound (income_sound k p q h) all
  have lo:=(abs_le.mp (reach (normalizes h).1 h0)).1
  have cost : 0≤∑ i,vals i := Finset.sum_nonneg (fun i _=>mul_nonneg (by exact_mod_cast positive i) (feasible e i))
  change -(rad (charged k p q B price):ℝ)≤DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t-(∑ i,vals i)-((charged k p q B price).center:ℝ) at lo
  dsimp only [lower];push_cast;linarith only [lo,cost]

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
