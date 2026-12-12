module

public import DiskCovering.N29.Lower.B17.K11.Price
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N29.Lower.B17.K11.Price

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped BigOperators Classical

def features {α : Type*} (one x y z : α) (prod : α→α→α) : Vector α 10 :=
  #v[one,x,y,z,prod x x,prod y y,prod z z,prod x y,prod x z,prod y z]
def coeff (b : Bool) (i : Fin 10) : ℚ :=
  ((normalPrice.get i+(if b then markPrice.get i else 0):ℤ):ℚ)/10^8
def featuresBox (S V A : Bounds) : Vector Bounds 10 := features (pointBounds 1)
  (scaleBounds (subBounds S (pointBounds (B18.Classification.Eighteen.Chord.q-3))) (1/3))
  (subBounds V (pointBounds (B18.Classification.Eighteen.Chord.q-1))) (scaleBounds A (100/61)) mulBounds
def potBox (b : Bool) (S V A : Bounds) : Bounds :=
  let terms (i : Fin 10) := scaleBounds ((featuresBox S V A).get i) (coeff b i)
  ⟨∑ i,(terms i).lo,∑ i,(terms i).hi⟩

structure FaceBox where
  hold : Bounds
  old : Bounds
  new : Bounds
  angleOld : Bounds
  angleNew : Bounds
  deriving Repr

def ordinaryCheck (b : Bool) (B : FaceBox) (low : ℚ) : Bool :=
  decide ((∀ i,(DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B.old (R i)).check B.old (R i)=true) ∧
    0≤adv ∧ low≤cost 0+(potBox b B.hold B.new B.angleNew).lo-
      (potBox b B.hold B.old B.angleOld).hi-adv*(B.angleNew.hi-B.angleOld.lo)-fixedCap B.old)

def ordinaryProbe : FaceBox := ⟨⟨239/100,241/100⟩,⟨399/100,401/100⟩,
  ⟨399/100,401/100⟩,⟨-151/1000,-149/1000⟩,⟨149/1000,151/1000⟩⟩

theorem ordinary_probe_run : ordinaryCheck false ordinaryProbe (47/100)=true := by native_decide

noncomputable section
def realFeatures (s v a : ℝ) := features 1 ((s-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ))
  (v-((B18.Classification.Eighteen.Chord.q-1:ℚ):ℝ)) (a*(100/61:ℚ)) (·*·)

def pot (b : Bool) (s v a : ℝ) : ℝ := ∑ i,(realFeatures s v a).get i*(coeff b i:ℝ)

theorem features_cover {S V A : Bounds} {s v a : ℝ} (hs : Contains S s)
    (hv : Contains V v) (ha : Contains A a) (i : Fin 10) :
    Contains ((featuresBox S V A).get i) ((realFeatures s v a).get i) := by
  have hx := scaleBounds_contains (subBounds_contains hs (pointBounds_contains (B18.Classification.Eighteen.Chord.q-3))) (1/3)
  have hy := subBounds_contains hv (pointBounds_contains (B18.Classification.Eighteen.Chord.q-1))
  have hz := scaleBounds_contains ha (100/61)
  fin_cases i
  · change Contains (pointBounds 1) (1:ℝ)
    exact ⟨by norm_num [pointBounds],by norm_num [pointBounds]⟩
  all_goals first
    | exact hx
    | exact hy
    | exact hz
    | exact mulBounds_contains hx hx
    | exact mulBounds_contains hy hy
    | exact mulBounds_contains hz hz
    | exact mulBounds_contains hx hy
    | exact mulBounds_contains hx hz
    | exact mulBounds_contains hy hz

theorem pot_cover (b : Bool) {S V A : Bounds} {s v a : ℝ} (hs : Contains S s)
    (hv : Contains V v) (ha : Contains A a) : Contains (potBox b S V A) (pot b s v a) := by
  have h (i) := scaleBounds_contains (features_cover hs hv ha i) (coeff b i)
  unfold Contains potBox pot
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (h i).1),Finset.sum_le_sum (fun i _ => (h i).2)⟩

def ordinaryNet (b : Bool) (h a v u t : ℝ) :=
  (cost 0:ℝ)+pot b h v t-pot b h a u-(adv:ℝ)*(t-u)-ownerPay a

theorem ordinary_sound {b : Bool} {B : FaceBox} {lo : ℚ} (run : ordinaryCheck b B lo=true)
    {h a v u t : ℝ} (hh : Contains B.hold h) (ha : Contains B.old a) (hv : Contains B.new v)
    (hu : Contains B.angleOld u) (ht : Contains B.angleNew t) : (lo:ℝ)≤ordinaryNet b h a v u t := by
  obtain ⟨tests,pos,costs⟩ := of_decide_eq_true run
  have loNew := (pot_cover b hh hv ht).1
  have hiOld := (pot_cover b hh ha hu).2
  have march := mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hu.1) (show 0≤(adv:ℝ) by exact_mod_cast pos)
  have occ := owner_bound ha tests
  have money : (lo:ℝ)≤(cost 0:ℝ)+(potBox b B.hold B.new B.angleNew).lo-(potBox b B.hold B.old B.angleOld).hi-
      (adv:ℝ)*((B.angleNew.hi:ℝ)-B.angleOld.lo)-fixedCap B.old := by exact_mod_cast costs
  unfold ordinaryNet
  linarith only [loNew,hiOld,march,occ,money]

theorem ordinary_probe {h a v u t : ℝ} (hh : Contains ordinaryProbe.hold h)
    (ha : Contains ordinaryProbe.old a) (hv : Contains ordinaryProbe.new v)
    (hu : Contains ordinaryProbe.angleOld u) (ht : Contains ordinaryProbe.angleNew t) :
    (47/100:ℝ)≤ordinaryNet false h a v u t := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using ordinary_sound ordinary_probe_run hh ha hv hu ht

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
