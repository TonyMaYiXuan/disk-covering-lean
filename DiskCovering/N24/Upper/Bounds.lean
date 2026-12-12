module

public import DiskCovering.N24.Upper.Geometry
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N24.Upper
open Geometry.Rod (orient)
open Geometry.Basic (cross sqNorm vsub)
open Exact.Interval
open Geometry.Rod.MeshCertificate (Step)

abbrev PointBounds := Bounds × Bounds
def PointBounds.Holds (b : PointBounds) (x : Point) : Prop :=
  Contains b.1 x.1 ∧ Contains b.2 x.2

def minusB (a b : PointBounds) : PointBounds :=
  (subBounds a.1 b.1, subBounds a.2 b.2)
def detB (a b : PointBounds) : Bounds :=
  subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)
def normB (a : PointBounds) : Bounds :=
  addBounds (mulBounds a.1 a.1) (mulBounds a.2 a.2)
def orientB (a b c : PointBounds) : Bounds := detB (minusB b a) (minusB c a)
def scaleOne (a t : Bounds) : Bounds := subBounds (addBounds (pointBounds 1) a) t
def denomB (a b : PointBounds) : Bounds := mulBounds (pointBounds 2) (detB a b)
def inverseB (b : Bounds) : Bounds := ⟨b.hi⁻¹,b.lo⁻¹⟩
def NonzeroB (b : Bounds) : Prop := 0 < b.lo ∨ b.hi < 0
instance (b : Bounds) : Decidable (NonzeroB b) := by unfold NonzeroB; infer_instance
def anchorB (a b : PointBounds) (t : Bounds) : PointBounds :=
  let l := scaleOne (normB a) t
  let r := scaleOne (normB b) t
  let inv := inverseB (denomB a b)
  (mulBounds (subBounds (mulBounds l b.2) (mulBounds r a.2)) inv,
   mulBounds (subBounds (mulBounds a.1 r) (mulBounds b.1 l)) inv)

def residualB (a b c : PointBounds) (t : Bounds) : Bounds :=
  let d := orientB a b c
  subBounds (mulBounds (mulBounds (normB (minusB a b)) (normB (minusB a c)))
               (normB (minusB b c)))
    (mulBounds (mulBounds (pointBounds 4) t) (mulBounds d d))

theorem minusB_sound {a b : PointBounds} {x y : Point}
    (hx : a.Holds x) (hy : b.Holds y) : (minusB a b).Holds (vsub x y) :=
  ⟨subBounds_contains hx.1 hy.1, subBounds_contains hx.2 hy.2⟩
theorem detB_sound {a b : PointBounds} {x y : Point}
    (hx : a.Holds x) (hy : b.Holds y) : Contains (detB a b) (cross x y) :=
  subBounds_contains (mulBounds_contains hx.1 hy.2) (mulBounds_contains hx.2 hy.1)
theorem normB_sound {a : PointBounds} {x : Point} (hx : a.Holds x) :
    Contains (normB a) (sqNorm x) := by
  simpa only [normB, sqNorm, pow_two] using
    addBounds_contains (mulBounds_contains hx.1 hx.1) (mulBounds_contains hx.2 hx.2)
theorem orientB_sound {a b c : PointBounds} {x y z : Point}
    (hx : a.Holds x) (hy : b.Holds y) (hz : c.Holds z) :
    Contains (orientB a b c) (orient x y z) :=
  detB_sound (minusB_sound hy hx) (minusB_sound hz hx)

theorem pos_sound {b : Bounds} {x : ℝ} (hx : Contains b x) (h : 0 < b.lo) : 0 < x := by
  have hp : (0:ℝ) < b.lo := by exact_mod_cast h
  exact hp.trans_le hx.1

theorem scaleOne_sound {a t : Bounds} {x s : ℝ} (hx : Contains a x) (hs : Contains t s) :
    Contains (scaleOne a t) (1+x-s) := by
  simpa only [scaleOne, Rat.cast_one] using
    subBounds_contains (addBounds_contains (pointBounds_contains 1) hx) hs

theorem anchorB_sound {a b : PointBounds} {t : Bounds} {x y : Point} {s : ℝ}
    (hx : a.Holds x) (hy : b.Holds y) (hs : Contains t s) (hd : NonzeroB (denomB a b)) :
    (anchorB a b t).Holds (contactAnchor x y s) := by
  have hden : Contains (denomB a b) (2*cross x y) := by
    simpa [denomB] using mulBounds_contains (pointBounds_contains 2) (detB_sound hx hy)
  have hi := Exact.Interval.inv (c := inverseB (denomB a b)) ⟨hd,le_rfl,le_rfl⟩ hden
  have ha := scaleOne_sound (normB_sound hx) hs
  have hb := scaleOne_sound (normB_sound hy) hs
  constructor
  · simpa only [anchorB, contactAnchor, div_eq_mul_inv] using
      mulBounds_contains (subBounds_contains (mulBounds_contains ha hy.2)
        (mulBounds_contains hb hx.2)) hi
  · simpa only [anchorB, contactAnchor, div_eq_mul_inv] using
      mulBounds_contains (subBounds_contains (mulBounds_contains hx.1 hb)
        (mulBounds_contains hy.1 ha)) hi

theorem residualB_sound {a b c : PointBounds} {t : Bounds} {x y z : Point} {s : ℝ}
    (hx : a.Holds x) (hy : b.Holds y) (hz : c.Holds z) (hs : Contains t s) :
    Contains (residualB a b c t) (triResidual x y z s) := by
  have h1 := normB_sound (minusB_sound hx hy)
  have h2 := normB_sound (minusB_sound hx hz)
  have h3 := normB_sound (minusB_sound hy hz)
  have hh := orientB_sound hx hy hz
  simpa only [residualB, triResidual, sqNorm, vsub, sqDist, pow_two, Rat.cast_ofNat] using
    subBounds_contains (mulBounds_contains (mulBounds_contains h1 h2) h3)
      (mulBounds_contains (mulBounds_contains (pointBounds_contains 4) hs)
        (mulBounds_contains hh hh))

def facesPositive (v : ℕ → PointBounds) (a b c : ℕ) : Prop :=
  0 < (orientB (v a) (v b) (v c)).lo
instance (v : ℕ → PointBounds) (a b c : ℕ) : Decidable (facesPositive v a b c) := by
  unfold facesPositive; infer_instance

def validStepB (v : ℕ → PointBounds) : Step → Bool
  | .insert a b c u => decide (facesPositive v a b c ∧ facesPositive v a b u ∧
      facesPositive v b c u ∧ facesPositive v c a u)
  | .flip a b c d => decide (facesPositive v a b c ∧ facesPositive v a c d ∧
      facesPositive v a b d ∧ facesPositive v b c d)
  | .edge _ _ _ _ | .merge _ _ _ _ => false

theorem step_sound {v : ℕ → PointBounds} {x : ℕ → Point}
    (hx : ∀ j, (v j).Holds (x j)) (s : Step) (h : validStepB v s = true) : s.Valid x := by
  have pos (a b c : ℕ) (q : facesPositive v a b c) : 0 < orient (x a) (x b) (x c) :=
    pos_sound (orientB_sound (hx a) (hx b) (hx c)) q
  cases s with
  | insert a b c u =>
    obtain ⟨h1,h2,h3,h4⟩ : facesPositive v a b c ∧ facesPositive v a b u ∧
        facesPositive v b c u ∧ facesPositive v c a u := of_decide_eq_true h
    exact ⟨pos _ _ _ h1,pos _ _ _ h2,pos _ _ _ h3,pos _ _ _ h4⟩
  | flip a b c d =>
    obtain ⟨h1,h2,h3,h4⟩ : facesPositive v a b c ∧ facesPositive v a c d ∧
        facesPositive v a b d ∧ facesPositive v b c d := of_decide_eq_true h
    exact ⟨pos _ _ _ h1,pos _ _ _ h2,pos _ _ _ h3,pos _ _ _ h4⟩
  | edge a b c u => contradiction
  | merge a b c u => contradiction

end DiskCovering.N24.Upper
