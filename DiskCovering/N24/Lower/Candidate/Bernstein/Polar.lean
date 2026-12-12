module

public import DiskCovering.N24.Lower.Candidate.Bernstein.ModeAngles
public import DiskCovering.N24.Lower.Candidate.Bernstein.SymmetricIndices
public import DiskCovering.Energy.Simplex.QuinticSimplex
meta import DiskCovering.N24.Lower.Candidate.Bernstein.ModeAngles
meta import DiskCovering.N24.Lower.Candidate.Bernstein.SymmetricIndices

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)
open Exact.Interval DiskCovering.Energy.Simplex.QuinticSimplex
open scoped BigOperators

abbrev Pattern := Fin 5 → Fin 3

def signed (i : Fin 3) : Int := (i.val : Int)-1
def pattern (p : Phase) (v : Index) (j : Fin 5) : Fin 3 :=
  if p.positive.testBit (v j).val then 2 else if p.negative.testBit (v j).val then 0 else 1

def patternCount (u : Pattern) (a : Fin 3) : Nat := ((List.ofFn u).filter (· == a)).length

def patternTrig (r : Nat) (u : Pattern) : Int × Int :=
  source.trig.getD (36*r+6*patternCount u 2+patternCount u 0) (0,0)

private theorem compatible_checked : hModes.all (fun m =>
  decide (∀ j : Anchor, ¬(m.phase.positive.testBit j.val=true ∧ m.phase.negative.testBit j.val=true)))=true := by
  native_decide

private theorem counts (p : Phase) (v : Index)
    (hd : ∀ j : Anchor, ¬(p.positive.testBit j.val=true ∧ p.negative.testBit j.val=true)) :
    patternCount (pattern p v) 2=multiplicity v p.positive ∧
    patternCount (pattern p v) 0=multiplicity v p.negative := by
  simp only [patternCount,multiplicity,List.ofFn_eq_map,List.filter_map,List.length_map]
  constructor <;> congr 2 <;> funext j
  all_goals
    have h := hd (v j)
    cases e : p.positive.testBit (v j).val <;> cases f : p.negative.testBit (v j).val <;>
      simp_all [pattern]

theorem pattern_eval {m : HessianMode} (hm : m∈hModes) (v : Index) :
    patternTrig m.phase.amplitude (pattern m.phase v) = trigAt source v m.phase := by
  have hd := of_decide_eq_true (List.all_eq_true.mp compatible_checked m hm)
  obtain ⟨a,b⟩ := counts m.phase v hd
  simp [patternTrig,trigAt,a,b,mul_comm]

def widthBox (r : Nat) : Bounds :=
  scaleBounds (subBounds (pointBounds (15*247831/500000)) (scaleBounds Exact.Interval.HighPrecisionTrig.piBounds 2)) ((r:ℚ)/2)

theorem width_sound (p : Phase) : Contains (widthBox p.amplitude) (halfWidth p) := by
  have z := scaleBounds_contains (subBounds_contains (pointBounds_contains (15*247831/500000))
    (scaleBounds_contains Exact.Interval.HighPrecisionTrig.piBounds_contains 2)) ((p.amplitude:ℚ)/2)
  convert z using 1
  all_goals first | rfl | (unfold halfWidth DiskCovering.N24.Lower.Candidate.GapChart.deficit DiskCovering.N24.Lower.Candidate.GapChart.cap; push_cast; ring)

def e1 (a b c d e : Int) := a+b+c+d+e
def e2 (a b c d e : Int) := a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e
def e3 (a b c d e : Int) := a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e
def e4 (a b c d e : Int) := a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e
def e5 (a b c d e : Int) := a*b*c*d*e

def sym (u : Pattern) (f : Int → Int → Int → Int → Int → Int) : Int :=
  f (signed (u 0)) (signed (u 1)) (signed (u 2)) (signed (u 3)) (signed (u 4))

noncomputable def cosPolar (R : ℝ) (u : Pattern) : ℝ := 1-(sym u e2:ℝ)*R^2/20+(sym u e4:ℝ)*R^4/120
noncomputable def sinPolar (R : ℝ) (u : Pattern) : ℝ := (sym u e1:ℝ)*R/5-(sym u e3:ℝ)*R^3/60+(sym u e5:ℝ)*R^5/120

def cosBox (p : Bounds) (u : Pattern) : Bounds :=
  addBounds (subBounds (pointBounds 1) (scaleBounds (nonnegativePowBounds p 2) ((sym u e2:ℚ)/20)))
    (scaleBounds (nonnegativePowBounds p 4) ((sym u e4:ℚ)/120))

def sinBox (p : Bounds) (u : Pattern) : Bounds :=
  addBounds (subBounds (scaleBounds p ((sym u e1:ℚ)/5))
      (scaleBounds (nonnegativePowBounds p 3) ((sym u e3:ℚ)/60)))
    (scaleBounds (nonnegativePowBounds p 5) ((sym u e5:ℚ)/120))

private theorem polar_boxes {p : Bounds} {R : ℝ} (h : Contains p R) (hp : 0≤p.lo) (u : Pattern) :
    Contains (cosBox p u) (cosPolar R u) ∧ Contains (sinBox p u) (sinPolar R u) := by
  have hc := addBounds_contains (subBounds_contains (pointBounds_contains 1)
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 2) ((sym u e2:ℚ)/20)))
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 4) ((sym u e4:ℚ)/120))
  have hs := addBounds_contains (subBounds_contains (scaleBounds_contains h ((sym u e1:ℚ)/5))
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 3) ((sym u e3:ℚ)/60)))
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 5) ((sym u e5:ℚ)/120))
  refine ⟨?_,?_⟩
  · convert hc using 1
    all_goals first | rfl | (push_cast [cosPolar]; ring)
  · convert hs using 1
    all_goals first | rfl | (push_cast [sinPolar]; ring)

def closeBox (b : Bounds) (n : Int) : Prop :=
  (n:ℚ)/10^8-1/10^8 ≤ b.lo ∧ b.hi ≤ (n:ℚ)/10^8+1/10^8 ∧ -2 ≤ b.lo ∧ b.hi ≤ 2
instance (b : Bounds) (n : Int) : Decidable (closeBox b n) := by unfold closeBox; infer_instance

theorem table_checked : ∀ r : Fin 3, ∀ u : Pattern,
    0≤(widthBox r.val).lo ∧ closeBox (cosBox (widthBox r.val) u) (patternTrig r.val u).1 ∧
      closeBox (sinBox (widthBox r.val) u) (patternTrig r.val u).2 := by native_decide

private theorem close_sound {x : ℝ} {b : Bounds} {n : Int} (h : Contains b x) (c : closeBox b n) :
    |(n:ℝ)/10^8-x|≤1/10^8 ∧ |x|≤2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := c
  have e₁ : (((n:ℚ)/10^8-1/10^8 : ℚ) : ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast h₁
  have e₂ : (b.hi:ℝ) ≤ (((n:ℚ)/10^8+1/10^8 : ℚ) : ℝ) := by exact_mod_cast h₂
  push_cast at e₁ e₂
  have e₃ : (-2:ℝ)≤b.lo := by exact_mod_cast h₃
  have e₄ : (b.hi:ℝ)≤2 := by exact_mod_cast h₄
  exact ⟨abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩,
    abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩⟩

theorem trig_error (m : HessianMode) (hm : m∈hModes) (v : Index) :
    let R := halfWidth m.phase
    let u := pattern m.phase v
    let T := trigAt source v m.phase
    (|(T.1:ℝ)/10^8-cosPolar R u|≤1/10^8 ∧ |cosPolar R u|≤2) ∧
    (|(T.2:ℝ)/10^8-sinPolar R u|≤1/10^8 ∧ |sinPolar R u|≤2) := by
  have hr := (correct_of_mem hm).2.2.1
  let u := pattern m.phase v
  have hp := table_checked ⟨m.phase.amplitude,by omega⟩ u
  obtain ⟨hc,hs⟩ := polar_boxes (width_sound m.phase) hp.1 u
  dsimp only
  rw [←pattern_eval hm v]
  exact ⟨close_sound hc hp.2.1,close_sound hs hp.2.2⟩

noncomputable section

theorem polar_identity (p : Phase) (a c : ℝ) (i j k l n : Anchor) :
    polar5 (offset p) (a*Real.cos c) (-a*Real.sin c) (-a*Real.cos c/2)
      (a*Real.sin c/6) (a*Real.cos c/24) (-a*Real.sin c/120) i j k l n =
    (a*Real.cos c)*cosPolar (halfWidth p) (pattern p (tuple i j k l n))+
    (-a*Real.sin c)*sinPolar (halfWidth p) (pattern p (tuple i j k l n)) := by
  have eq (v : Index) (j : Fin 5) : signed (pattern p v j)=signAt p (v j) := by
    unfold signed pattern signAt
    split_ifs <;> rfl
  simp only [polar5,offset,cosPolar,sinPolar,sym,eq,e1,e2,e3,e4,e5]
  push_cast
  change _ = (a*Real.cos c) * _ + (-a*Real.sin c) * _
  dsimp [tuple]
  ring

end
end DiskCovering.N24.Lower.Candidate.Bernstein
