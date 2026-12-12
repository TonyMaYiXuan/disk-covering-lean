module

public import DiskCovering.N27.Lower.Residual.CorrectedLeaf

@[expose] public section

/-! Complete closed projection trees inside one actual phase source.
Each leaf receives the box determined by ALL of its ancestors. Splits
retain the equality hyperplane in both children, and a fixed network key
prevents leaf certificates from changing the physical source geometry. -/
namespace DiskCovering.N27.Lower.Residual.ProjectionCover
open DiskCovering.N27.Lower.Residual.PhaseLeaf

abbrev Box (q : ℕ) := Fin q → Exact.Interval.Bounds

noncomputable def Domain {n q : ℕ} (V : Fin q → QVec n) (box : Box q) (x : RVec n) : Prop :=
  ∀ j, Exact.Interval.Contains (box j) (dotR (V j) x)

def leftBox {q : ℕ} (box : Box q) (j : Fin q) (cut : ℚ) : Box q :=
  Function.update box j ⟨(box j).lo, cut⟩

def rightBox {q : ℕ} (box : Box q) (j : Fin q) (cut : ℚ) : Box q :=
  Function.update box j ⟨cut, (box j).hi⟩

theorem domain_left {n q : ℕ} (V : Fin q → QVec n) (box : Box q)
    (j : Fin q) (cut : ℚ) (x : RVec n)
    (hbox : Domain V box x) (h : dotR (V j) x ≤ (cut : ℝ)) :
    Domain V (leftBox box j cut) x := by
  intro k
  by_cases hk : k = j
  · subst k
    simpa only [leftBox, Function.update_self, Exact.Interval.Contains] using ⟨(hbox j).1, h⟩
  · simpa [leftBox, hk] using hbox k

theorem domain_right {n q : ℕ} (V : Fin q → QVec n) (box : Box q)
    (j : Fin q) (cut : ℚ) (x : RVec n)
    (hbox : Domain V box x) (h : (cut : ℝ) ≤ dotR (V j) x) :
    Domain V (rightBox box j cut) x := by
  intro k
  by_cases hk : k = j
  · subst k
    simpa only [rightBox, Function.update_self, Exact.Interval.Contains] using ⟨h, (hbox j).2⟩
  · simpa [rightBox, hk] using hbox k

inductive Tree (q : ℕ) (Source : Type*) where
  | leaf (source : Source)
  | split (coordinate : Fin q) (cut : ℚ) (left right : Tree q Source)

namespace Tree

/-- The leaf checker is supplied the actual closed descendant box. -/
def check {q : ℕ} {Source Network : Type*} [DecidableEq Network]
    (base : Network) (networkOf : Source → Network) (leafCheck : Box q → Source → Bool) :
    Box q → Tree q Source → Bool
  | box, .leaf s => decide (networkOf s = base) && leafCheck box s
  | box, .split j cut l r =>
    decide ((box j).lo ≤ cut ∧ cut ≤ (box j).hi) &&
      check base networkOf leafCheck (leftBox box j cut) l &&
      check base networkOf leafCheck (rightBox box j cut) r

/-- Leaf soundness may be either a checked strict tangent lower bound or
an exact Farkas contradiction. The same geometric predicate P is carried
unchanged throughout this induction. -/
theorem check_sound {n q : ℕ} {Source Network : Type*} [DecidableEq Network]
    (V : Fin q → QVec n) (base : Network) (networkOf : Source → Network)
    (leafCheck : Box q → Source → Bool) (P : RVec n → Prop)
    (leafSound : ∀ box s, networkOf s = base → leafCheck box s = true →
      ∀ x, Domain V box x → P x → False) :
    ∀ tree box x, check base networkOf leafCheck box tree = true →
      Domain V box x → P x → False := by
  intro tree
  induction tree with
  | leaf s =>
    intro box x h hd hp
    have hc : networkOf s = base ∧ leafCheck box s = true := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
    exact leafSound box s hc.1 hc.2 x hd hp
  | split j cut l r ihl ihr =>
    intro box x h hd hp
    have hc : ((box j).lo ≤ cut ∧ cut ≤ (box j).hi) ∧
        check base networkOf leafCheck (leftBox box j cut) l = true ∧
        check base networkOf leafCheck (rightBox box j cut) r = true := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
    by_cases hcut : dotR (V j) x ≤ (cut : ℝ)
    · exact ihl (leftBox box j cut) x hc.2.1 (domain_left V box j cut x hd hcut) hp
    · have hcut' : (cut : ℝ) ≤ dotR (V j) x := (lt_of_not_ge hcut).le
      exact ihr (rightBox box j cut) x hc.2.2 (domain_right V box j cut x hd hcut') hp

end Tree

end DiskCovering.N27.Lower.Residual.ProjectionCover
