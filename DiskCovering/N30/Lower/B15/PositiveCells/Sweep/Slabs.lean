module

public import DiskCovering.N30.Lower.B15.PositiveCells.MissingPin
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open scoped Classical
noncomputable section

/-- Distinct vertices are indexed in strictly increasing height. Every edge
index identifies the two physical endpoints in that order. -/
structure Drawing (ι : Type*) where
  point : ℕ → Point
  heights : StrictMono (fun i => (point i).2)
  lo : ι → ℕ
  hi : ι → ℕ
  ordered : ∀ e,lo e<hi e

variable {ι : Type*} (D : Drawing ι)
namespace Drawing

abbrev y (k : ℕ) := (D.point k).2
abbrev x (k : ℕ) := (D.point k).1
def slope (e : ι) : ℝ := (D.x (D.hi e)-D.x (D.lo e))/(D.y (D.hi e)-D.y (D.lo e))
def atHeight (e : ι) (z : ℝ) : ℝ := D.x (D.lo e)+(z-D.y (D.lo e))*D.slope e
def spans (k : ℕ) (e : ι) : Prop := D.lo e≤k ∧ k<D.hi e

theorem at_lo (e : ι) : D.atHeight e (D.y (D.lo e))=D.x (D.lo e) := by simp [atHeight]

theorem at_hi (e : ι) : D.atHeight e (D.y (D.hi e))=D.x (D.hi e) := by
  have h:=sub_pos.mpr (D.heights (D.ordered e))
  dsimp only [atHeight,slope]
  field_simp [h.ne']; ring

theorem difference (e : ι) (a b : ℝ) : D.atHeight e b-D.atHeight e a=(b-a)*D.slope e := by
  dsimp only [atHeight]; ring

end Drawing

open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing

/-- Distinct edge interiors do not meet. A physical vertex in an edge's
vertical span cannot lie in its interior. Both facts are checked after
merging duplicate geometric edges. -/
structure Embedded : Prop where
  disjoint : ∀ e f : ι, e≠f → ∀ z : ℝ,
    D.y (D.lo e)<z → z<D.y (D.hi e) → D.y (D.lo f)<z → z<D.y (D.hi f) →
    D.atHeight e z≠D.atHeight f z
  no_vertex : ∀ e : ι, ∀ k : ℕ, D.lo e<k → k<D.hi e → D.atHeight e (D.y k)≠D.x k

/-- The same edge dominates the entire closed height interval, including
the two endpoint levels where a corner is allowed. -/
structure Visible (k : ℕ) (e : ι) : Prop where
  active : D.spans k e
  lower : ∀ f : ι, D.spans k f → D.atHeight f (D.y k)≤D.atHeight e (D.y k)
  upper : ∀ f : ι, D.spans k f → D.atHeight f (D.y (k+1))≤D.atHeight e (D.y (k+1))

private theorem side_zero {a b : ℝ} (h : a<b) (f : ℝ → ℝ) (c : Continuous f)
    (hl : 0<f a) (hr : f b<0) : ∃ z,a<z ∧ z<b ∧ f z=0 := by
  obtain ⟨z,⟨h1,h2⟩,hz⟩:=intermediate_value_Icc' h.le c.continuousOn (show (0:ℝ)∈Set.Icc (f b) (f a) from ⟨hr.le,hl.le⟩)
  refine ⟨z,lt_of_le_of_ne h1 ?_,lt_of_le_of_ne h2 ?_,hz⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

theorem visible_exists [Fintype ι] (H : Embedded D) (k : ℕ) (active : ∃ e,D.spans k e) :
    ∃ e,Visible D k e := by
  classical
  let L:=D.y k
  let R:=D.y (k+1)
  let mid:=(L+R)/2
  have hLR : L<R:=D.heights (Nat.lt_succ_self k)
  have hmid : L<mid ∧ mid<R := by dsimp only [mid]; constructor <;> linarith
  let S:=(Finset.univ : Finset ι).filter (D.spans k)
  obtain ⟨a,ha⟩:=active
  obtain ⟨e,he,maximum⟩:=Finset.exists_max_image S (fun f => D.atHeight f mid)
    (show S.Nonempty from ⟨a,by simp [S,ha]⟩)
  have ez : D.spans k e := (Finset.mem_filter.mp he).2
  have bounds {f : ι} (hf : D.spans k f) : D.y (D.lo f) ≤ L ∧ R ≤ D.y (D.hi f) :=
    ⟨D.heights.monotone hf.1,D.heights.monotone hf.2⟩
  have both (f : ι) (hf : D.spans k f) (hne : f≠e) {z : ℝ} (l : L<z) (r : z<R) :
      D.atHeight f z≠D.atHeight e z :=
    H.disjoint f e hne z ((bounds hf).1.trans_lt l) (r.trans_le (bounds hf).2)
      ((bounds ez).1.trans_lt l) (r.trans_le (bounds ez).2)
  have endbounds (f : ι) (hf : D.spans k f) :
      D.atHeight f L ≤ D.atHeight e L ∧ D.atHeight f R ≤ D.atHeight e R := by
    by_cases eqn : f=e
    · subst f; exact ⟨le_rfl,le_rfl⟩
    have hs : D.atHeight f mid<D.atHeight e mid :=
      lt_of_le_of_ne (maximum f (by simp [S,hf])) (both f hf eqn hmid.1 hmid.2)
    constructor
    · by_contra! bad
      obtain ⟨z,hzl,hzr,hz⟩:=side_zero hmid.1 (fun v=> D.atHeight f v-D.atHeight e v)
        (by fun_prop [atHeight]) (sub_pos.mpr bad) (sub_neg.mpr hs)
      exact both f hf eqn hzl (hzr.trans hmid.2) (sub_eq_zero.mp hz)
    · by_contra! bad
      obtain ⟨z,hzl,hzr,hz⟩:=side_zero hmid.2 (fun v=> D.atHeight e v-D.atHeight f v)
        (by fun_prop [atHeight]) (sub_pos.mpr hs) (sub_neg.mpr bad)
      exact both f hf eqn (hmid.1.trans hzl) hzr (sub_eq_zero.mp hz).symm
  exact ⟨e,⟨ez,fun f hf => (endbounds f hf).1,fun f hf => (endbounds f hf).2⟩⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
