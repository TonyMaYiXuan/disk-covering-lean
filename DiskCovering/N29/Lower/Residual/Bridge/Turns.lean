module

public import DiskCovering.N29.Lower.Residual.Bridge.Leaf
meta import DiskCovering.N29.Lower.Residual.Bridge.Leaf

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r}

def steps {b : ℕ} (i j : Fin b) := (j.val+b-i.val)%b
def liftDiff {b : ℕ} (t : TurnBox b) (i j : Fin b) : ℝ :=
  (t j.castSucc).val - (t i.castSucc).val + (if j.val < i.val then 1 else 0)

/-- Index i uses the original start of owner i. In the source numbering of
handovers from j to j+1 this is the anchor just before owner i. -/
def reaches (D : PhysicalDiagram d mark r) (x : Fin n) (i : Fin (positiveOwners d).card) :=
  D.owner i∈neighbors D.labels.1 x ∨
    ∃ k,cycleNext k=i ∧ D.owner k∈neighbors D.labels.1 x

def turnLimit (wide : Bool) : ℚ := if wide then 346987971/1000000000 else 231569790/1000000000
def rodCount (wide : Bool) : ℕ := if wide then 8 else 6

theorem trigMargin (b : Bool) : (rodCount b:ℝ)*(Root.cap:ℝ)<2*Real.sin (Real.pi*(turnLimit b:ℝ)) := by
  have h (b : Bool) : 2*Real.pi*((turnLimit b/2:ℚ):ℝ)=Real.pi*(turnLimit b:ℝ) := by push_cast; ring
  cases b
  · have s := (Exact.Interval.RationalTrig.sinTurnBounds_sound (turnLimit false/2) (3*Root.cap+1/10000000000) 1 (by native_decide)).1
    rw [h] at s
    change (6:ℝ)*(Root.cap:ℝ)<_
    push_cast at s; linarith
  · have s := (Exact.Interval.RationalTrig.sinTurnBounds_sound (turnLimit true/2) (4*Root.cap+1/10000000000) 1 (by native_decide)).1
    rw [h] at s
    change (8:ℝ)*(Root.cap:ℝ)<_
    push_cast at s; linarith

theorem anchor_near (D : PhysicalDiagram d mark r) (hc : covers n d r)
    {x : Fin n} {i : Fin (positiveOwners d).card} (hit : reaches D x i) :
    length (vsub (arcStart D.turns i) (d x))≤3*r := by
  have h := D.arcs.closed_arcs
  obtain ⟨j,hj,near⟩ : ∃ j,D.owner j∈neighbors D.labels.1 x ∧
      length (vsub (arcStart D.turns i) (d (D.owner j)))≤r := by
    rcases hit with a | ⟨k,eq,a⟩
    · refine ⟨i,a,length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc (h.cell_at i ?_))⟩
      exact ⟨le_rfl,h.2.1 i⟩
    · refine ⟨k,a,?_⟩
      rw [←eq,←h.switch_next]
      exact length_le_radius_of_sqDist_le hc.1 (h.switch_incidence hc k).2.2
  have rail := edge_length D hc hj
  have path := length_vsub_triangle (arcStart D.turns i) (d (D.owner j)) (d x)
  rw [length_vsub_swap (d (D.owner j)) (d x)] at path
  linarith only [path,near,rail]

theorem lifted_step_bound {b : ℕ} {o : Fin b→Fin n} {t : TurnBox b}
    (H : StrictArcFamily o d t) (i j : Fin b) : liftDiff t i j≤(steps i j : ℝ)*(arcTurnCap:ℝ) := by
  let u := fun k : ℕ => (t ⟨min k b,by omega⟩).val
  have close : u b=u 0+1 := by simpa [u, Fin.last] using H.closed_arcs.1
  have gap (k : ℕ) (hk : k<b) : u (k+1)-u k≤(arcTurnCap:ℝ) := by
    simpa [u,arcGap,Nat.min_eq_left (by omega : k+1≤b),Nat.min_eq_left hk.le] using
      (H.gap_capped ⟨k,hk⟩).le
  have h := Geometry.FiniteComplex.FiniteRodArc.lift_forward_upper u b (arcTurnCap:ℝ) (by have := i.isLt; omega) close gap
    i.val j.val i.isLt j.isLt
  have atFin (k : Fin b) : u k.val = (t k.castSucc).val := by
    unfold u
    have index : (⟨min k.val b, by omega⟩ : Fin (b+1)) = k.castSucc :=
      Fin.ext (Nat.min_eq_left k.isLt.le)
    rw [index]
  rw [atFin j, atFin i] at h
  exact h

/-- A signed short-arc bound for two actual original handovers joined
by any certified path of the specified length. -/
theorem lifted_short_of_rod (D : PhysicalDiagram d mark r) (hU : r≤(Root.cap:ℝ))
    (k : ℕ) (c : ℚ) (C0 : 0≤(c:ℝ)) (C2 : (c:ℝ)≤1/2)
    {i j : Fin (positiveOwners d).card}
    (branch : (steps i j : ℝ)*(arcTurnCap:ℝ)<1-(c:ℝ))
    (dist : length (vsub (arcStart D.turns i) (arcStart D.turns j))≤(k:ℝ)*r)
    (margin : (k:ℝ)*(Root.cap:ℝ)<2*Real.sin (Real.pi*(c:ℝ))) : liftDiff D.turns i j<(c:ℝ) := by
  let t := D.turns
  let a := (t i.castSucc).val
  let b := (t j.castSucc).val + (if j.val < i.val then 1 else 0)
  have same : boundaryPoint b=arcStart t j := by
    by_cases h : j.val < i.val <;> simp [b,h,arcStart,boundaryPoint_period_one]
  have rod : length (vsub (boundaryPoint a) (boundaryPoint b))≤(k:ℝ)*r := by
    rw [same]; exact dist
  have rep : liftDiff t i j=b-a := by dsimp [a,b,liftDiff]; ring
  have h0 : 0≤b-a := by
    by_cases h : j.val < i.val
    · have first := D.arcs.turns_strict.monotone (show (0:Fin ((positiveOwners d).card+1))≤j.castSucc from Fin.zero_le _)
      have last := D.arcs.turns_strict.monotone (Fin.le_last i.castSucc)
      have close := D.arcs.closed_arcs.1
      dsimp [a,b,t]; rw [ite_eq_left h]; linarith only [first,last,close]
    · have H := D.arcs.turns_strict.monotone (show i.castSucc≤j.castSucc by change i.val≤j.val; omega)
      dsimp [a,b,t]; rw [ite_eq_right h]; linarith only [H]
  have lower := (lifted_step_bound D.arcs i j).trans_lt branch
  change liftDiff t i j<_ at lower ⊢
  rw [rep] at lower ⊢
  exact Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length _ _ _ r a b C0 C2 hU h0 (by linarith) lower rod margin

/-- The signed difference inequality consumed by the six- and eight-rod
window test. Both endpoints are real original handovers. A single shared
x supplies six rods. A true neighbor y of x supplies the eight-rod case. -/
theorem physical_short_turn (D : PhysicalDiagram d mark r) (hc : covers n d r) (hU : r≤(Root.cap:ℝ))
    (wide : Bool) {x y : Fin n} (edge : if wide then y∈neighbors D.labels.1 x else x=y)
    {i j : Fin (positiveOwners d).card} (hi : reaches D x i) (hj : reaches D y j)
    (branch : (steps i j : ℝ)*(arcTurnCap:ℝ)<1-(turnLimit wide:ℝ)) :
    liftDiff D.turns i j<(turnLimit wide:ℝ) := by
  apply lifted_short_of_rod D hU (rodCount wide) (turnLimit wide)
    (by cases wide <;> norm_num [turnLimit]) (by cases wide <;> norm_num [turnLimit]) branch _ (trigMargin wide)
  let t := D.turns
  have A := anchor_near D hc hi
  have B := anchor_near D hc hj
  have path := length_vsub_triangle (arcStart t i) (d x) (arcStart t j)
  have mid := length_vsub_triangle (d x) (d y) (arcStart t j)
  rw [length_vsub_swap (d y) (arcStart t j)] at mid
  cases wide
  · change x=y at edge; subst y
    rw [length_vsub_swap (d x) (arcStart t j)] at path
    change _≤(6:ℝ)*r; linarith only [A,B,path]
  · have e := edge_length D hc (show y∈neighbors D.labels.1 x from edge)
    change _≤(8:ℝ)*r; linarith only [A,B,path,mid,e]

private theorem spanTable : ∀ b : Bool,∀ i j : Fin 17,
    (if b then 8≤steps i j ∧ steps i j≤9 else 7≤steps i j ∧ steps i j≤10) →
    i≠j ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit b ∧
      (steps j i:ℚ)*arcTurnCap<1-turnLimit b := by native_decide

/-- A physical label seen by two switches cannot span 7 to 10 gaps.
Two adjacent physical labels cannot span 8 or 9. This excludes the
whole range regardless of ear count and shell/leaf topology. -/
theorem forbidden_span (D : PhysicalDiagram d mark r) (hc : covers n d r) (hU : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (wide : Bool) {x y : Fin n}
    (edge : if wide then y∈neighbors D.labels.1 x else x=y)
    {i j : Fin (positiveOwners d).card} (hi : reaches D x i) (hj : reaches D y j) :
    ¬(if wide then 8≤steps i j ∧ steps i j≤9 else 7≤steps i j ∧ steps i j≤10) := by
  intro bad
  have H {b : ℕ} (h : b=17) (i j : Fin b) :
      (if wide then 8≤steps i j ∧ steps i j≤9 else 7≤steps i j ∧ steps i j≤10) →
      i≠j ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit wide ∧ (steps j i:ℚ)*arcTurnCap<1-turnLimit wide := by
    subst b; exact spanTable wide i j
  obtain ⟨ne,fwd,back⟩ := H hb i j bad
  have cap := physical_short_turn D hc hU wide edge hi hj (by exact_mod_cast fwd)
  have ret := lifted_step_bound D.arcs j i
  have small : (steps j i:ℝ)*(arcTurnCap:ℝ)<1-(turnLimit wide:ℝ) := by exact_mod_cast back
  have sum : liftDiff D.turns i j+liftDiff D.turns j i=1 := by
    have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
    rcases lt_or_gt_of_ne diff with h|h <;> simp [liftDiff,h,not_lt_of_gt h] <;> ring
  linarith only [cap,ret,small,sum]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
