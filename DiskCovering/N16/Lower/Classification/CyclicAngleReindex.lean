module

public import DiskCovering.N16.Lower.Classification.TwoCoreAngle
public import DiskCovering.N16.Lower.Classification.Orientation
public import DiskCovering.N16.Lower.Classification.TwoCoreNodes
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame

@[expose] public section

/-! Rotation and reflection of one actual boundary-angle lift. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Reindex a lift of one circle, retaining the endpoint at one full turn. -/
def cyclicTurn (B k i : ℕ) (reverse : Bool) (a : ℕ → ℝ) : ℝ :=
  if reverse then
    if i ≤ k then a k - a (k-i) else a k + 1 - a (B+k-i)
  else
    if k+i ≤ B then a (k+i) - a k else a (k+i-B) + 1 - a k

theorem cyclicTurn_first (B k : ℕ) (reverse : Bool) (a : ℕ → ℝ)
    (hk : k < B) : cyclicTurn B k 0 reverse a = 0 := by
  cases reverse <;> simp [cyclicTurn, show k ≤ B by omega]

theorem cyclicTurn_last (B k : ℕ) (reverse : Bool) (a : ℕ → ℝ)
    (hk : k < B) (h0 : a 0 = 0) (hB : a B = 1) :
    cyclicTurn B k B reverse a = 1 := by
  cases reverse
  · by_cases hk0 : k = 0
    · subst k
      simp [cyclicTurn, h0, hB]
    · simp [cyclicTurn, show ¬ k+B ≤ B by omega,
        show k+B-B = k by omega]
  · simp [cyclicTurn, show ¬ B ≤ k by omega,
      show B+k-B = k by omega]

/-- The old boundary-angle index corresponding to a reindexed anchor. -/
def cyclicTurnIndex (B k i : ℕ) (reverse : Bool) : ℕ :=
  if reverse then (if i ≤ k then k-i else B+k-i)
  else (if k+i < B then k+i else k+i-B)

def cyclicMap (B k : ℕ) (hk : k < B) (reverse : Bool) :
    Geometry.Rod.BoundaryPhase.CyclicMap B := ⟨⟨k, hk⟩, reverse⟩

theorem cyclicTurnIndex_eq (B k i : ℕ) (reverse : Bool)
    (hk : k < B) (hi : i < B) :
    cyclicTurnIndex B k i reverse = (cyclicMap B k hk reverse).index i := by
  cases reverse
  · simp only [cyclicTurnIndex, cyclicMap, Geometry.Rod.BoundaryPhase.CyclicMap.index,
      Bool.false_eq_true, ite_false]
    by_cases h : k + i < B
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h, Nat.mod_eq_sub_mod (by omega : B ≤ k + i),
        Nat.mod_eq_of_lt (by omega : k + i - B < B)]
  · simp only [cyclicTurnIndex, cyclicMap, Geometry.Rod.BoundaryPhase.CyclicMap.index, ite_true]
    by_cases h : i ≤ k
    · rw [ite_eq_left h, show k + B - i = B + (k - i) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : k - i < B)]
    · rw [ite_eq_right h, show k + B - i = B + k - i by omega,
        Nat.mod_eq_of_lt (by omega : B + k - i < B)]

theorem cyclicTurnIndex_forward_mod (B k j : ℕ) (hk : k < B) (hj : j < B) :
    cyclicTurnIndex B k j false = (k+j)%B := by
  simp only [cyclicTurnIndex,Bool.false_eq_true,ite_false]
  by_cases h : k+j < B
  · rw [ite_eq_left h,Nat.mod_eq_of_lt h]
  · have hge : B ≤ k+j := by omega
    have hlt : k+j-B < B := by omega
    rw [ite_eq_right h,Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt]

theorem cyclicTurnIndex_lt (B k i : ℕ) (reverse : Bool) (hk : k < B) (hi : i < B) :
    cyclicTurnIndex B k i reverse < B := by
  rw [cyclicTurnIndex_eq B k i reverse hk hi]
  exact (cyclicMap B k hk reverse).index_lt i

theorem cyclicTurn_eq (B k i : ℕ) (reverse : Bool) (a : ℕ → ℝ)
    (hk : k < B) (hi : i ≤ B) (h0 : a 0 = 0) (hB : a B = 1) :
    cyclicTurn B k i reverse a = (cyclicMap B k hk reverse).turn a i := by
  let frame := cyclicMap B k hk reverse
  by_cases hend : i = B
  · subst i
    rw [cyclicTurn_last B k reverse a hk h0 hB, frame.turn_period, frame.turn_zero, zero_add]
  have hindex := cyclicTurnIndex_eq B k i reverse hk (by omega)
  unfold Geometry.Rod.BoundaryPhase.CyclicMap.turn
  rw [← hindex]
  simp only [cyclicMap]
  cases reverse
  · by_cases h : k + i < B
    · simp [cyclicTurn, cyclicTurnIndex, h, show k + i ≤ B by omega,
        show ¬ B ≤ k + i by omega]
    · by_cases hseam : k + i = B
      · simp [cyclicTurn, cyclicTurnIndex, hseam, h0, hB]; ring
      · simp [cyclicTurn, cyclicTurnIndex, h, show ¬ k + i ≤ B by omega,
          show B ≤ k + i by omega]; ring
  · by_cases h : i ≤ k
    · simp [cyclicTurn, cyclicTurnIndex, h, show ¬ k < i by omega]
    · simp [cyclicTurn, cyclicTurnIndex, h, show k < i by omega]; ring

/-- The shared step theorem preserves every original gap bound. -/
theorem cyclicTurn_gap (B k : ℕ) (reverse : Bool) (a : ℕ → ℝ)
    (hk : k < B) (h0 : a 0 = 0) (hB : a B = 1) (cap : ℝ)
    (hstep : ∀ j < B, 0 < a (j+1)-a j ∧ a (j+1)-a j ≤ cap)
    (i : ℕ) (hi : i < B) :
    0 < cyclicTurn B k (i+1) reverse a - cyclicTurn B k i reverse a ∧
      cyclicTurn B k (i+1) reverse a - cyclicTurn B k i reverse a ≤ cap := by
  let frame := cyclicMap B k hk reverse
  rw [cyclicTurn_eq B k (i+1) reverse a hk (by omega) h0 hB,
    cyclicTurn_eq B k i reverse a hk (by omega) h0 hB,
    frame.turn_step a (by rw [hB, h0, zero_add]) ⟨i, hi⟩]
  exact hstep (frame.gapIndex ⟨i, hi⟩) (frame.gapIndex_lt ⟨i, hi⟩)

/-- A shifted/reversed lift remains ordered in `[0,1]`, with all original
gap bounds and the same closed endpoint. -/
theorem cyclicTurn_ordered (B k : ℕ) (reverse : Bool) (a : ℕ → ℝ)
    (hk : k < B) (h0 : a 0 = 0) (hB : a B = 1) (cap : ℝ)
    (hstep : ∀ j < B, 0 < a (j+1)-a j ∧ a (j+1)-a j ≤ cap) :
    cyclicTurn B k 0 reverse a = 0 ∧ cyclicTurn B k B reverse a = 1 ∧
    (∀ i < B, 0 ≤ cyclicTurn B k i reverse a ∧ cyclicTurn B k i reverse a ≤ 1) ∧
    (∀ i j, i < B → j < B → i ≤ j →
      cyclicTurn B k i reverse a ≤ cyclicTurn B k j reverse a) ∧
    (∀ i < B, cyclicTurn B k (i+1) reverse a - cyclicTurn B k i reverse a ≤ cap) := by
  have hf := cyclicTurn_first B k reverse a hk
  have hl := cyclicTurn_last B k reverse a hk h0 hB
  have hm : StrictMono (fun i : Fin (B+1) => cyclicTurn B k i.val reverse a) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi := (cyclicTurn_gap B k reverse a hk h0 hB cap hstep i.val i.isLt).1
    exact sub_pos.mp hi
  refine ⟨hf, hl, ?_, ?_, ?_⟩
  · intro i hi
    let j : Fin (B+1) := ⟨i, by omega⟩
    have hlo := hm.monotone (Fin.zero_le j)
    have hhi := hm.monotone (Fin.le_last j)
    simpa [j, hf, hl] using And.intro hlo hhi
  · intro i j hi hj hij
    exact hm.monotone (show (⟨i, by omega⟩ : Fin (B+1)) ≤ ⟨j, by omega⟩ from hij)
  · intro i hi
    exact (cyclicTurn_gap B k reverse a hk h0 hB cap hstep i hi).2

private theorem normalizedOrientation_eq_frame (B k : ℕ) (hk : k < B)
    (reverse : Bool) (a : ℕ → ℝ) (p : Point) :
    normalizedOrientation (2 * Real.pi * a k) reverse p =
      (cyclicMap B k hk reverse).frame a p := by
  cases reverse <;> apply Prod.ext <;>
    simp [normalizedOrientation, cyclicMap, Geometry.Rod.BoundaryPhase.CyclicMap.frame,
      Geometry.Basic.UnitReflection.apply, Geometry.UnitDiskVoronoi.boundaryPoint, Geometry.UnitDiskVoronoi.rotatePoint,
      show 2 * Real.pi * (-a k) = -(2 * Real.pi * a k) by ring]; ring

/-- Rod lengths in the reindexed angle chart are the original lengths. -/
theorem cyclicFrame_preserves_length (B k : ℕ) (hk : k < B) (reverse : Bool)
    (a : ℕ → ℝ) (p q : Point) :
    length (vsub (normalizedOrientation (2*Real.pi*a k) reverse p)
      (normalizedOrientation (2*Real.pi*a k) reverse q)) = length (vsub p q) := by
  rw [normalizedOrientation_eq_frame B k hk, normalizedOrientation_eq_frame B k hk]
  exact (cyclicMap B k hk reverse).frame_length a p q

/-- The shared frame sends the selected actual anchor to its reindexed
position on the lifted circle. -/
theorem cyclicTurn_boundaryPoint (B k i : ℕ) (reverse : Bool) (a : ℕ → ℝ)
    (hk : k < B) (hi : i < B) (h0 : a 0 = 0) (hB : a B = 1) :
    normalizedOrientation (2*Real.pi*a k) reverse
        (boundaryPoint (a (cyclicTurnIndex B k i reverse))) =
      boundaryPoint (cyclicTurn B k i reverse a) := by
  rw [normalizedOrientation_eq_frame B k hk,
    cyclicTurnIndex_eq B k i reverse hk hi, cyclicTurn_eq B k i reverse a hk (by omega) h0 hB]
  exact (cyclicMap B k hk reverse).frame_point a i

/-- This is the original input's boundary lift, extended by zero only
outside the actual index range. -/
def twoCoreBoundaryTurn (ρ : ℝ) (s : TwoCoreInput ρ) (i : ℕ) : ℝ :=
  if hi : i ≤ s.B then twoCoreAnchorTurn ρ s ⟨i, by omega⟩ else 0

theorem twoCoreBoundaryTurn_first (ρ : ℝ) (s : TwoCoreInput ρ) :
    twoCoreBoundaryTurn ρ s 0 = 0 := by
  simp [twoCoreBoundaryTurn, twoCoreAnchorTurn, s.boundary.first]

theorem twoCoreBoundaryTurn_last (ρ : ℝ) (s : TwoCoreInput ρ) :
    twoCoreBoundaryTurn ρ s s.B = 1 := by
  simp [twoCoreBoundaryTurn, twoCoreAnchorTurn, s.boundary.last,
    show 2*Real.pi ≠ 0 by positivity]

theorem twoCoreBoundaryTurn_gap (ρ : ℝ) (s : TwoCoreInput ρ) (i : ℕ) (hi : i < s.B) :
    0 < twoCoreBoundaryTurn ρ s (i+1)-twoCoreBoundaryTurn ρ s i ∧
      twoCoreBoundaryTurn ρ s (i+1)-twoCoreBoundaryTurn ρ s i ≤ 9974/100000 := by
  let j : Fin s.B := ⟨i,hi⟩
  have he : twoCoreBoundaryTurn ρ s (i+1)-twoCoreBoundaryTurn ρ s i =
      twoCoreArc ρ s j := by
    simp only [twoCoreBoundaryTurn, dite_eq_left (show i+1 ≤ s.B by omega),
      dite_eq_left (show i ≤ s.B by omega)]
    exact (twoCoreArc_eq_turn_gap ρ s j).symm
  rw [he]
  constructor
  · exact div_pos (s.boundary.gap_pos j) (by positivity)
  · exact (twoCoreArc_bounds ρ s j).2

/-- Every rotation and either orientation has a single lift whose zero,
ordered anchors, final full turn, and gap cap come from the actual input. -/
theorem twoCore_cyclicTurn_ordered (ρ : ℝ) (s : TwoCoreInput ρ)
    (k : ℕ) (hk : k < s.B) (reverse : Bool) :
    let u := fun i => cyclicTurn s.B k i reverse (twoCoreBoundaryTurn ρ s)
    u 0 = 0 ∧ u s.B = 1 ∧
    (∀ i < s.B, 0 ≤ u i ∧ u i ≤ 1) ∧
    (∀ i j, i < s.B → j < s.B → i ≤ j → u i ≤ u j) ∧
    (∀ i < s.B, u (i+1)-u i ≤ 9974/100000) := by
  exact cyclicTurn_ordered s.B k reverse (twoCoreBoundaryTurn ρ s) hk
    (twoCoreBoundaryTurn_first ρ s) (twoCoreBoundaryTurn_last ρ s) _
    (twoCoreBoundaryTurn_gap ρ s)

/-- Slot zero of the auxiliary layout is the right endpoint of owner zero;
an angle index of zero is therefore the last auxiliary anchor. -/
def twoCoreTurnAnchorIndex (B q : ℕ) : ℕ := if q = 0 then B-1 else q-1

theorem twoCore_turnAnchor (ρ : ℝ) (s : TwoCoreInput ρ) (q : ℕ) (hq : q < s.B) :
    twoCoreNode ρ s (twoCoreTurnAnchorIndex s.B q) =
      boundaryPoint (twoCoreBoundaryTurn ρ s q) := by
  have hB : 0 < s.B := by rcases s.counts with h | h <;> omega
  let j : Fin s.B := ⟨twoCoreTurnAnchorIndex s.B q, by
    dsimp [twoCoreTurnAnchorIndex]; split_ifs <;> omega⟩
  have hn := twoCoreNode_anchor ρ s j
  change twoCoreNode ρ s (twoCoreTurnAnchorIndex s.B q) = _ at hn
  rw [hn]
  by_cases hq0 : q = 0
  · subst q
    have he : (⟨j.val+1, by omega⟩ : Fin (s.B+1)) = ⟨s.B, by omega⟩ := by
      apply Fin.ext
      simp [j, twoCoreTurnAnchorIndex]
      omega
    rw [he, s.boundary.last, twoCoreBoundaryTurn_first]
    simp [circlePoint, boundaryPoint, Geometry.UnitDiskVoronoi.boundaryPoint]
  · have he : (⟨j.val+1, by omega⟩ : Fin (s.B+1)) = ⟨q, by omega⟩ := by
      apply Fin.ext
      simp [j, twoCoreTurnAnchorIndex, hq0]
      omega
    rw [he]
    simp [twoCoreBoundaryTurn, show q ≤ s.B by omega, twoCoreAnchorTurn,
      boundaryPoint_radian]

/-- The very same reindexed nodes supply the physical points for the ordered
lift; a caller only has to bind its finite fan numbering to these slots. -/
theorem twoCore_cyclic_anchor (ρ : ℝ) (s : TwoCoreInput ρ)
    (k i : ℕ) (hk : k < s.B) (hi : i < s.B) (reverse : Bool) :
    let a := twoCoreBoundaryTurn ρ s
    let q := cyclicTurnIndex s.B k i reverse
    normalizedOrientation (2*Real.pi*a k) reverse
      (twoCoreNode ρ s (twoCoreTurnAnchorIndex s.B q)) =
        boundaryPoint (cyclicTurn s.B k i reverse a) := by
  let q := cyclicTurnIndex s.B k i reverse
  have hq : q < s.B := cyclicTurnIndex_lt s.B k i reverse hk hi
  change normalizedOrientation (2*Real.pi*(twoCoreBoundaryTurn ρ s k)) reverse
      (twoCoreNode ρ s (twoCoreTurnAnchorIndex s.B q)) =
    boundaryPoint (cyclicTurn s.B k i reverse (twoCoreBoundaryTurn ρ s))
  rw [twoCore_turnAnchor ρ s q hq]
  exact cyclicTurn_boundaryPoint s.B k i reverse (twoCoreBoundaryTurn ρ s) hk hi
    (twoCoreBoundaryTurn_first ρ s) (twoCoreBoundaryTurn_last ρ s)

end
end DiskCovering.N16.Lower.Classification
