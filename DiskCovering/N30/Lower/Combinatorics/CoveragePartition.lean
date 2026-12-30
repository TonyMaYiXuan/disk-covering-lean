module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.DeepGraphClassification
public import DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
import Mathlib.Tactic

@[expose] public section

/-!
Finite multi-axis domain partition, exact box-union and complement-peel
checkers, complete `192`-cell legal parameter classification, and master
coverage assembly for the `30`-disk residual lower bound.

Key components:
1. **Exact Multi-Axis Box Algebra**: closed integer intervals (`IntInterval`),
   arbitrary-dimension coordinate boxes (`CoordBox`), two-value boundary
   zero-fan regime sets (`RegimeSet`), and 13-axis parameter boxes
   (`DomainBox`) over `(m, B, K, d, e1, e2, a, c1, c2, gCore, gTip, f, regime)`,
   with computable `checkBoxUnionCovers` / `checkBoxUnionExact` and
   soundness proofs (`checkBoxUnionCovers_sound`, `checkBoxUnionExact_sound`).
2. **Discrete Complement-Peel & Sub-Domain Partition Checkers**:
   computable `checkPeelPartition`, `checkExactDisjointPeel`,
   `checkDiscretePartitionUnion`, symmetric `d = 2` bucket coverage
   (`checkD2BucketSymCover`, `checkD2CanonicalPartition`), `d = 3` coordinate
   `g_bounds` box coverage (`checkD3GBoundsCover`), and direct zero-fan
   immunity (`zeroFanCount_le_one_of_budget`) on any strict cover `D`.
3. **Exact `192`-Cell Legal Parameter Partition**:
   concrete enumeration of all `192` cells (`7` impossible center/deep bounds,
   `10` active boundary/single-deep/frontend cells, and `175` pairwise-disjoint
   multi-deep cells for `m = 30, d ≥ 2`), proving `legal_params_covered_by_regimes`
   unconditionally from `VoronoiGraphExtraction.extractK1GraphParams_valid` and
   `VoronoiGraphExtraction.structural_regime_partition`.
4. **Master Coverage Dispatch Interface**:
   computable `checkDomainPartitionComplete` and `no_strict_cover_of_certified_cells`,
   reducing `NoStrictCover 30 radius` directly to a kernel-checked certificate
   partition with automatic discharge of all `21` candidate-topology leaves.
-/

namespace DiskCovering.N30.Lower.Combinatorics.CoveragePartition

open DiskCovering.N30.Root (radius)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (K1GraphParams ValidK1Params)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites actualDelaunayFaces siteDegree fanDegree maxFanDegree
   zeroFanSites zeroFanCount fanDegree_le_maxFanDegree fanDegree_sum_add_ooo_eq_B
   singleEarCount quadCapCount attachedLeafCount singlePocketSites
   singlePocketCount doublePocketCount extractK1GraphParams
   extractK1GraphParams_valid ResidualStructuralRegime
   RegimeM29 RegimeD1Clean RegimeD1Nonclean RegimeD2 RegimeD3 RegimeD4 RegimeDGe5
   InStructuralRegime classifyRegime classifyRegime_sound
   structural_regime_partition no_strict_cover_of_structural_regimes
   extracted_core_invariants)
open scoped BigOperators

/-! ### Section 1: Exact Multi-Axis Integer & Regime Box Algebra -/

/-- Closed integer interval `[lo, hi]` (empty whenever `hi < lo`). -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Singleton integer interval `[v, v]`. -/
def IntInterval.point (v : Int) : IntInterval := ⟨v, v⟩

/-- Emptiness predicate for an integer interval. -/
def IntInterval.isEmpty (a : IntInterval) : Bool := decide (a.hi < a.lo)

/-- Computable integer interval membership. -/
def IntInterval.mem (a : IntInterval) (x : Int) : Bool :=
  decide (a.lo ≤ x) && decide (x ≤ a.hi)

/-- Cardinality of a closed integer interval. -/
def IntInterval.size (a : IntInterval) : Nat :=
  if a.hi < a.lo then 0 else (a.hi - a.lo + 1).toNat

/-- Exact intersection of two closed integer intervals. -/
def IntInterval.inter (a b : IntInterval) : Option IntInterval :=
  let lo := max a.lo b.lo
  let hi := min a.hi b.hi
  if lo ≤ hi then some ⟨lo, hi⟩ else none

/-- Exact disjoint set difference `a \ b` as `0`, `1`, or `2` integer intervals. -/
def IntInterval.diff (a b : IntInterval) : List IntInterval :=
  if a.hi < a.lo then []
  else if b.hi < b.lo || b.hi < a.lo || a.hi < b.lo then [a]
  else
    let left := if a.lo < b.lo then [⟨a.lo, b.lo - 1⟩] else []
    let right := if b.hi < a.hi then [⟨b.hi + 1, a.hi⟩] else []
    left ++ right

theorem IntInterval.mem_iff (a : IntInterval) (x : Int) :
    a.mem x = true ↔ a.lo ≤ x ∧ x ≤ a.hi := by
  simp [IntInterval.mem]

theorem IntInterval.mem_eq_false_of_isEmpty {a : IntInterval} (h : a.isEmpty = true) (x : Int) :
    a.mem x = false := by
  simp only [IntInterval.isEmpty, decide_eq_true_eq] at h
  simp only [IntInterval.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem IntInterval.isEmpty_eq_false_of_mem {a : IntInterval} {x : Int} (h : a.mem x = true) :
    a.isEmpty = false := by
  rw [IntInterval.mem_iff] at h
  simp only [IntInterval.isEmpty, decide_eq_false_iff_not]
  omega

theorem IntInterval.mem_inter_some {a b c : IntInterval}
    (h : a.inter b = some c) (x : Int) :
    c.mem x = true ↔ a.mem x = true ∧ b.mem x = true := by
  dsimp only [IntInterval.inter] at h
  split_ifs at h with hle
  cases h
  simp only [IntInterval.mem_iff]
  omega

theorem IntInterval.mem_inter_none {a b : IntInterval}
    (h : a.inter b = none) (x : Int) :
    ¬ (a.mem x = true ∧ b.mem x = true) := by
  dsimp only [IntInterval.inter] at h
  split_ifs at h with hle
  intro ⟨ha, hb⟩
  rw [IntInterval.mem_iff] at ha hb
  omega

theorem IntInterval.mem_diff_complete {a b : IntInterval} {x : Int}
    (ha : a.mem x = true) (hb : b.mem x = false) :
    ∃ d ∈ a.diff b, d.mem x = true := by
  rw [IntInterval.mem_iff] at ha
  have hnb : ¬ (b.lo ≤ x ∧ x ≤ b.hi) := by
    intro h
    have : b.mem x = true := (IntInterval.mem_iff b x).mpr h
    rw [this] at hb
    cases hb
  dsimp only [IntInterval.diff]
  by_cases h1 : a.hi < a.lo
  · omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (b.hi < b.lo || b.hi < a.lo || a.hi < b.lo) = true
    · simp only [h2, ↓reduceIte]
      exact ⟨a, by simp, (IntInterval.mem_iff a x).mpr ha⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : x < b.lo
      · have hlb : a.lo < b.lo := by omega
        refine ⟨⟨a.lo, b.lo - 1⟩, ?_, ?_⟩
        · simp [hlb]
        · simp only [IntInterval.mem_iff]; omega
      · have hrb : b.hi < a.hi := by omega
        refine ⟨⟨b.hi + 1, a.hi⟩, ?_, ?_⟩
        · simp [hrb]
        · simp only [IntInterval.mem_iff]; omega

theorem IntInterval.mem_diff_sound {a b d : IntInterval} {x : Int}
    (hd : d ∈ a.diff b) (hx : d.mem x = true) :
    a.mem x = true ∧ b.mem x = false := by
  rw [IntInterval.mem_iff] at hx
  dsimp only [IntInterval.diff] at hd
  by_cases h1 : a.hi < a.lo
  · simp [h1] at hd
  · simp only [h1, ↓reduceIte] at hd
    by_cases h2 : (b.hi < b.lo || b.hi < a.lo || a.hi < b.lo) = true
    · simp only [h2, ↓reduceIte, List.mem_singleton] at hd
      subst hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      refine ⟨(IntInterval.mem_iff d x).mpr hx, ?_⟩
      simp only [IntInterval.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hd
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
      rcases hd with hl | hr
      · by_cases hlt : a.lo < b.lo
        · simp only [hlt, ↓reduceIte, List.mem_singleton] at hl
          subst hl
          refine ⟨(IntInterval.mem_iff a x).mpr (by dsimp only at hx; omega), ?_⟩
          simp only [IntInterval.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          dsimp only at hx; omega
        · simp [hlt] at hl
      · by_cases hgt : b.hi < a.hi
        · simp only [hgt, ↓reduceIte, List.mem_singleton] at hr
          subst hr
          refine ⟨(IntInterval.mem_iff a x).mpr (by dsimp only at hx; omega), ?_⟩
          simp only [IntInterval.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          dsimp only at hx; omega
        · simp [hgt] at hr

/-! #### Arbitrary-Dimension Integer Coordinate Boxes (`CoordBox`) -/

/-- Arbitrary-dimension integer coordinate box (used both for the `12` integer
axes of `DomainBox` and for `d = 3` per-vertex `g_bounds` boxes). -/
abbrev CoordBox := List IntInterval

/-- Emptiness check on an integer coordinate box. -/
def coordBoxIsEmpty (a : CoordBox) : Bool :=
  a.any IntInterval.isEmpty

/-- Computable point membership in a coordinate box. -/
def coordMem : CoordBox → List Int → Bool
  | [], [] => true
  | i :: is, x :: xs => i.mem x && coordMem is xs
  | _, _ => false

theorem coordMem_eq_false_of_isEmpty :
    ∀ (a : CoordBox) (xs : List Int), coordBoxIsEmpty a = true → coordMem a xs = false
  | [], _, h => by simp [coordBoxIsEmpty] at h
  | i :: is, [], _ => rfl
  | i :: is, x :: xs, h => by
      simp only [coordBoxIsEmpty, List.any_cons, Bool.or_eq_true] at h
      simp only [coordMem, Bool.and_eq_false_iff]
      rcases h with hi | his
      · exact Or.inl (IntInterval.mem_eq_false_of_isEmpty hi x)
      · exact Or.inr (coordMem_eq_false_of_isEmpty is xs his)

theorem coordBoxIsEmpty_eq_false_of_mem {a : CoordBox} {xs : List Int}
    (h : coordMem a xs = true) : coordBoxIsEmpty a = false := by
  cases he : coordBoxIsEmpty a with
  | false => rfl
  | true =>
      have hf := coordMem_eq_false_of_isEmpty a xs he
      rw [hf] at h
      cases h

theorem coordMem_length_eq :
    ∀ {a : CoordBox} {xs : List Int}, coordMem a xs = true → a.length = xs.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | i :: is, x :: xs, h => by
      simp only [coordMem, Bool.and_eq_true] at h
      simp [coordMem_length_eq h.2]

/-- Exact disjoint set difference `a \ b` on aligned integer coordinate boxes
without Cartesian point expansion. -/
def coordBoxSubtract : CoordBox → CoordBox → List CoordBox
  | [], [] => []
  | ia :: as, ib :: bs =>
      if ia.isEmpty then []
      else
        match ia.inter ib with
        | none => [ia :: as]
        | some iv =>
            (ia.diff ib).map (fun d => d :: as) ++
            (coordBoxSubtract as bs).map (fun r => iv :: r)
  | a, _ => [a]

theorem coordBoxSubtract_length :
    ∀ (a b : CoordBox), a.length = b.length →
      ∀ r ∈ coordBoxSubtract a b, r.length = a.length
  | [], [], _, r, hr => by simp [coordBoxSubtract] at hr
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | ia :: as, ib :: bs, hlen, r, hr => by
      have hlen' : as.length = bs.length := by simpa using hlen
      unfold coordBoxSubtract at hr
      split_ifs at hr with hemp
      · simp at hr
      · cases hinter : ia.inter ib with
        | none =>
            simp only [hinter, List.mem_singleton] at hr
            subst hr; rfl
        | some iv =>
            simp only [hinter, List.mem_append, List.mem_map] at hr
            rcases hr with ⟨d, _, rfl⟩ | ⟨r', hr', rfl⟩
            · simp
            · simp [coordBoxSubtract_length as bs hlen' r' hr']

theorem coordBoxSubtract_complete :
    ∀ (a b : CoordBox) (xs : List Int),
      coordMem a xs = true → coordMem b xs = false →
      ∃ r ∈ coordBoxSubtract a b, coordMem r xs = true
  | [], [], xs, ha, hb => by
      cases xs with
      | nil => simp [coordMem] at hb
      | cons _ _ => simp [coordMem] at ha
  | [], _ :: _, xs, ha, _ => ⟨[], by simp [coordBoxSubtract], ha⟩
  | ia :: as, [], xs, ha, _ => ⟨ia :: as, by simp [coordBoxSubtract], ha⟩
  | ia :: as, ib :: bs, xs, ha, hb => by
      cases xs with
      | nil => simp [coordMem] at ha
      | cons x xs' =>
          simp only [coordMem, Bool.and_eq_true] at ha
          have hne : ia.isEmpty = false := IntInterval.isEmpty_eq_false_of_mem ha.1
          unfold coordBoxSubtract
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hinter : ia.inter ib with
          | none =>
              exact ⟨ia :: as, by simp, by simp [coordMem, ha.1, ha.2]⟩
          | some iv =>
              cases hbx : ib.mem x with
              | false =>
                  obtain ⟨d, hd, hdx⟩ := IntInterval.mem_diff_complete ha.1 hbx
                  refine ⟨d :: as, List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩), ?_⟩
                  simp [coordMem, hdx, ha.2]
              | true =>
                  have hiv : iv.mem x = true := (IntInterval.mem_inter_some hinter x).mpr ⟨ha.1, hbx⟩
                  have hbs : coordMem bs xs' = false := by
                    simp only [coordMem, hbx, Bool.true_and] at hb
                    exact hb
                  obtain ⟨r', hr', hrx⟩ := coordBoxSubtract_complete as bs xs' ha.2 hbs
                  refine ⟨iv :: r', List.mem_append_right _ (List.mem_map.mpr ⟨r', hr', rfl⟩), ?_⟩
                  simp [coordMem, hiv, hrx]

theorem coordBoxSubtract_sound :
    ∀ (a b : CoordBox), a.length = b.length →
      ∀ r ∈ coordBoxSubtract a b, ∀ xs : List Int,
        coordMem r xs = true → coordMem a xs = true ∧ coordMem b xs = false
  | [], [], _, r, hr, _, _ => by simp [coordBoxSubtract] at hr
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | ia :: as, ib :: bs, hlen, r, hr, xs, hrx => by
      have hlen' : as.length = bs.length := by simpa using hlen
      unfold coordBoxSubtract at hr
      split_ifs at hr with hemp
      · simp at hr
      · cases hinter : ia.inter ib with
        | none =>
            simp only [hinter, List.mem_singleton] at hr
            subst hr
            cases xs with
            | nil => simp [coordMem] at hrx
            | cons x xs' =>
                simp only [coordMem, Bool.and_eq_true] at hrx
                have hnb : ib.mem x = false := by
                  cases hbx : ib.mem x with
                  | false => rfl
                  | true => exact (IntInterval.mem_inter_none hinter x ⟨hrx.1, hbx⟩).elim
                exact ⟨by simp [coordMem, hrx.1, hrx.2], by simp [coordMem, hnb]⟩
        | some iv =>
            simp only [hinter, List.mem_append, List.mem_map] at hr
            rcases hr with ⟨d, hd, rfl⟩ | ⟨r', hr', rfl⟩
            · cases xs with
              | nil => simp [coordMem] at hrx
              | cons x xs' =>
                  simp only [coordMem, Bool.and_eq_true] at hrx
                  have ⟨hax, hbx⟩ := IntInterval.mem_diff_sound hd hrx.1
                  exact ⟨by simp [coordMem, hax, hrx.2], by simp [coordMem, hbx]⟩
            · cases xs with
              | nil => simp [coordMem] at hrx
              | cons x xs' =>
                  simp only [coordMem, Bool.and_eq_true] at hrx
                  have ⟨hax, hbx⟩ := (IntInterval.mem_inter_some hinter x).mp hrx.1
                  have ⟨has, hbs⟩ := coordBoxSubtract_sound as bs hlen' r' hr' xs' hrx.2
                  exact ⟨by simp [coordMem, hax, has], by simp [coordMem, hbx, hbs]⟩

/-- Subtract a single cover coordinate box from a list of remaining boxes. -/
def subtractCoordBoxStep (rems : List CoordBox) (cover : CoordBox) : List CoordBox :=
  (rems.flatMap fun r => coordBoxSubtract r cover).filter (fun r => !coordBoxIsEmpty r)

/-- Iteratively subtract a list of cover coordinate boxes from `rems`. -/
def subtractCoordBoxes (rems covers : List CoordBox) : List CoordBox :=
  covers.foldl subtractCoordBoxStep (rems.filter fun r => !coordBoxIsEmpty r)

/-- Computable union coverage checker `parent ⊆ ⋃ children` on arbitrary-dimension
integer coordinate boxes. -/
def checkCoordBoxUnionCovers (parent : CoordBox) (children : List CoordBox) : Bool :=
  children.all (fun c => decide (c.length = parent.length)) &&
  (subtractCoordBoxes [parent] children).isEmpty

/-- Computable exact bidirectional equality checker `⋃ children == parent` on
integer coordinate boxes. -/
def checkCoordBoxUnionExact (parent : CoordBox) (children : List CoordBox) : Bool :=
  checkCoordBoxUnionCovers parent children &&
  children.all fun c => checkCoordBoxUnionCovers c [parent]

private theorem subtractCoordBoxStep_complete {rems : List CoordBox} {cover : CoordBox}
    {xs : List Int} {r : CoordBox} (hr : r ∈ rems) (hmem : coordMem r xs = true)
    (hnot : coordMem cover xs = false) :
    ∃ r' ∈ subtractCoordBoxStep rems cover, coordMem r' xs = true := by
  obtain ⟨r', hr', hrx⟩ := coordBoxSubtract_complete r cover xs hmem hnot
  refine ⟨r', ?_, hrx⟩
  simp only [subtractCoordBoxStep, List.mem_filter, List.mem_flatMap, Bool.not_eq_true']
  exact ⟨⟨r, hr, hr'⟩, coordBoxIsEmpty_eq_false_of_mem hrx⟩

private theorem subtractCoordBoxes_fold_complete :
    ∀ (covers rems : List CoordBox) (xs : List Int),
      (∃ r ∈ rems, coordMem r xs = true) →
      (∀ c ∈ covers, coordMem c xs = false) →
      ∃ r' ∈ covers.foldl subtractCoordBoxStep rems, coordMem r' xs = true
  | [], rems, _, hrem, _ => hrem
  | c :: cs, rems, xs, ⟨r, hr, hrx⟩, hnot => by
      have hnc : coordMem c xs = false := hnot c (by simp)
      have hstep := subtractCoordBoxStep_complete hr hrx hnc
      exact subtractCoordBoxes_fold_complete cs (subtractCoordBoxStep rems c) xs hstep
        (fun c' hc' => hnot c' (List.mem_cons_of_mem c hc'))

theorem checkCoordBoxUnionCovers_sound {parent : CoordBox} {children : List CoordBox}
    (h : checkCoordBoxUnionCovers parent children = true) :
    ∀ xs : List Int, coordMem parent xs = true → ∃ c ∈ children, coordMem c xs = true := by
  unfold checkCoordBoxUnionCovers at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  intro xs hpx
  by_contra hnone
  push Not at hnone
  have hall : ∀ c ∈ children, coordMem c xs = false := by
    intro c hc
    cases hcx : coordMem c xs with
    | false => rfl
    | true => exact (hnone c hc hcx).elim
  have hinit : ∃ r ∈ [parent].filter (fun r => !coordBoxIsEmpty r), coordMem r xs = true := by
    refine ⟨parent, ?_, hpx⟩
    simp [coordBoxIsEmpty_eq_false_of_mem hpx]
  obtain ⟨r', hr', _⟩ := subtractCoordBoxes_fold_complete children _ xs hinit hall
  change r' ∈ subtractCoordBoxes [parent] children at hr'
  rw [h.2] at hr'
  simp at hr'

theorem checkCoordBoxUnionExact_sound {parent : CoordBox} {children : List CoordBox}
    (h : checkCoordBoxUnionExact parent children = true) :
    ∀ xs : List Int, coordMem parent xs = true ↔ ∃ c ∈ children, coordMem c xs = true := by
  unfold checkCoordBoxUnionExact at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro xs
  constructor
  · exact checkCoordBoxUnionCovers_sound h.1 xs
  · rintro ⟨c, hc, hcx⟩
    obtain ⟨p, hp, hpx⟩ := checkCoordBoxUnionCovers_sound (h.2 c hc) xs hcx
    simp only [List.mem_singleton] at hp
    exact hp ▸ hpx

/-! #### 13-Axis Residual Domain Boxes (`DomainPoint`, `DomainBox`) -/

/-- Boundary zero-fan regime tag:
- `bh`: every shell site supports at least one `SOO` boundary face (`zeroFanCount = 0`),
- `z`: at least one shell site has zero `SOO` boundary faces (`zeroFanCount ≥ 1`). -/
inductive FanRegime where
  | bh
  | z
  deriving DecidableEq, Repr

/-- Subset of `{bh, z}` represented directly by two boolean flags. -/
structure RegimeSet where
  hasBH : Bool
  hasZ : Bool
  deriving DecidableEq, Repr

def RegimeSet.all : RegimeSet := ⟨true, true⟩
def RegimeSet.bhOnly : RegimeSet := ⟨true, false⟩
def RegimeSet.zOnly : RegimeSet := ⟨false, true⟩
def RegimeSet.empty : RegimeSet := ⟨false, false⟩

def RegimeSet.mem (s : RegimeSet) : FanRegime → Bool
  | .bh => s.hasBH
  | .z => s.hasZ

def RegimeSet.isEmpty (s : RegimeSet) : Bool := !s.hasBH && !s.hasZ

def RegimeSet.inter (a b : RegimeSet) : RegimeSet :=
  ⟨a.hasBH && b.hasBH, a.hasZ && b.hasZ⟩

def RegimeSet.diff (a b : RegimeSet) : RegimeSet :=
  ⟨a.hasBH && !b.hasBH, a.hasZ && !b.hasZ⟩

def RegimeSet.size (s : RegimeSet) : Nat :=
  (if s.hasBH then 1 else 0) + (if s.hasZ then 1 else 0)

theorem RegimeSet.mem_eq_false_of_isEmpty {s : RegimeSet} (h : s.isEmpty = true) (r : FanRegime) :
    s.mem r = false := by
  cases s with
  | mk hb hz =>
      cases hb <;> cases hz <;> cases r <;> simp [RegimeSet.isEmpty, RegimeSet.mem] at h ⊢

theorem RegimeSet.isEmpty_eq_false_of_mem {s : RegimeSet} {r : FanRegime} (h : s.mem r = true) :
    s.isEmpty = false := by
  cases s with
  | mk hb hz =>
      cases hb <;> cases hz <;> cases r <;> simp [RegimeSet.isEmpty, RegimeSet.mem] at h ⊢

theorem RegimeSet.mem_inter (a b : RegimeSet) (r : FanRegime) :
    (a.inter b).mem r = (a.mem r && b.mem r) := by
  cases r <;> rfl

theorem RegimeSet.mem_diff (a b : RegimeSet) (r : FanRegime) :
    (a.diff b).mem r = (a.mem r && !b.mem r) := by
  cases r <;> rfl

/-- Concrete 13-axis parameter point matching the combinatorial invariants of a
`30`-disk Voronoi cover:
`(m, B, K, d, e1, e2, a, c1, c2, gCore, gTip, f, regime)`. -/
structure DomainPoint where
  m : Int
  B : Int
  K : Int
  d : Int
  e1 : Int
  e2 : Int
  a : Int
  c1 : Int
  c2 : Int
  gCore : Int
  gTip : Int
  f : Int
  regime : FanRegime
  deriving DecidableEq, Repr

/-- Detached shell count `K - a` after removing the `a` attached leaves. -/
def DomainPoint.detachedK (x : DomainPoint) : Int := x.K - x.a

/-- Coordinate list of the `12` integer axes of a `DomainPoint`. -/
def DomainPoint.toCoords (x : DomainPoint) : List Int :=
  [x.m, x.B, x.K, x.d, x.e1, x.e2, x.a, x.c1, x.c2, x.gCore, x.gTip, x.f]

/-- Multi-axis combinatorial parameter box over all `13` residual axes
`(m, B, K, d, e1, e2, a, c1, c2, gCore, gTip, f, regime)`. -/
structure DomainBox where
  m : IntInterval
  B : IntInterval
  K : IntInterval
  d : IntInterval
  e1 : IntInterval
  e2 : IntInterval
  a : IntInterval
  c1 : IntInterval
  c2 : IntInterval
  gCore : IntInterval
  gTip : IntInterval
  f : IntInterval
  regime : RegimeSet
  deriving DecidableEq, Repr

/-- Extract the `12` integer-interval axes of a `DomainBox`. -/
def DomainBox.toCoords (b : DomainBox) : CoordBox :=
  [b.m, b.B, b.K, b.d, b.e1, b.e2, b.a, b.c1, b.c2, b.gCore, b.gTip, b.f]

/-- Reconstruct a `DomainBox` from `12` integer-interval axes and a `RegimeSet`. -/
def DomainBox.ofCoords (cs : CoordBox) (reg : RegimeSet) : Option DomainBox :=
  match cs with
  | [m, B, K, d, e1, e2, a, c1, c2, gCore, gTip, f] =>
      some ⟨m, B, K, d, e1, e2, a, c1, c2, gCore, gTip, f, reg⟩
  | _ => none

/-- Computable emptiness predicate for a `DomainBox`. -/
def DomainBox.isEmpty (b : DomainBox) : Bool :=
  b.regime.isEmpty || coordBoxIsEmpty b.toCoords

/-- Exact finite cardinality of a `DomainBox`. -/
def DomainBox.measure (b : DomainBox) : Nat :=
  b.regime.size * b.toCoords.foldl (fun acc iv => acc * iv.size) 1

/-- Computable membership test `x ∈ b` for `DomainPoint` in `DomainBox`. -/
def DomainBox.contains (b : DomainBox) (x : DomainPoint) : Bool :=
  coordMem b.toCoords x.toCoords && b.regime.mem x.regime

instance : Membership DomainPoint DomainBox where
  mem b x := b.contains x = true

theorem DomainBox.mem_iff (b : DomainBox) (x : DomainPoint) :
    x ∈ b ↔
      b.m.mem x.m = true ∧ b.B.mem x.B = true ∧ b.K.mem x.K = true ∧ b.d.mem x.d = true ∧
      b.e1.mem x.e1 = true ∧ b.e2.mem x.e2 = true ∧ b.a.mem x.a = true ∧
      b.c1.mem x.c1 = true ∧ b.c2.mem x.c2 = true ∧
      b.gCore.mem x.gCore = true ∧ b.gTip.mem x.gTip = true ∧ b.f.mem x.f = true ∧
      b.regime.mem x.regime = true := by
  change b.contains x = true ↔ _
  simp only [DomainBox.contains, DomainBox.toCoords, DomainPoint.toCoords, coordMem,
    Bool.and_eq_true, Bool.and_true]
  tauto

theorem DomainBox.toCoords_length (b : DomainBox) : b.toCoords.length = 12 := rfl

theorem DomainBox.ofCoords_some_of_length {cs : CoordBox} (hlen : cs.length = 12) (reg : RegimeSet) :
    ∃ b : DomainBox, DomainBox.ofCoords cs reg = some b ∧ b.toCoords = cs ∧ b.regime = reg := by
  rcases cs with _ | ⟨x0, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x1, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x2, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x3, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x4, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x5, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x6, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x7, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x8, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x9, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x10, cs⟩; · simp at hlen
  rcases cs with _ | ⟨x11, cs⟩; · simp at hlen
  rcases cs with _ | ⟨_, _⟩
  · exact ⟨⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, reg⟩, rfl, rfl, rfl⟩
  · simp at hlen

theorem DomainBox.ofCoords_spec {cs : CoordBox} {reg : RegimeSet} {b : DomainBox}
    (h : DomainBox.ofCoords cs reg = some b) :
    b.toCoords = cs ∧ b.regime = reg := by
  unfold DomainBox.ofCoords at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem DomainBox.isEmpty_eq_false_of_mem {b : DomainBox} {x : DomainPoint} (hx : x ∈ b) :
    b.isEmpty = false := by
  change b.contains x = true at hx
  simp only [DomainBox.contains, Bool.and_eq_true] at hx
  simp only [DomainBox.isEmpty, Bool.or_eq_false_iff]
  exact ⟨RegimeSet.isEmpty_eq_false_of_mem hx.2, coordBoxIsEmpty_eq_false_of_mem hx.1⟩

/-- Exact disjoint box difference `a \ b` on 13-axis `DomainBox`es. -/
def boxSubtract (a b : DomainBox) : List DomainBox :=
  if a.isEmpty then []
  else
    let rInter := a.regime.inter b.regime
    if rInter.isEmpty then [a]
    else
      let rDiff := a.regime.diff b.regime
      let regPart := if rDiff.isEmpty then [] else [{ a with regime := rDiff }]
      let coordParts := (coordBoxSubtract a.toCoords b.toCoords).filterMap
        (fun cs => if coordBoxIsEmpty cs then none else DomainBox.ofCoords cs rInter)
      regPart ++ coordParts

theorem boxSubtract_complete {a b : DomainBox} {x : DomainPoint}
    (ha : x ∈ a) (hb : x ∉ b) :
    ∃ r ∈ boxSubtract a b, x ∈ r := by
  have ha0 : a.contains x = true := ha
  have ha' : coordMem a.toCoords x.toCoords = true ∧ a.regime.mem x.regime = true := by
    simpa [DomainBox.contains, Bool.and_eq_true] using ha0
  have hb' : b.contains x = false := by
    cases hbx : b.contains x with
    | false => rfl
    | true => exact (hb hbx).elim
  have hne : a.isEmpty = false := DomainBox.isEmpty_eq_false_of_mem ha
  dsimp only [boxSubtract]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  set rInter := a.regime.inter b.regime
  cases hri : rInter.isEmpty with
  | true =>
      exact ⟨a, by simp, ha⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbr : b.regime.mem x.regime with
      | false =>
          set rDiff := a.regime.diff b.regime
          have hrd : rDiff.mem x.regime = true := by
            simp [rDiff, RegimeSet.mem_diff, ha'.2, hbr]
          have hrdne : rDiff.isEmpty = false := RegimeSet.isEmpty_eq_false_of_mem hrd
          refine ⟨{ a with regime := rDiff }, ?_, ?_⟩
          · simp [hrdne]
          · change ({ a with regime := rDiff }).contains x = true
            simp only [DomainBox.contains, DomainBox.toCoords, Bool.and_eq_true]
            exact ⟨ha'.1, hrd⟩
      | true =>
          have hbc : coordMem b.toCoords x.toCoords = false := by
            simp only [DomainBox.contains, hbr, Bool.and_true] at hb'
            exact hb'
          obtain ⟨cs, hcs, hcsx⟩ := coordBoxSubtract_complete a.toCoords b.toCoords x.toCoords ha'.1 hbc
          have hlen : cs.length = 12 :=
            coordBoxSubtract_length a.toCoords b.toCoords rfl cs hcs
          have hcsne : coordBoxIsEmpty cs = false := coordBoxIsEmpty_eq_false_of_mem hcsx
          obtain ⟨c, hcOf, hcCoords, hcReg⟩ := DomainBox.ofCoords_some_of_length hlen rInter
          refine ⟨c, List.mem_append_right _ ?_, ?_⟩
          · rw [List.mem_filterMap]
            exact ⟨cs, hcs, by simp [hcsne, hcOf]⟩
          · change c.contains x = true
            simp only [DomainBox.contains, hcCoords, hcReg, Bool.and_eq_true]
            exact ⟨hcsx, by simp [rInter, RegimeSet.mem_inter, ha'.2, hbr]⟩

theorem boxSubtract_sound {a b r : DomainBox} {x : DomainPoint}
    (hr : r ∈ boxSubtract a b) (hx : x ∈ r) :
    x ∈ a ∧ x ∉ b := by
  have hx0 : r.contains x = true := hx
  have hx' : coordMem r.toCoords x.toCoords = true ∧ r.regime.mem x.regime = true := by
    simpa [DomainBox.contains, Bool.and_eq_true] using hx0
  dsimp only [boxSubtract] at hr
  cases hemp : a.isEmpty with
  | true =>
      simp [hemp] at hr
  | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hr
      cases hri : (a.regime.inter b.regime).isEmpty with
      | true =>
          simp only [hri, ↓reduceIte, List.mem_singleton] at hr
          subst hr
          refine ⟨hx, ?_⟩
          intro hxb
          have hxb0 : b.contains x = true := hxb
          have hxb' : coordMem b.toCoords x.toCoords = true ∧ b.regime.mem x.regime = true := by
            simpa [DomainBox.contains, Bool.and_eq_true] using hxb0
          have hmem : (r.regime.inter b.regime).mem x.regime = true := by
            simp [RegimeSet.mem_inter, hx'.2, hxb'.2]
          have hff := RegimeSet.mem_eq_false_of_isEmpty hri x.regime
          rw [hff] at hmem
          cases hmem
      | false =>
          simp only [hri, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hr
          rcases hr with hreg | hcoord
          · cases hrd : (a.regime.diff b.regime).isEmpty with
            | true => simp [hrd] at hreg
            | false =>
                simp only [hrd, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hreg
                subst hreg
                have hrdm : (a.regime.diff b.regime).mem x.regime = true := hx'.2
                rw [RegimeSet.mem_diff, Bool.and_eq_true, Bool.not_eq_true'] at hrdm
                refine ⟨?_, ?_⟩
                · change a.contains x = true
                  simp only [DomainBox.contains, Bool.and_eq_true]
                  exact ⟨hx'.1, hrdm.1⟩
                · intro hxb
                  have hxb0 : b.contains x = true := hxb
                  have hxb' : coordMem b.toCoords x.toCoords = true ∧ b.regime.mem x.regime = true := by
                    simpa [DomainBox.contains, Bool.and_eq_true] using hxb0
                  rw [hrdm.2] at hxb'
                  cases hxb'.2
          · rw [List.mem_filterMap] at hcoord
            obtain ⟨cs, hcs, hopt⟩ := hcoord
            cases hcsemp : coordBoxIsEmpty cs with
            | true => simp [hcsemp] at hopt
            | false =>
                simp only [hcsemp, Bool.false_eq_true, ↓reduceIte] at hopt
                obtain ⟨hcCoords, hcReg⟩ := DomainBox.ofCoords_spec hopt
                rw [hcCoords, hcReg] at hx'
                have ⟨hax, hbx⟩ := coordBoxSubtract_sound a.toCoords b.toCoords rfl cs hcs x.toCoords hx'.1
                have hreg := hx'.2
                rw [RegimeSet.mem_inter, Bool.and_eq_true] at hreg
                refine ⟨?_, ?_⟩
                · change a.contains x = true
                  simp only [DomainBox.contains, Bool.and_eq_true]
                  exact ⟨hax, hreg.1⟩
                · intro hxb
                  have hxb0 : b.contains x = true := hxb
                  have hxb' : coordMem b.toCoords x.toCoords = true ∧ b.regime.mem x.regime = true := by
                    simpa [DomainBox.contains, Bool.and_eq_true] using hxb0
                  rw [hbx] at hxb'
                  cases hxb'.1

/-- Subtract a single cover `DomainBox` from a list of remaining boxes. -/
def subtractBoxStep (rems : List DomainBox) (cover : DomainBox) : List DomainBox :=
  rems.flatMap fun r => boxSubtract r cover

/-- Iteratively subtract a list of cover `DomainBox`es from `rems`. -/
def subtractBoxes (rems covers : List DomainBox) : List DomainBox :=
  covers.foldl subtractBoxStep (rems.filter fun r => !r.isEmpty)

/-- Computable exact multi-axis box-union coverage checker:
returns `true` iff `parent ⊆ ⋃ children`. -/
def checkBoxUnionCovers (parent : DomainBox) (children : List DomainBox) : Bool :=
  (subtractBoxes [parent] children).isEmpty

/-- Computable exact bidirectional box-union checker:
returns `true` iff `⋃ children = parent` (both directions). -/
def checkBoxUnionExact (parent : DomainBox) (children : List DomainBox) : Bool :=
  checkBoxUnionCovers parent children &&
  children.all fun c => checkBoxUnionCovers c [parent]

private theorem subtractBoxes_fold_complete :
    ∀ (covers rems : List DomainBox) (x : DomainPoint),
      (∃ r ∈ rems, x ∈ r) →
      (∀ c ∈ covers, x ∉ c) →
      ∃ r' ∈ covers.foldl subtractBoxStep rems, x ∈ r'
  | [], rems, _, hrem, _ => hrem
  | c :: cs, rems, x, ⟨r, hr, hrx⟩, hnot => by
      obtain ⟨r', hr', hrx'⟩ := boxSubtract_complete hrx (hnot c (by simp))
      have hstep : ∃ r'' ∈ subtractBoxStep rems c, x ∈ r'' :=
        ⟨r', List.mem_flatMap.mpr ⟨r, hr, hr'⟩, hrx'⟩
      exact subtractBoxes_fold_complete cs (subtractBoxStep rems c) x hstep
        (fun c' hc' => hnot c' (List.mem_cons_of_mem c hc'))

/-- **Soundness of `checkBoxUnionCovers`**:
if `checkBoxUnionCovers P cs = true`, then every point `x ∈ P` lies in at least
one child box `c ∈ cs`. -/
theorem checkBoxUnionCovers_sound {P : DomainBox} {cs : List DomainBox}
    (h : checkBoxUnionCovers P cs = true) :
    ∀ x : DomainPoint, x ∈ P → ∃ c ∈ cs, x ∈ c := by
  unfold checkBoxUnionCovers at h
  rw [List.isEmpty_iff] at h
  intro x hx
  by_contra hnone
  push Not at hnone
  have hinit : ∃ r ∈ [P].filter (fun r => !r.isEmpty), x ∈ r :=
    ⟨P, by simp [DomainBox.isEmpty_eq_false_of_mem hx], hx⟩
  obtain ⟨r', hr', _⟩ := subtractBoxes_fold_complete cs _ x hinit hnone
  change r' ∈ subtractBoxes [P] cs at hr'
  rw [h] at hr'
  simp at hr'

/-- **Exact Bidirectional Soundness of `checkBoxUnionExact`**:
if `checkBoxUnionExact P cs = true`, then `x ∈ P ↔ ∃ c ∈ cs, x ∈ c`. -/
theorem checkBoxUnionExact_sound {P : DomainBox} {cs : List DomainBox}
    (h : checkBoxUnionExact P cs = true) :
    ∀ x : DomainPoint, x ∈ P ↔ ∃ c ∈ cs, x ∈ c := by
  unfold checkBoxUnionExact at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro x
  constructor
  · exact checkBoxUnionCovers_sound h.1 x
  · rintro ⟨c, hc, hxc⟩
    obtain ⟨p, hp, hxp⟩ := checkBoxUnionCovers_sound (h.2 c hc) x hxc
    simp only [List.mem_singleton] at hp
    exact hp ▸ hxp

/-- Convert a flow-duality slice specification `(gMax, s1GMax, gThrPrice, fLo, fHi,
regimeId)` inside a fixed parent parameter box into `0`, `1`, or `2` exact
`DomainBox`es (explicitly capturing the `gThrPrice > 0` complementary union
`{gCore ≥ gThrPrice} ∪ {gTip ≥ gThrPrice}` when `hasTip = true`). -/
def flowSliceToDomainBoxes (base : DomainBox)
    (gMax s1GMax gThrPrice fLo fHi : Int) (regimeId : Nat) (hasTip : Bool) :
    List DomainBox :=
  let regOpt : Option RegimeSet :=
    if regimeId == 1 then some RegimeSet.all
    else if regimeId == 0 then some RegimeSet.bhOnly
    else if regimeId == 2 then some RegimeSet.zOnly
    else none
  match regOpt with
  | none => []
  | some reg =>
      let fHi' := min fHi base.f.hi
      let gMax' := min gMax base.gCore.hi
      if fLo > fHi' || gThrPrice > gMax' then []
      else if !hasTip then
        let gLo := if gThrPrice > 0 then gThrPrice else 0
        if gLo > gMax' then []
        else [{ base with gCore := ⟨gLo, gMax'⟩, f := ⟨fLo, fHi'⟩, regime := reg }]
      else
        let s1Hi := min s1GMax base.gTip.hi
        let gTMin := base.gTip.lo
        if s1Hi < gTMin then []
        else if gThrPrice ≤ 0 then
          [{ base with gCore := ⟨0, gMax'⟩, gTip := ⟨gTMin, s1Hi⟩, f := ⟨fLo, fHi'⟩, regime := reg }]
        else
          let b1 := if gThrPrice ≤ gMax' then
            [{ base with gCore := ⟨gThrPrice, gMax'⟩, gTip := ⟨gTMin, s1Hi⟩, f := ⟨fLo, fHi'⟩, regime := reg }]
          else []
          let b2 := if gThrPrice ≤ s1Hi then
            [{ base with gCore := ⟨0, gMax'⟩, gTip := ⟨max gTMin gThrPrice, s1Hi⟩, f := ⟨fLo, fHi'⟩, regime := reg }]
          else []
          b1 ++ b2

/-! ### Section 2: Discrete Complement-Peel, `d = 2` Bucket, and `d = 3` `g_bounds` Checkers -/

private theorem list_contains_eq_true_iff {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), l.contains x = true ↔ x ∈ l
  | [], _ => by simp [List.contains, List.elem]
  | a :: as, x => by
      change List.elem x (a :: as) = true ↔ x ∈ a :: as
      simp only [List.elem, List.mem_cons]
      by_cases h : x = a
      · simp [h]
      · have hne : (x == a) = false := beq_false_of_ne h
        simp only [hne, h, false_or]
        exact list_contains_eq_true_iff as x

private theorem list_contains_eq_false_iff {α : Type} [DecidableEq α] (l : List α) (x : α) :
    l.contains x = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, list_contains_eq_true_iff]

/-- Computable complement-peel partition checker on any finite discrete universe `P`:
verifies that every element `x ∈ P` is either outside the excluded set `excl`
(hence discharged by the peeling slice) or contained in at least one receiver
set `r ∈ receivers`. -/
def checkPeelPartition {α : Type} [DecidableEq α]
    (P excl : List α) (receivers : List (List α)) : Bool :=
  P.all fun x => (!excl.contains x) || receivers.any (fun r => r.contains x)

/-- **Soundness of `checkPeelPartition`**:
every `x ∈ P` is either not excluded (`x ∉ excl`) or belongs to some receiver
`r ∈ receivers`. -/
theorem checkPeelPartition_sound {α : Type} [DecidableEq α]
    {P excl : List α} {receivers : List (List α)}
    (h : checkPeelPartition P excl receivers = true) :
    ∀ x ∈ P, (x ∉ excl) ∨ (∃ r ∈ receivers, x ∈ r) := by
  unfold checkPeelPartition at h
  rw [List.all_eq_true] at h
  intro x hx
  have hitem := h x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    list_contains_eq_true_iff, list_contains_eq_false_iff] at hitem
  exact hitem

/-- Exact disjoint complement-peel checker `peeled ⊔ excl = parent` on finite
core-tuple lists (such as `kind = 102` peeled vs excluded core tuples). -/
def checkExactDisjointPeel {α : Type} [DecidableEq α]
    (parent peeled excl : List α) : Bool :=
  parent.all (fun x => peeled.contains x || excl.contains x) &&
  peeled.all (fun x => parent.contains x && !excl.contains x) &&
  excl.all (fun x => parent.contains x)

theorem checkExactDisjointPeel_sound {α : Type} [DecidableEq α]
    {parent peeled excl : List α}
    (h : checkExactDisjointPeel parent peeled excl = true) :
    (∀ x, x ∈ parent ↔ x ∈ peeled ∨ x ∈ excl) ∧
    (∀ x, ¬ (x ∈ peeled ∧ x ∈ excl)) := by
  unfold checkExactDisjointPeel at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    list_contains_eq_true_iff, list_contains_eq_false_iff] at h
  refine ⟨fun x => ⟨fun hx => h.1.1 x hx, ?_⟩, ?_⟩
  · rintro (hp | he)
    · exact (h.1.2 x hp).1
    · exact h.2 x he
  · rintro x ⟨hp, he⟩
    exact (h.1.2 x hp).2 he

/-- Pairwise disjointness check across a list of finite discrete subsets. -/
def checkPairwiseDisjoint {α : Type} [DecidableEq α] : List (List α) → Bool
  | [] => true
  | p :: ps => p.all (fun x => ps.all fun q => !q.contains x) && checkPairwiseDisjoint ps

/-- Exact multi-part discrete partition checker `⋃ parts = parent`, optionally
enforcing pairwise disjointness across all parts. -/
def checkDiscretePartitionUnion {α : Type} [DecidableEq α]
    (parent : List α) (parts : List (List α)) (requireDisjoint : Bool := true) : Bool :=
  parent.all (fun x => parts.any fun p => p.contains x) &&
  parts.all (fun p => p.all fun x => parent.contains x) &&
  (!requireDisjoint || checkPairwiseDisjoint parts)

theorem checkDiscretePartitionUnion_sound {α : Type} [DecidableEq α]
    {parent : List α} {parts : List (List α)} {requireDisjoint : Bool}
    (h : checkDiscretePartitionUnion parent parts requireDisjoint = true) :
    ∀ x, x ∈ parent ↔ ∃ p ∈ parts, x ∈ p := by
  unfold checkDiscretePartitionUnion at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    list_contains_eq_true_iff] at h
  intro x
  constructor
  · exact h.1.1 x
  · rintro ⟨p, hp, hxp⟩
    exact h.1.2 p hp x hxp

/-! #### `d = 2` Symmetric Bucket Coverage Checker -/

/-- Exact `d = 2` two-sector bucket tuple `(a0, a1, L0, L1, gX, gY)`. -/
structure D2Bucket where
  a0 : Nat
  a1 : Nat
  L0 : Nat
  L1 : Nat
  gX : Nat
  gY : Nat
  deriving DecidableEq, Repr

/-- Mirror involution swapping the two shared bridge shell vertices `(gX, gY)`. -/
def D2Bucket.mirror (b : D2Bucket) : D2Bucket :=
  { b with gX := b.gY, gY := b.gX }

theorem D2Bucket.mirror_involutive (b : D2Bucket) : b.mirror.mirror = b := by
  cases b; rfl

/-- Canonical orientation predicate `gX ≤ gY` for `d = 2` buckets. -/
def D2Bucket.isCanonical (b : D2Bucket) : Bool := decide (b.gX ≤ b.gY)

/-- Computable `d = 2` symmetric bucket coverage checker: verifies that every
excluded bucket has its mirror inside `covered`, and every required bucket is
covered either directly or via its mirror. -/
def checkD2BucketSymCover (reqBuckets covered excl : List D2Bucket) : Bool :=
  excl.all (fun x => covered.contains x.mirror) &&
  reqBuckets.all (fun b => covered.contains b || covered.contains b.mirror)

theorem checkD2BucketSymCover_sound {reqBuckets covered excl : List D2Bucket}
    (h : checkD2BucketSymCover reqBuckets covered excl = true) :
    (∀ x ∈ excl, x.mirror ∈ covered) ∧
    (∀ b ∈ reqBuckets, b ∈ covered ∨ b.mirror ∈ covered) := by
  unfold checkD2BucketSymCover at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, list_contains_eq_true_iff] at h
  exact h

/-- Computable `d = 2` canonical-slice disjoint partition checker: verifies that
`parts` forms an exact disjoint partition of the canonical `gX ≤ gY` subset of
`reqBuckets` and that `reqBuckets` is closed under mirror reflection. -/
def checkD2CanonicalPartition (reqBuckets : List D2Bucket) (parts : List (List D2Bucket)) : Bool :=
  reqBuckets.all (fun b => reqBuckets.contains b.mirror) &&
  checkDiscretePartitionUnion (reqBuckets.filter D2Bucket.isCanonical) parts true

theorem checkD2CanonicalPartition_sound {reqBuckets : List D2Bucket}
    {parts : List (List D2Bucket)}
    (h : checkD2CanonicalPartition reqBuckets parts = true) :
    ∀ b ∈ reqBuckets, ∃ p ∈ parts, b ∈ p ∨ b.mirror ∈ p := by
  unfold checkD2CanonicalPartition at h
  simp only [Bool.and_eq_true] at h
  have hmir := List.all_eq_true.mp h.1
  have hpart := checkDiscretePartitionUnion_sound h.2
  intro b hb
  by_cases hle : b.gX ≤ b.gY
  · have hcan : b ∈ reqBuckets.filter D2Bucket.isCanonical := by
      simp [List.mem_filter, hb, D2Bucket.isCanonical, hle]
    obtain ⟨p, hp, hbp⟩ := (hpart b).mp hcan
    exact ⟨p, hp, Or.inl hbp⟩
  · have hbMir : b.mirror ∈ reqBuckets :=
      (list_contains_eq_true_iff reqBuckets b.mirror).mp (hmir b hb)
    have hcan : b.mirror ∈ reqBuckets.filter D2Bucket.isCanonical := by
      rw [List.mem_filter]
      refine ⟨hbMir, ?_⟩
      change decide (b.gY ≤ b.gX) = true
      rw [decide_eq_true_eq]
      omega
    obtain ⟨p, hp, hbp⟩ := (hpart b.mirror).mp hcan
    exact ⟨p, hp, Or.inr hbp⟩

/-! #### `d = 3` Coordinate `g_bounds` & Skeleton-Orbit Coverage Checker -/

/-- Single coordinate bound `lo ≤ g[pos] ≤ hi` from a `d = 3` fixed-skeleton
certificate. -/
structure GBoundConstraint where
  pos : Nat
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Full legal `g`-coordinate box for a `d = 3` skeleton with shell tip flags
`isTip` (`g[i] ∈ [1, gMaxReq]` on ear tips, `[0, gMaxReq]` elsewhere). -/
def d3ParentGBox (isTip : List Bool) (gMaxReq : Int) : CoordBox :=
  isTip.map fun t => ⟨if t then 1 else 0, gMaxReq⟩

/-- Tighten one coordinate interval at index `pos` by `[lo, hi]`. -/
def tightenCoord : CoordBox → Nat → Int → Int → CoordBox
  | [], _, _, _ => []
  | iv :: rest, 0, lo, hi => ⟨max iv.lo lo, min iv.hi hi⟩ :: rest
  | iv :: rest, pos + 1, lo, hi => iv :: tightenCoord rest pos lo hi

/-- Apply a list of `GBoundConstraint`s to a parent `CoordBox`. -/
def applyGBounds (parentBox : CoordBox) (bs : List GBoundConstraint) : CoordBox :=
  bs.foldl (fun box c => tightenCoord box c.pos c.lo c.hi) parentBox

/-- Computable `d = 3` `g_bounds` union coverage checker: returns `true` iff
the coordinate sub-boxes induced by `boundSlices` cover `d3ParentGBox isTip gMaxReq`. -/
def checkD3GBoundsCover (isTip : List Bool) (gMaxReq : Int)
    (boundSlices : List (List GBoundConstraint)) : Bool :=
  let parent := d3ParentGBox isTip gMaxReq
  checkCoordBoxUnionCovers parent (boundSlices.map (applyGBounds parent))

/-- Pointwise satisfaction of a `GBoundConstraint` by a `g`-vector. -/
def satisfiesGBound (gVec : List Int) (c : GBoundConstraint) : Prop :=
  ∀ v, gVec[c.pos]? = some v → c.lo ≤ v ∧ v ≤ c.hi

private theorem coordMem_tightenCoord :
    ∀ (box : CoordBox) (pos : Nat) (lo hi : Int) (xs : List Int),
      coordMem (tightenCoord box pos lo hi) xs = true →
      coordMem box xs = true ∧ satisfiesGBound xs ⟨pos, lo, hi⟩
  | [], _, _, _, xs, h => by
      cases xs with
      | nil => exact ⟨rfl, fun _ hv => by cases hv⟩
      | cons _ _ => simp [tightenCoord, coordMem] at h
  | iv :: rest, 0, lo, hi, xs, h => by
      cases xs with
      | nil => simp [tightenCoord, coordMem] at h
      | cons x xs' =>
          simp only [tightenCoord, coordMem, Bool.and_eq_true, IntInterval.mem_iff] at h
          have hlo : iv.lo ≤ x ∧ lo ≤ x := max_le_iff.mp h.1.1
          have hhi : x ≤ iv.hi ∧ x ≤ hi := le_min_iff.mp h.1.2
          refine ⟨by simp [coordMem, IntInterval.mem_iff, hlo.1, hhi.1, h.2], ?_⟩
          intro v hv
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          exact ⟨hlo.2, hhi.2⟩
  | iv :: rest, pos + 1, lo, hi, xs, h => by
      cases xs with
      | nil => simp [tightenCoord, coordMem] at h
      | cons x xs' =>
          simp only [tightenCoord, coordMem, Bool.and_eq_true] at h
          have ih := coordMem_tightenCoord rest pos lo hi xs' h.2
          refine ⟨by simp [coordMem, h.1, ih.1], ?_⟩
          intro v hv
          exact ih.2 v (by simpa using hv)

private theorem coordMem_applyGBounds :
    ∀ (bs : List GBoundConstraint) (box : CoordBox) (xs : List Int),
      coordMem (applyGBounds box bs) xs = true →
      coordMem box xs = true ∧ ∀ c ∈ bs, satisfiesGBound xs c
  | [], box, xs, h => ⟨h, fun _ hc => by cases hc⟩
  | c :: cs, box, xs, h => by
      have ih := coordMem_applyGBounds cs (tightenCoord box c.pos c.lo c.hi) xs h
      have ht := coordMem_tightenCoord box c.pos c.lo c.hi xs ih.1
      refine ⟨ht.1, ?_⟩
      intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hmem
      · exact ht.2
      · exact ih.2 c' hmem

/-- **Soundness of `checkD3GBoundsCover`**:
for every legal `g`-vector inside `d3ParentGBox isTip gMaxReq`, there exists a
slice `bs ∈ boundSlices` whose coordinate constraints are all satisfied by `gVec`. -/
theorem checkD3GBoundsCover_sound {isTip : List Bool} {gMaxReq : Int}
    {boundSlices : List (List GBoundConstraint)}
    (h : checkD3GBoundsCover isTip gMaxReq boundSlices = true) :
    ∀ gVec : List Int, coordMem (d3ParentGBox isTip gMaxReq) gVec = true →
      ∃ bs ∈ boundSlices, ∀ c ∈ bs, satisfiesGBound gVec c := by
  unfold checkD3GBoundsCover at h
  intro gVec hg
  obtain ⟨sb, hsb, hsbg⟩ := checkCoordBoxUnionCovers_sound h gVec hg
  rw [List.mem_map] at hsb
  obtain ⟨bs, hbs, rfl⟩ := hsb
  exact ⟨bs, hbs, (coordMem_applyGBounds bs (d3ParentGBox isTip gMaxReq) gVec hsbg).2⟩

/-! #### Direct Zero-Fan Immunity Criterion on `D` -/

/-- Exact arithmetic immunity test against adjacent `00` zero-fan pairs:
for active boundary sum `B_act = ∑ g(s)` and shell count `K`, having
`gMax * K - B_act < 2 * gMax` forces at most one zero-fan shell site. -/
def checkNo00Immune (K B_act gMax : Nat) : Bool :=
  0 < gMax && gMax * K < B_act + 2 * gMax

/-- **Direct Zero-Fan Immunity Theorem on `D`**:
if every shell site of `D` has `fanDegree D s ≤ gMax` and
`checkNo00Immune (shellCount D) (D.B - |oooBoundaryEdges D|) gMax = true`,
then `D` has at most one zero-fan shell site (`zeroFanCount D ≤ 1`), so no
adjacent `00` pair can exist. -/
theorem zeroFanCount_le_one_of_budget {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {gMax : Nat}
    (hg : ∀ s ∈ ShellSites D, fanDegree D s ≤ gMax)
    (hImm : checkNo00Immune (shellCount D)
      (D.B - (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D).card) gMax = true) :
    zeroFanCount D ≤ 1 := by
  classical
  unfold checkNo00Immune at hImm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hImm
  have hsum := fanDegree_sum_add_ooo_eq_B D
  let posShell : Finset (Fin D.m) := (ShellSites D).filter (fun s => fanDegree D s ≠ 0)
  have hpart : ShellSites D = zeroFanSites D ∪ posShell := by
    ext s
    simp only [zeroFanSites, posShell, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases h0 : fanDegree D s = 0
      · exact Or.inl ⟨hs, h0⟩
      · exact Or.inr ⟨hs, h0⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdisj : Disjoint (zeroFanSites D) posShell := by
    rw [Finset.disjoint_left]
    intro s hz hp
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hz).2
  have hcard : shellCount D = zeroFanCount D + posShell.card := by
    change (ShellSites D).card = (zeroFanSites D).card + posShell.card
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hsum_split : (∑ s ∈ ShellSites D, fanDegree D s) = ∑ s ∈ posShell, fanDegree D s := by
    rw [hpart, Finset.sum_union hdisj]
    have hzero : (∑ s ∈ zeroFanSites D, fanDegree D s) = 0 :=
      Finset.sum_eq_zero fun s hs => (Finset.mem_filter.mp hs).2
    omega
  have hpos_le : (∑ s ∈ posShell, fanDegree D s) ≤ posShell.card * gMax := by
    calc
      (∑ s ∈ posShell, fanDegree D s) ≤ ∑ _s ∈ posShell, gMax :=
        Finset.sum_le_sum fun s hs => hg s (Finset.mem_filter.mp hs).1
      _ = posShell.card * gMax := by simp
  have hBact : D.B - (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D).card ≤ posShell.card * gMax := by
    omega
  have hmul_lt : gMax * (zeroFanCount D + posShell.card) < posShell.card * gMax + 2 * gMax := by
    rw [← hcard]
    omega
  have hz_lt : gMax * zeroFanCount D < 2 * gMax := by
    nlinarith
  have : zeroFanCount D < 2 := by
    by_contra hge
    have h2 : 2 ≤ zeroFanCount D := Nat.le_of_not_lt hge
    nlinarith
  omega

/-! ### Section 3: Exact `192`-Cell Partition Matrix & Legal Parameter Extraction -/

/-- Exact required fan-degree upper bound `g_req(B)` by boundary length `B`:
`2` for `B = 15`, `3` for `B = 16`, and `4` for `B ∈ {17, 18, 19}`. -/
def gReqByB (B : Nat) : Nat :=
  if B == 15 then 2
  else if B == 16 then 3
  else 4

/-- Upper bound on the number of `DDD` interior deep faces under no separating
`3`-cycles: `d - 2` for `d ≤ 4`, and `max 4 (2d - 6)` for `d ≥ 5`. -/
def fMaxPlanarNonOuterplanar (d : Nat) : Nat :=
  if d ≤ 4 then d - 2 else max 4 (2 * d - 6)

/-- Bucket split on the single pure-shell pocket count `c1`. -/
inductive C1Bucket where
  | zero
  | one
  | geTwo
  deriving DecidableEq, Repr

/-- Ordinal rank of a `C1Bucket` for canonical ordering. -/
def C1Bucket.rank : C1Bucket → Nat
  | .zero => 0
  | .one => 1
  | .geTwo => 2

/-- Interval for `c1` determined by `(c1Bucket, c1Max)`. -/
def C1Bucket.interval (b : C1Bucket) (c1Max : Nat) : IntInterval :=
  match b with
  | .zero => ⟨0, 0⟩
  | .one => ⟨1, 1⟩
  | .geTwo => ⟨2, (c1Max : Int)⟩

/-- Exact specification of one of the `175` multi-deep (`m = 30, d ≥ 2`)
parameter cells. -/
structure MultiDeepCellSpec where
  B : Nat
  d : Nat
  e1 : Nat
  e2 : Nat
  a : Nat
  c2 : Nat
  c1Bucket : C1Bucket
  c1Max : Nat
  deriving DecidableEq, Repr

/-- Shell count `K = 30 - B - d` (matching `extractK1GraphParams D`). -/
def MultiDeepCellSpec.shellK (s : MultiDeepCellSpec) : Nat := 30 - s.B - s.d

/-- Detached shell count `K_full = 30 - B - d - a`. -/
def MultiDeepCellSpec.detachedK (s : MultiDeepCellSpec) : Nat := 30 - s.B - s.d - s.a

/-- Required fan-degree cap `gReqByB s.B`. -/
def MultiDeepCellSpec.gReq (s : MultiDeepCellSpec) : Nat := gReqByB s.B

/-- Structural regime of a `MultiDeepCellSpec` (`d = 2`, `3`, `4`, or `≥ 5`). -/
def MultiDeepCellSpec.regime (s : MultiDeepCellSpec) : ResidualStructuralRegime :=
  if s.d == 2 then .d2
  else if s.d == 3 then .d3
  else if s.d == 4 then .d4
  else .dGe5

/-- Exact 13-axis `DomainBox` associated with a `MultiDeepCellSpec`. -/
def MultiDeepCellSpec.toDomainBox (s : MultiDeepCellSpec) : DomainBox :=
  let gR : Int := (s.gReq : Int)
  let gTipIv : IntInterval :=
    match s.c1Bucket with
    | .zero => ⟨0, 0⟩
    | .one => ⟨1, gR⟩
    | .geTwo => ⟨1, gR⟩
  { m := IntInterval.point 30
    B := IntInterval.point (s.B : Int)
    K := IntInterval.point (s.shellK : Int)
    d := IntInterval.point (s.d : Int)
    e1 := IntInterval.point (s.e1 : Int)
    e2 := IntInterval.point (s.e2 : Int)
    a := IntInterval.point (s.a : Int)
    c1 := s.c1Bucket.interval s.c1Max
    c2 := IntInterval.point (s.c2 : Int)
    gCore := ⟨0, gR⟩
    gTip := gTipIv
    f := ⟨0, (fMaxPlanarNonOuterplanar s.d : Int)⟩
    regime := RegimeSet.all }

/-- Expand a family `(B, d, e1, e2, a, c2, c1Max)` into its `1`, `2`, or `3`
disjoint `c1` bucket cells (`0`, `1`, `≥ 2`). -/
def expandMultiDeepFamily (B d e1 e2 a c2 c1Max : Nat) : List MultiDeepCellSpec :=
  let b0 : List MultiDeepCellSpec := [⟨B, d, e1, e2, a, c2, .zero, c1Max⟩]
  let b1 : List MultiDeepCellSpec :=
    if 1 ≤ c1Max then [⟨B, d, e1, e2, a, c2, .one, c1Max⟩] else []
  let b2 : List MultiDeepCellSpec :=
    if 2 ≤ c1Max then [⟨B, d, e1, e2, a, c2, .geTwo, c1Max⟩] else []
  b0 ++ b1 ++ b2

/-- Raw family table `(B, d, e1, e2, a, c2, c1Max)` generating the exact `175`
multi-deep (`m = 30, d ≥ 2`) cells across `B ∈ {15, 16, 17, 18, 19}`. -/
def multiDeepFamilyTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  -- B = 15 (13 cells)
  [(15, 2, 0, 0, 0, 0, 6), (15, 3, 0, 0, 0, 0, 6), (15, 4, 0, 0, 0, 0, 5),
   (15, 5, 0, 0, 0, 0, 5), (15, 6, 0, 0, 0, 0, 0),
   -- B = 16, e1 = 0, a = 0 (16 cells)
   (16, 2, 0, 0, 0, 0, 6), (16, 2, 0, 0, 0, 1, 4),
   (16, 3, 0, 0, 0, 0, 5), (16, 3, 0, 0, 0, 1, 4),
   (16, 4, 0, 0, 0, 0, 5), (16, 5, 0, 0, 0, 0, 0),
   -- B = 16, e1 = 1, a = 0 (21 cells)
   (16, 2, 1, 0, 0, 0, 6), (16, 2, 1, 0, 0, 1, 4),
   (16, 3, 1, 0, 0, 0, 5), (16, 3, 1, 0, 0, 1, 4),
   (16, 4, 1, 0, 0, 0, 5), (16, 4, 1, 0, 0, 1, 1),
   (16, 5, 1, 0, 0, 0, 2), (16, 6, 1, 0, 0, 0, 0),
   -- B = 16, e1 = 0, a = 1 (10 cells)
   (16, 2, 0, 0, 1, 0, 5), (16, 3, 0, 0, 1, 0, 5),
   (16, 4, 0, 0, 1, 0, 2), (16, 5, 0, 0, 1, 0, 0),
   -- B = 17, e1 = 0, a = 0 (12 cells)
   (17, 2, 0, 0, 0, 0, 5), (17, 2, 0, 0, 0, 1, 4),
   (17, 3, 0, 0, 0, 0, 5), (17, 3, 0, 0, 0, 1, 0),
   (17, 4, 0, 0, 0, 0, 1),
   -- B = 17, e1 = 1, a = 0 (15 cells)
   (17, 2, 1, 0, 0, 0, 5), (17, 2, 1, 0, 0, 1, 4),
   (17, 3, 1, 0, 0, 0, 5), (17, 3, 1, 0, 0, 1, 1),
   (17, 4, 1, 0, 0, 0, 2), (17, 5, 1, 0, 0, 0, 0),
   -- B = 17, e1 = 2, a = 0 (15 cells)
   (17, 2, 2, 0, 0, 0, 5), (17, 2, 2, 0, 0, 1, 4),
   (17, 3, 2, 0, 0, 0, 5), (17, 3, 2, 0, 0, 1, 1),
   (17, 4, 2, 0, 0, 0, 2), (17, 5, 2, 0, 0, 0, 0),
   -- B = 17, e1 ∈ {0, 1, 2}, a = 1 (21 cells)
   (17, 2, 0, 0, 1, 0, 5), (17, 3, 0, 0, 1, 0, 2), (17, 4, 0, 0, 1, 0, 0),
   (17, 2, 1, 0, 1, 0, 5), (17, 3, 1, 0, 1, 0, 2), (17, 4, 1, 0, 1, 0, 0),
   (17, 2, 2, 0, 1, 0, 5), (17, 3, 2, 0, 1, 0, 2), (17, 4, 2, 0, 1, 0, 0),
   -- B = 18, e1 = 0, a = 0 (8 cells)
   (18, 2, 0, 0, 0, 0, 5), (18, 2, 0, 0, 0, 1, 1), (18, 3, 0, 0, 0, 0, 2),
   -- B = 18, e1 = 1, a = 0 (9 cells)
   (18, 2, 1, 0, 0, 0, 5), (18, 2, 1, 0, 0, 1, 1),
   (18, 3, 1, 0, 0, 0, 2), (18, 4, 1, 0, 0, 0, 0),
   -- B = 18, e1 = 2, a = 0 (9 cells)
   (18, 2, 2, 0, 0, 0, 5), (18, 2, 2, 0, 0, 1, 1),
   (18, 3, 2, 0, 0, 0, 2), (18, 4, 2, 0, 0, 0, 0),
   -- B = 18, e1 = 3, a = 0 (9 cells)
   (18, 2, 3, 0, 0, 0, 5), (18, 2, 3, 0, 0, 1, 1),
   (18, 3, 3, 0, 0, 0, 2), (18, 4, 3, 0, 0, 0, 0),
   -- B = 18, e2 = 1, a = 0 (1 cell)
   (18, 4, 0, 1, 0, 0, 0),
   -- B = 18, e1 = 0, a = 1 (4 cells)
   (18, 2, 0, 0, 1, 0, 2), (18, 3, 0, 0, 1, 0, 0),
   -- B = 19, e1 ∈ {0, 1, 2}, a = 0 (12 cells)
   (19, 2, 0, 0, 0, 0, 2), (19, 3, 0, 0, 0, 0, 0),
   (19, 2, 1, 0, 0, 0, 2), (19, 3, 1, 0, 0, 0, 0),
   (19, 2, 2, 0, 0, 0, 2), (19, 3, 2, 0, 0, 0, 0)]

/-- Complete list of all `175` multi-deep (`m = 30, d ≥ 2`) cells. -/
def multiDeepCellSpecs : List MultiDeepCellSpec :=
  multiDeepFamilyTable.flatMap fun (B, d, e1, e2, a, c2, c1Max) =>
    expandMultiDeepFamily B d e1 e2 a c2 c1Max

/-- Canonical `7`-component key uniquely identifying each `MultiDeepCellSpec`
and certifying pairwise disjointness of their `DomainBox`es. -/
structure MultiDeepKey where
  B : Nat
  d : Nat
  e1 : Nat
  e2 : Nat
  a : Nat
  c2 : Nat
  c1Rank : Nat
  deriving DecidableEq, Repr

/-- Extract the canonical key of a `MultiDeepCellSpec`. -/
def MultiDeepCellSpec.key (s : MultiDeepCellSpec) : MultiDeepKey :=
  ⟨s.B, s.d, s.e1, s.e2, s.a, s.c2, s.c1Bucket.rank⟩

/-- Exact `17` summary-tier cell identifiers (`7` unconditionally impossible
bounds + `10` active `m = 29`, frontend, single-deep, and corner cells). -/
inductive SummaryCellId where
  | mLe28
  | m29BLe14
  | m29BEq15
  | m29Outerplanar
  | m29B16K8D5W4
  | m29BGe19
  | m30BLe14
  | m30BGe20
  | topoB151719HConn
  | topoB18M3SGe1HConn
  | topoDEq0
  | topoWrittenConsolidation
  | d1CleanB1516
  | d1CleanB1719Main
  | d1CleanB1719Missing3
  | d1NoncleanB1719All54
  | b18E21A1D13
  deriving DecidableEq, Repr

/-- Exact cell tier classification across the `192`-cell partition. -/
inductive CellTier where
  | centerCount
  | topologyFrontend
  | singleDeep
  | frontendCorner
  | multiDeep
  deriving DecidableEq, Repr

/-- Unified identifier across all `192` cells of the `30`-disk lower-bound
partition. -/
inductive CellId where
  | summary (id : SummaryCellId)
  | multiDeep (spec : MultiDeepCellSpec)
  deriving DecidableEq, Repr

/-- Complete descriptor for a cell in the `192`-cell partition. -/
structure CoverageCell where
  id : CellId
  tier : CellTier
  regime : Option ResidualStructuralRegime
  multiDeepSpec : Option MultiDeepCellSpec
  deriving DecidableEq, Repr

/-- The `7` summary cells unconditionally ruled out by center-count and
non-empty deep-core invariants (`Interface.residual_target` and
`VoronoiGraphExtraction.extracted_core_invariants`). -/
def impossibleSummaryCells : List CoverageCell :=
  [⟨.summary .mLe28, .centerCount, none, none⟩,
   ⟨.summary .m29BLe14, .centerCount, none, none⟩,
   ⟨.summary .m29BEq15, .centerCount, none, none⟩,
   ⟨.summary .m29BGe19, .centerCount, none, none⟩,
   ⟨.summary .m30BLe14, .centerCount, none, none⟩,
   ⟨.summary .m30BGe20, .centerCount, none, none⟩,
   ⟨.summary .topoDEq0, .topologyFrontend, none, none⟩]

/-- The `10` active summary cells covering `m = 29`, `d = 1` clean/nonclean,
frontend overflow reductions, and the `B = 18, e2 = 1, a = 1, d ≤ 3` corner. -/
def activeSummaryCells : List CoverageCell :=
  [⟨.summary .m29Outerplanar, .centerCount, some .m29, none⟩,
   ⟨.summary .m29B16K8D5W4, .centerCount, some .m29, none⟩,
   ⟨.summary .topoB151719HConn, .topologyFrontend, none, none⟩,
   ⟨.summary .topoB18M3SGe1HConn, .topologyFrontend, none, none⟩,
   ⟨.summary .topoWrittenConsolidation, .topologyFrontend, none, none⟩,
   ⟨.summary .d1CleanB1516, .singleDeep, some .d1Clean, none⟩,
   ⟨.summary .d1CleanB1719Main, .singleDeep, some .d1Clean, none⟩,
   ⟨.summary .d1CleanB1719Missing3, .singleDeep, some .d1Clean, none⟩,
   ⟨.summary .d1NoncleanB1719All54, .singleDeep, some .d1Nonclean, none⟩,
   ⟨.summary .b18E21A1D13, .frontendCorner, none, none⟩]

/-- All `17` summary-tier cells. -/
def summaryCells : List CoverageCell :=
  impossibleSummaryCells ++ activeSummaryCells

/-- All `175` multi-deep (`m = 30, d ≥ 2`) cells. -/
def multiDeepCells : List CoverageCell :=
  multiDeepCellSpecs.map fun s =>
    ⟨.multiDeep s, .multiDeep, some s.regime, some s⟩

/-- All `185` active cells (`10` active summary + `175` multi-deep). -/
def activeCells : List CoverageCell :=
  activeSummaryCells ++ multiDeepCells

/-- Complete `192`-cell partition table (`7` impossible + `10` active summary +
`175` multi-deep). -/
def all192Cells : List CoverageCell :=
  impossibleSummaryCells ++ activeCells

theorem impossibleSummaryCells_length : impossibleSummaryCells.length = 7 := by
  decide +kernel

theorem activeSummaryCells_length : activeSummaryCells.length = 10 := by
  decide +kernel

theorem summaryCells_length : summaryCells.length = 17 := by
  decide +kernel

theorem multiDeepCellSpecs_length : multiDeepCellSpecs.length = 175 := by
  decide +kernel

theorem activeCells_length : activeCells.length = 185 := by
  decide +kernel

theorem all192Cells_length : all192Cells.length = 192 := by
  decide +kernel

/-- Exact per-boundary-length breakdown of the `175` multi-deep cells:
`B = 15: 13`, `B = 16: 47`, `B = 17: 63`, `B = 18: 40`, `B = 19: 12`. -/
theorem multiDeepCellSpecs_by_B_counts :
    (multiDeepCellSpecs.filter fun s => s.B == 15).length = 13 ∧
    (multiDeepCellSpecs.filter fun s => s.B == 16).length = 47 ∧
    (multiDeepCellSpecs.filter fun s => s.B == 17).length = 63 ∧
    (multiDeepCellSpecs.filter fun s => s.B == 18).length = 40 ∧
    (multiDeepCellSpecs.filter fun s => s.B == 19).length = 12 := by
  decide +kernel

/-- Exact per-regime breakdown of the `175` multi-deep cells:
`d = 2: 77`, `d = 3: 57`, `d = 4: 29`, `d ≥ 5: 12` (`77 + 57 + 29 + 12 = 175`). -/
theorem multiDeepCellSpecs_by_regime_counts :
    (multiDeepCellSpecs.filter fun s => s.regime == .d2).length = 77 ∧
    (multiDeepCellSpecs.filter fun s => s.regime == .d3).length = 57 ∧
    (multiDeepCellSpecs.filter fun s => s.regime == .d4).length = 29 ∧
    (multiDeepCellSpecs.filter fun s => s.regime == .dGe5).length = 12 := by
  decide +kernel

/-- Every `MultiDeepCellSpec` satisfies valid parameter bounds (`B ∈ [15, 19]`,
`2 ≤ d ≤ 6`, `7 ≤ shellK`, `e1 + 2 e2 + a ≤ B`, `c1Max ≤ shellK`, non-empty
`DomainBox`). -/
def checkMultiDeepCellSpecsWellFormed : Bool :=
  multiDeepCellSpecs.all fun s =>
    decide (15 ≤ s.B) && decide (s.B ≤ 19) &&
    decide (2 ≤ s.d) && decide (s.d ≤ 6) &&
    decide (7 ≤ s.shellK) &&
    decide (s.e1 + 2 * s.e2 + s.a ≤ s.B) &&
    decide (s.c1Max + 2 * s.c2 ≤ s.shellK) &&
    !(s.toDomainBox.isEmpty)

theorem checkMultiDeepCellSpecsWellFormed_ok : checkMultiDeepCellSpecsWellFormed = true := by
  decide +kernel

/-- Check that a list has strictly pairwise-distinct elements. -/
def checkDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && checkDistinct xs

private theorem checkDistinct_implies_pairwise {α : Type} [DecidableEq α] :
    ∀ (l : List α), checkDistinct l = true → l.Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      simp only [checkDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
      exact List.Pairwise.cons h.1 (checkDistinct_implies_pairwise xs h.2)

theorem summaryCells_ids_distinct :
    checkDistinct (summaryCells.map CoverageCell.id) = true := by
  decide +kernel

theorem multiDeepCellSpecs_keys_distinct :
    checkDistinct (multiDeepCellSpecs.map MultiDeepCellSpec.key) = true := by
  decide +kernel

/-- Distinct `MultiDeepCellSpec` keys imply pairwise-disjoint `DomainBox`es. -/
theorem multiDeep_boxes_disjoint_of_key_ne {s₁ s₂ : MultiDeepCellSpec}
    (hne : s₁.key ≠ s₂.key) :
    ∀ x : DomainPoint, ¬ (x ∈ s₁.toDomainBox ∧ x ∈ s₂.toDomainBox) := by
  intro x ⟨h1, h2⟩
  rw [DomainBox.mem_iff] at h1 h2
  simp only [MultiDeepCellSpec.toDomainBox, IntInterval.point, IntInterval.mem_iff] at h1 h2
  have hB : s₁.B = s₂.B := by omega
  have hd : s₁.d = s₂.d := by omega
  have he1 : s₁.e1 = s₂.e1 := by omega
  have he2 : s₁.e2 = s₂.e2 := by omega
  have ha : s₁.a = s₂.a := by omega
  have hc2 : s₁.c2 = s₂.c2 := by omega
  have hc1 : s₁.c1Bucket.rank = s₂.c1Bucket.rank := by
    have h1c := h1.2.2.2.2.2.2.2.1
    have h2c := h2.2.2.2.2.2.2.2.1
    cases hb1 : s₁.c1Bucket <;> cases hb2 : s₂.c1Bucket <;>
      simp [hb1, hb2, C1Bucket.interval, C1Bucket.rank] at h1c h2c ⊢ <;> omega
  apply hne
  simp only [MultiDeepCellSpec.key, hB, hd, he1, he2, ha, hc2, hc1]

/-- **Pairwise Disjointness of All `175` Multi-Deep `DomainBox`es**:
no `DomainPoint` can lie in two distinct cells of `multiDeepCellSpecs`. -/
theorem multiDeepCellSpecs_boxes_pairwise_disjoint :
    multiDeepCellSpecs.Pairwise (fun s₁ s₂ =>
      ∀ x : DomainPoint, ¬ (x ∈ s₁.toDomainBox ∧ x ∈ s₂.toDomainBox)) := by
  have hp := checkDistinct_implies_pairwise
    (multiDeepCellSpecs.map MultiDeepCellSpec.key) multiDeepCellSpecs_keys_distinct
  rw [List.pairwise_map] at hp
  exact hp.imp fun hne => multiDeep_boxes_disjoint_of_key_ne hne

/-! #### Concrete Extraction from `D: RadialStrictVoronoiCover 30 radius` -/

noncomputable section

open scoped Classical

/-- Actual Delaunay faces whose three vertices are all deep sites (`DDD` faces). -/
def dddFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => f.val ⊆ DeepSites D)

/-- Count `f` of `DDD` interior deep faces of `D`. -/
def dddFaceCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (dddFaces D).card

/-- Maximum `SOO` fan degree on non-pocket-tip shell sites (`gCore`). -/
def maxCoreFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (ShellSites D \ singlePocketSites D).sup (fanDegree D)

/-- Maximum `SOO` fan degree on single pure-shell pocket tips (`gTip`). -/
def maxTipFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (singlePocketSites D).sup (fanDegree D)

/-- Concrete zero-fan regime extracted from `D` (`bh` iff `zeroFanCount D = 0`). -/
def extractFanRegime {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : FanRegime :=
  if zeroFanCount D = 0 then .bh else .z

/-- Concrete 13-axis `DomainPoint` extracted directly from `D`'s Voronoi graph. -/
def extractDomainPoint {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : DomainPoint where
  m := (D.m : Int)
  B := (D.B : Int)
  K := (shellCount D : Int)
  d := (deepCount D : Int)
  e1 := (singleEarCount D : Int)
  e2 := (quadCapCount D : Int)
  a := (attachedLeafCount D : Int)
  c1 := (singlePocketCount D : Int)
  c2 := (doublePocketCount D : Int)
  gCore := (maxCoreFanDegree D : Int)
  gTip := (maxTipFanDegree D : Int)
  f := (dddFaceCount D : Int)
  regime := extractFanRegime D

theorem dddFaceCount_eq_zero_of_deepCount_le_two {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hd : deepCount D ≤ 2) :
    dddFaceCount D = 0 := by
  unfold dddFaceCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hsub : f.val ⊆ DeepSites D := (Finset.mem_filter.mp hf).2
  have hcard : f.val.card ≤ (DeepSites D).card := Finset.card_le_card hsub
  have hf3 : f.val.card = 3 := f.card
  change (DeepSites D).card ≤ 2 at hd
  omega

theorem dddFaceCount_le_one_of_deepCount_eq_three {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hd : deepCount D = 3) :
    dddFaceCount D ≤ 1 := by
  have hdCard : (DeepSites D).card = 3 := hd
  unfold dddFaceCount
  rw [Finset.card_le_one]
  intro f₁ hf₁ f₂ hf₂
  have h1 : f₁.val ⊆ DeepSites D := (Finset.mem_filter.mp hf₁).2
  have h2 : f₂.val ⊆ DeepSites D := (Finset.mem_filter.mp hf₂).2
  have heq1 : f₁.val = DeepSites D :=
    Finset.eq_of_subset_of_card_le h1 (by rw [f₁.card, hdCard])
  have heq2 : f₂.val = DeepSites D :=
    Finset.eq_of_subset_of_card_le h2 (by rw [f₂.card, hdCard])
  exact Subtype.ext (heq1.trans heq2.symm)

theorem maxTipFanDegree_eq_zero_of_c1_zero {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hc1 : singlePocketCount D = 0) :
    maxTipFanDegree D = 0 := by
  have hempty : singlePocketSites D = ∅ := Finset.card_eq_zero.mp hc1
  simp [maxTipFanDegree, hempty]

/-- Exact `(B, deg(v₀), K - deg(v₀))` predicate identifying the four single-deep
rows handled by the supplementary `d = 1` clean certificate bundle. -/
def isD1CleanMissing3Row (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  ∃ v₀ ∈ DeepSites D,
    (D.B, siteDegree D v₀, shellCount D - siteDegree D v₀) ∈
      ([(17, 9, 3), (17, 9, 2), (18, 8, 3), (19, 5, 5)] : List (Nat × Nat × Nat))

/-- Exact predicate testing whether `D` falls outside all `175` `MultiDeepCellSpec`
domain boxes (so `D` is routed to a frontend overflow or corner cell). -/
def OutsideMultiDeepCells (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  ∀ s ∈ multiDeepCellSpecs, extractDomainPoint D ∉ s.toDomainBox

/-- Concrete geometric predicate associating each `CellId` in the `192`-cell
partition to the exact class of `D: RadialStrictVoronoiCover 30 radius` it owns. -/
def CellApplies (D : RadialStrictVoronoiCover 30 radius) : CellId → Prop
  | .summary .mLe28 => D.m ≤ 28
  | .summary .m29BLe14 => D.m = 29 ∧ D.B ≤ 14
  | .summary .m29BEq15 => D.m = 29 ∧ D.B = 15
  | .summary .m29Outerplanar =>
      RegimeM29 D ∧ ¬ (D.B = 16 ∧ deepCount D = 5 ∧ dddFaceCount D = 4)
  | .summary .m29B16K8D5W4 =>
      RegimeM29 D ∧ D.B = 16 ∧ deepCount D = 5 ∧ dddFaceCount D = 4
  | .summary .m29BGe19 => D.m = 29 ∧ 19 ≤ D.B
  | .summary .m30BLe14 => D.m = 30 ∧ D.B ≤ 14
  | .summary .m30BGe20 => D.m = 30 ∧ 20 ≤ D.B
  | .summary .topoDEq0 => deepCount D = 0
  | .summary .d1CleanB1516 => RegimeD1Clean D ∧ (D.B = 15 ∨ D.B = 16)
  | .summary .d1CleanB1719Main =>
      RegimeD1Clean D ∧ D.B ∈ ({17, 18, 19} : Finset ℕ) ∧ ¬ isD1CleanMissing3Row D
  | .summary .d1CleanB1719Missing3 =>
      RegimeD1Clean D ∧ D.B ∈ ({17, 18, 19} : Finset ℕ) ∧ isD1CleanMissing3Row D
  | .summary .d1NoncleanB1719All54 =>
      RegimeD1Nonclean D ∧ D.B ∈ ({17, 18, 19} : Finset ℕ) ∧
      ¬ (D.B = 18 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 1)
  | .summary .b18E21A1D13 =>
      D.m = 30 ∧ D.B = 18 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 1 ∧
      1 ≤ deepCount D ∧ deepCount D ≤ 3 ∧
      (deepCount D = 1 ∨ OutsideMultiDeepCells D)
  | .summary .topoB151719HConn =>
      (RegimeD1Nonclean D ∧ (D.B = 15 ∨ D.B = 16)) ∨
      (D.m = 30 ∧ 2 ≤ deepCount D ∧ D.B ≠ 18 ∧ OutsideMultiDeepCells D ∧
        maxCoreFanDegree D ≤ gReqByB D.B ∧ maxTipFanDegree D ≤ gReqByB D.B ∧
        dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D))
  | .summary .topoB18M3SGe1HConn =>
      D.m = 30 ∧ 2 ≤ deepCount D ∧ D.B = 18 ∧ OutsideMultiDeepCells D ∧
      ¬ (quadCapCount D = 1 ∧ attachedLeafCount D = 1 ∧ deepCount D ≤ 3)
  | .summary .topoWrittenConsolidation =>
      D.m = 30 ∧ 2 ≤ deepCount D ∧ D.B ≠ 18 ∧ OutsideMultiDeepCells D ∧
      ¬ (maxCoreFanDegree D ≤ gReqByB D.B ∧ maxTipFanDegree D ≤ gReqByB D.B ∧
        dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D))
  | .multiDeep s => extractDomainPoint D ∈ s.toDomainBox

/-- Regime compatibility predicate: a cell tagged with `some r` only fires on
covers whose structural regime equals `r`. -/
def CellRegimeCompatible (r : ResidualStructuralRegime) (c : CoverageCell) : Prop :=
  match c.regime with
  | none => True
  | some rc => rc = r

/-- All `7` impossible summary cells are unconditionally empty for every
prepared strict competitor `D` satisfying `ResidualTarget D`. -/
theorem impossible_cells_empty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    ∀ c ∈ impossibleSummaryCells, ¬ CellApplies D c.id := by
  have hvalid := extractK1GraphParams_valid D hT
  have hcore := extracted_core_invariants D hT
  intro c hc hApp
  simp only [impossibleSummaryCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [CellApplies] at hApp
    rcases hT.2.2.1 with h | h <;> omega
  · dsimp [CellApplies] at hApp
    have hB := hT.2.2.2.1 hApp.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h <;> omega
  · dsimp [CellApplies] at hApp
    have hB := hT.2.2.2.1 hApp.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h <;> omega
  · dsimp [CellApplies] at hApp
    have hB := hT.2.2.2.1 hApp.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h <;> omega
  · dsimp [CellApplies] at hApp
    have hB := hT.2.2.2.2 hApp.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h | h | h <;> omega
  · dsimp [CellApplies] at hApp
    have hB := hT.2.2.2.2 hApp.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h | h | h <;> omega
  · dsimp [CellApplies] at hApp
    have h1 : 1 ≤ deepCount D := hcore.2.1
    omega

private theorem classifyRegime_eq_of_in {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) {r : ResidualStructuralRegime}
    (hr : InStructuralRegime D r) :
    classifyRegime D = r :=
  DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.structural_regime_exclusive D (classifyRegime_sound D hT) hr

private theorem multiDeep_regime_eq_of_mem {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) {s : MultiDeepCellSpec}
    (hs : s ∈ multiDeepCellSpecs) (hmem : extractDomainPoint D ∈ s.toDomainBox) :
    s.regime = classifyRegime D := by
  have hwf := List.all_eq_true.mp checkMultiDeepCellSpecsWellFormed_ok s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  rw [DomainBox.mem_iff] at hmem
  simp only [MultiDeepCellSpec.toDomainBox, IntInterval.point, IntInterval.mem_iff,
    extractDomainPoint] at hmem
  have hm30 : D.m = 30 := by omega
  have hd_eq : deepCount D = s.d := by omega
  have hd_lo : 2 ≤ s.d := hwf.1.1.1.1.1.2
  have hcons := DiskCovering.N30.Lower.Geometry.DeepGraphClassification.residual_graph_conservation D hT
  have hsum : D.m = D.B + shellCount D + deepCount D := hcons.1
  have hk7 : 7 ≤ shellCount D := hcons.2.2.1
  unfold MultiDeepCellSpec.regime
  by_cases hd2 : s.d = 2
  · simp only [hd2, beq_self_eq_true, ↓reduceIte]
    have hreg : InStructuralRegime D .d2 :=
      ⟨hm30, by omega, hk7, by omega⟩
    exact (classifyRegime_eq_of_in hT hreg).symm
  · have hd2b : (s.d == 2) = false := beq_false_of_ne hd2
    simp only [hd2b, Bool.false_eq_true, ↓reduceIte]
    by_cases hd3 : s.d = 3
    · simp only [hd3, beq_self_eq_true, ↓reduceIte]
      have hreg : InStructuralRegime D .d3 :=
        ⟨hm30, by omega, hk7, by omega⟩
      exact (classifyRegime_eq_of_in hT hreg).symm
    · have hd3b : (s.d == 3) = false := beq_false_of_ne hd3
      simp only [hd3b, Bool.false_eq_true, ↓reduceIte]
      by_cases hd4 : s.d = 4
      · simp only [hd4, beq_self_eq_true, ↓reduceIte]
        have hreg : InStructuralRegime D .d4 :=
          ⟨hm30, by omega, hk7, by omega⟩
        exact (classifyRegime_eq_of_in hT hreg).symm
      · have hd4b : (s.d == 4) = false := beq_false_of_ne hd4
        simp only [hd4b, Bool.false_eq_true, ↓reduceIte]
        have h5 : 5 ≤ deepCount D := by omega
        have hreg : InStructuralRegime D .dGe5 := by
          have hB30 := hT.2.2.2.2 hm30
          have hB_in : D.B ∈ ({15, 16, 17, 18} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hB30 ⊢
            rcases hB30 with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · omega
          have hd8 : deepCount D ≤ 8 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in
            rcases hB_in with h | h | h | h <;> omega
          exact ⟨hm30, h5, hd8, hk7, hB_in⟩
        exact (classifyRegime_eq_of_in hT hreg).symm

private theorem multiDeep_or_frontend_cell (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D) :
    ∃ c ∈ activeCells, CellApplies D c.id ∧ CellRegimeCompatible (classifyRegime D) c := by
  by_cases hex : ∃ s ∈ multiDeepCellSpecs, extractDomainPoint D ∈ s.toDomainBox
  · obtain ⟨s, hs, hmem⟩ := hex
    refine ⟨⟨.multiDeep s, .multiDeep, some s.regime, some s⟩, ?_, hmem, ?_⟩
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    · exact multiDeep_regime_eq_of_mem hT hs hmem
  · have hout : OutsideMultiDeepCells D := by
      intro s hs hmem
      exact hex ⟨s, hs, hmem⟩
    by_cases hB18 : D.B = 18
    · by_cases hcor : quadCapCount D = 1 ∧ attachedLeafCount D = 1 ∧ deepCount D ≤ 3
      · refine ⟨⟨.summary .b18E21A1D13, .frontendCorner, none, none⟩, ?_, ?_, trivial⟩
        · exact List.mem_append_left _ (by simp [activeSummaryCells])
        · exact ⟨hm30, hB18, hcor.1, hcor.2.1, by omega, hcor.2.2, Or.inr hout⟩
      · refine ⟨⟨.summary .topoB18M3SGe1HConn, .topologyFrontend, none, none⟩, ?_, ?_, trivial⟩
        · exact List.mem_append_left _ (by simp [activeSummaryCells])
        · exact ⟨hm30, hd2, hB18, hout, hcor⟩
    · by_cases hfe : maxCoreFanDegree D ≤ gReqByB D.B ∧ maxTipFanDegree D ≤ gReqByB D.B ∧
          dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D)
      · refine ⟨⟨.summary .topoB151719HConn, .topologyFrontend, none, none⟩, ?_, ?_, trivial⟩
        · exact List.mem_append_left _ (by simp [activeSummaryCells])
        · exact Or.inr ⟨hm30, hd2, hB18, hout, hfe.1, hfe.2.1, hfe.2.2⟩
      · refine ⟨⟨.summary .topoWrittenConsolidation, .topologyFrontend, none, none⟩, ?_, ?_, trivial⟩
        · exact List.mem_append_left _ (by simp [activeSummaryCells])
        · exact ⟨hm30, hd2, hB18, hout, hfe⟩

/-- **Exact Legal Parameter Partition Theorem (`legal_params_covered_by_regimes`)**:
directly from `VoronoiGraphExtraction.extractK1GraphParams_valid` and
`VoronoiGraphExtraction.structural_regime_partition`, EVERY strict competitor
`D: RadialStrictVoronoiCover 30 radius` with `ResidualTarget D`:
1. extracts valid `K1GraphParams`,
2. lies in its exact structural regime `classifyRegime D`,
3. violates all `7` impossible summary cells, AND
4. satisfies at least one active cell `c ∈ activeCells` (`⊆ all192Cells`)
   compatible with `classifyRegime D`. -/
theorem legal_params_covered_by_regimes (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    ValidK1Params (extractK1GraphParams D) ∧
    InStructuralRegime D (classifyRegime D) ∧
    (∀ c ∈ impossibleSummaryCells, ¬ CellApplies D c.id) ∧
    (∃ c ∈ activeCells, CellApplies D c.id ∧ CellRegimeCompatible (classifyRegime D) c) := by
  refine ⟨extractK1GraphParams_valid D hT, classifyRegime_sound D hT,
    impossible_cells_empty D hT, ?_⟩
  rcases structural_regime_partition D hT with h | h | h | h | h | h | h
  · -- RegimeM29
    have hcl := classifyRegime_eq_of_in hT (r := .m29) h
    by_cases hw4 : D.B = 16 ∧ deepCount D = 5 ∧ dddFaceCount D = 4
    · refine ⟨⟨.summary .m29B16K8D5W4, .centerCount, some .m29, none⟩,
        List.mem_append_left _ (by simp [activeSummaryCells]), ⟨h, hw4⟩, hcl.symm⟩
    · refine ⟨⟨.summary .m29Outerplanar, .centerCount, some .m29, none⟩,
        List.mem_append_left _ (by simp [activeSummaryCells]), ⟨h, hw4⟩, hcl.symm⟩
  · -- RegimeD1Clean
    have hcl := classifyRegime_eq_of_in hT (r := .d1Clean) h
    have hB30 := hT.2.2.2.2 h.1
    by_cases h1516 : D.B = 15 ∨ D.B = 16
    · refine ⟨⟨.summary .d1CleanB1516, .singleDeep, some .d1Clean, none⟩,
        List.mem_append_left _ (by simp [activeSummaryCells]), ⟨h, h1516⟩, hcl.symm⟩
    · have h1719 : D.B ∈ ({17, 18, 19} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB30 ⊢
        rcases hB30 with hb | hb | hb | hb | hb
        · exact (h1516 (Or.inl hb)).elim
        · exact (h1516 (Or.inr hb)).elim
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr hb)
      by_cases hm3 : isD1CleanMissing3Row D
      · refine ⟨⟨.summary .d1CleanB1719Missing3, .singleDeep, some .d1Clean, none⟩,
          List.mem_append_left _ (by simp [activeSummaryCells]), ⟨h, h1719, hm3⟩, hcl.symm⟩
      · refine ⟨⟨.summary .d1CleanB1719Main, .singleDeep, some .d1Clean, none⟩,
          List.mem_append_left _ (by simp [activeSummaryCells]), ⟨h, h1719, hm3⟩, hcl.symm⟩
  · -- RegimeD1Nonclean
    have hcl := classifyRegime_eq_of_in hT (r := .d1Nonclean) h
    have hB30 := hT.2.2.2.2 h.1
    by_cases h1516 : D.B = 15 ∨ D.B = 16
    · refine ⟨⟨.summary .topoB151719HConn, .topologyFrontend, none, none⟩,
        List.mem_append_left _ (by simp [activeSummaryCells]), Or.inl ⟨h, h1516⟩, trivial⟩
    · have h1719 : D.B ∈ ({17, 18, 19} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB30 ⊢
        rcases hB30 with hb | hb | hb | hb | hb
        · exact (h1516 (Or.inl hb)).elim
        · exact (h1516 (Or.inr hb)).elim
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr hb)
      by_cases hcor : D.B = 18 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 1
      · have hd1 : deepCount D = 1 := h.2.1
        refine ⟨⟨.summary .b18E21A1D13, .frontendCorner, none, none⟩,
          List.mem_append_left _ (by simp [activeSummaryCells]),
          ⟨h.1, hcor.1, hcor.2.1, hcor.2.2, by omega, by omega, Or.inl hd1⟩, trivial⟩
      · refine ⟨⟨.summary .d1NoncleanB1719All54, .singleDeep, some .d1Nonclean, none⟩,
          List.mem_append_left _ (by simp [activeSummaryCells]),
          ⟨h, h1719, hcor⟩, hcl.symm⟩
  · -- RegimeD2
    exact multiDeep_or_frontend_cell D hT h.1 (by have := h.2.1; omega)
  · -- RegimeD3
    exact multiDeep_or_frontend_cell D hT h.1 (by have := h.2.1; omega)
  · -- RegimeD4
    exact multiDeep_or_frontend_cell D hT h.1 (by have := h.2.1; omega)
  · -- RegimeDGe5
    exact multiDeep_or_frontend_cell D hT h.1 (by have := h.2.1; omega)

end

/-! ### Section 4: Master Coverage Completeness Checker & Dispatch Interface -/

/-- Certified verification kernel responsible for discharging a cell or sub-box. -/
inductive WitnessKernel where
  | centerCount
  | frontend
  | oneDeepRing
  | k4Flow
  | k3Weighted
  | k3TwoDeep
  | k3Tree
  | k5Obstruction
  | candidateExit
  deriving DecidableEq, Repr

/-- Certificate record binding a cell in the `192`-cell partition to its
discharging verification kernel(s) and, for multi-deep cells, an explicit list
of `DomainBox` sub-domains covering `spec.toDomainBox`. -/
structure CellCertificate where
  cellId : CellId
  primaryKernel : WitnessKernel
  subBoxes : List (DomainBox × WitnessKernel)
  deriving DecidableEq, Repr

/-- Check that a single `CellCertificate` validly covers `c: CoverageCell`. -/
def checkCellCertificate (c : CoverageCell) (cert : CellCertificate) : Bool :=
  decide (cert.cellId = c.id) &&
  match c.multiDeepSpec with
  | none => true
  | some spec =>
      !cert.subBoxes.isEmpty &&
      checkBoxUnionCovers spec.toDomainBox (cert.subBoxes.map Prod.fst)

/-- Order-independent completeness checker over all `185` active cells in the
`192`-cell partition (the remaining `7` cells are proved impossible by
`impossible_cells_empty`). -/
def checkDomainPartitionComplete (certs : List CellCertificate) : Bool :=
  activeCells.all fun c => certs.any fun cert => checkCellCertificate c cert

/-- Linear-time aligned completeness checker for certificate lists ordered to
match `activeCells`. -/
def checkCellListAligned : List CoverageCell → List CellCertificate → Bool
  | [], [] => true
  | c :: cs, cert :: certs => checkCellCertificate c cert && checkCellListAligned cs certs
  | _, _ => false

/-- Linear-time aligned partition completeness checker (`O(185)` kernel steps). -/
def checkDomainPartitionAligned (certs : List CellCertificate) : Bool :=
  checkCellListAligned activeCells certs

private theorem checkCellListAligned_implies_all :
    ∀ (cs : List CoverageCell) (certs : List CellCertificate),
      checkCellListAligned cs certs = true →
      ∀ c ∈ cs, ∃ cert ∈ certs, checkCellCertificate c cert = true
  | [], [], _, _, hc => by cases hc
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | c :: cs, cert :: certs, h, c', hc' => by
      simp only [checkCellListAligned, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hmem
      · exact ⟨cert, by simp, h.1⟩
      · obtain ⟨cert', hcert', hok⟩ := checkCellListAligned_implies_all cs certs h.2 c' hmem
        exact ⟨cert', List.mem_cons_of_mem cert hcert', hok⟩

theorem checkDomainPartitionAligned_implies_complete {certs : List CellCertificate}
    (h : checkDomainPartitionAligned certs = true) :
    checkDomainPartitionComplete certs = true := by
  unfold checkDomainPartitionComplete
  rw [List.all_eq_true]
  intro c hc
  rw [List.any_eq_true]
  exact checkCellListAligned_implies_all activeCells certs h c hc

/-- **Master Coverage Dispatch Interface (`no_strict_cover_of_certified_cells`)**:
given any finite list of cell certificates `certs` passing the computable
completeness check `checkDomainPartitionComplete certs = true`, together with:
1. `hSummary`: refutation of each certified active summary cell (`10` cells),
2. `hMultiDeep`: refutation of each certified multi-deep sub-box `(spec, box, kernel)`
   with the `21` `B = 16, K = 10, d = 4` candidate leaves automatically excluded
   via `Frontend.CandidateExit.candidate_leaf_excluded`,
proves `NoStrictCover 30 radius` directly in the Lean kernel. -/
theorem no_strict_cover_of_certified_cells
    (certs : List CellCertificate)
    (hComplete : checkDomainPartitionComplete certs = true)
    (hSummary : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ c ∈ activeSummaryCells, CellApplies D c.id →
      ∀ cert ∈ certs, cert.cellId = c.id → False)
    (hMultiDeep : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs,
      ∀ cert ∈ certs, cert.cellId = CellId.multiDeep spec →
      ∀ sb ∈ cert.subBoxes, extractDomainPoint D ∈ sb.1 → False) :
    NoStrictCover 30 radius := by
  have hAll := List.all_eq_true.mp hComplete
  have hRefuteAny : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) → False := by
    intro D hT hNoCand
    obtain ⟨_, _, _, ⟨c, hcAct, hcApp, _⟩⟩ := legal_params_covered_by_regimes D hT
    obtain ⟨cert, hcertMem, hcertOk⟩ := List.any_eq_true.mp (hAll c hcAct)
    unfold checkCellCertificate at hcertOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcertOk
    rcases List.mem_append.mp hcAct with hcSum | hcMd
    · exact hSummary D hT c hcSum hcApp cert hcertMem hcertOk.1
    · unfold multiDeepCells at hcMd
      rw [List.mem_map] at hcMd
      obtain ⟨spec, hspec, rfl⟩ := hcMd
      simp only [Bool.and_eq_true] at hcertOk
      have hcov : checkBoxUnionCovers spec.toDomainBox (cert.subBoxes.map Prod.fst) = true :=
        hcertOk.2.2
      obtain ⟨bx, hbxMem, hxIn⟩ := checkBoxUnionCovers_sound hcov (extractDomainPoint D) hcApp
      rw [List.mem_map] at hbxMem
      obtain ⟨sb, hsbMem, rfl⟩ := hbxMem
      exact hMultiDeep D hT hNoCand spec hspec cert hcertMem hcertOk.1 sb hsbMem hxIn
  exact no_strict_cover_of_structural_regimes
    (fun D hT _ => hRefuteAny D hT (fun hB k hM => candidate_leaf_excluded k D hB hM))
    (fun D hT _ => hRefuteAny D hT (fun hB k hM => candidate_leaf_excluded k D hB hM))
    (fun D hT _ => hRefuteAny D hT (fun hB k hM => candidate_leaf_excluded k D hB hM))
    (fun D hT _ => hRefuteAny D hT (fun hB k hM => candidate_leaf_excluded k D hB hM))
    (fun D hT _ => hRefuteAny D hT (fun hB k hM => candidate_leaf_excluded k D hB hM))
    (fun D hT _ hNoCand => hRefuteAny D hT hNoCand)
    (fun D hT _ => hRefuteAny D hT (fun hB k hM => candidate_leaf_excluded k D hB hM))

/-- Structured per-kernel refutation bundle routing every certified active cell
and multi-deep sub-box to its verification kernel (`Frontend`, `OneDeepRing`,
`K4`, `K3-A`, `K3-B`, `K3-Tree`, `K5`), with center-count cells and all `21`
candidate leaves handled automatically. -/
structure KernelDispatch (certs : List CellCertificate) where
  refuteFrontendSummary : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ c ∈ activeSummaryCells, CellApplies D c.id →
    (∃ cert ∈ certs, cert.cellId = c.id ∧ cert.primaryKernel = .frontend) → False
  refuteFrontendSubBox : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
    (∃ cert ∈ certs, cert.cellId = .multiDeep spec ∧ (box, .frontend) ∈ cert.subBoxes) → False
  refuteOneDeepRing : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ c ∈ activeSummaryCells, CellApplies D c.id →
    (∃ cert ∈ certs, cert.cellId = c.id ∧ cert.primaryKernel = .oneDeepRing) → False
  refuteK4Summary : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ c ∈ activeSummaryCells, CellApplies D c.id →
    (∃ cert ∈ certs, cert.cellId = c.id ∧ cert.primaryKernel = .k4Flow) → False
  refuteK4SubBox : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
    (∃ cert ∈ certs, cert.cellId = .multiDeep spec ∧ (box, .k4Flow) ∈ cert.subBoxes) → False
  refuteK3Weighted : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
    (∃ cert ∈ certs, cert.cellId = .multiDeep spec ∧ (box, .k3Weighted) ∈ cert.subBoxes) → False
  refuteK3TwoDeep : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
    (∃ cert ∈ certs, cert.cellId = .multiDeep spec ∧ (box, .k3TwoDeep) ∈ cert.subBoxes) → False
  refuteK3Tree : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
    ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
    (∃ cert ∈ certs, cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False
  refuteK5Obstruction : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
    (∃ cert ∈ certs, cert.cellId = .multiDeep spec ∧ (box, .k5Obstruction) ∈ cert.subBoxes) → False

/-- Computable kernel-tag admissibility check for `KernelDispatch`:
summary cells use only `.frontend`, `.oneDeepRing`, or `.k4Flow`; multi-deep
sub-boxes use only `.frontend`, `.k4Flow`, `.k3Weighted`, `.k3TwoDeep`,
`.k3Tree`, or `.k5Obstruction`. -/
def checkDispatchKernelTags (certs : List CellCertificate) : Bool :=
  certs.all fun cert =>
    let primOk : Bool :=
      match cert.primaryKernel with
      | .frontend | .oneDeepRing | .k4Flow => true
      | _ => false
    let subOk : Bool :=
      cert.subBoxes.all fun sb =>
        match sb.2 with
        | .frontend | .k4Flow | .k3Weighted | .k3TwoDeep | .k3Tree | .k5Obstruction => true
        | _ => false
    primOk && subOk

/-- **Kernel-Dispatched Kernel-Dispatched Completeness Theorem**:
given `checkDomainPartitionComplete certs = true`, `checkDispatchKernelTags certs = true`,
and a `KernelDispatch certs` refutation bundle, proves `NoStrictCover 30 radius`. -/
theorem no_strict_cover_of_kernel_dispatch
    (certs : List CellCertificate)
    (hComplete : checkDomainPartitionComplete certs = true)
    (hTags : checkDispatchKernelTags certs = true)
    (hd : KernelDispatch certs) :
    NoStrictCover 30 radius := by
  have hAllTags := List.all_eq_true.mp hTags
  refine no_strict_cover_of_certified_cells certs hComplete ?_ ?_
  · intro D hT c hc hApp cert hcert hid
    have ht := hAllTags cert hcert
    simp only [Bool.and_eq_true] at ht
    cases hk : cert.primaryKernel with
    | frontend => exact hd.refuteFrontendSummary D hT c hc hApp ⟨cert, hcert, hid, hk⟩
    | oneDeepRing => exact hd.refuteOneDeepRing D hT c hc hApp ⟨cert, hcert, hid, hk⟩
    | k4Flow => exact hd.refuteK4Summary D hT c hc hApp ⟨cert, hcert, hid, hk⟩
    | centerCount | k3Weighted | k3TwoDeep | k3Tree | k5Obstruction | candidateExit =>
        simp [hk] at ht
  · intro D hT hNoCand spec hspec cert hcert hid sb hsb hIn
    have ht := hAllTags cert hcert
    simp only [Bool.and_eq_true, List.all_eq_true] at ht
    have hsbTag := ht.2 sb hsb
    rcases sb with ⟨box, k⟩
    cases k with
    | frontend => exact hd.refuteFrontendSubBox D hT spec hspec box hIn ⟨cert, hcert, hid, hsb⟩
    | k4Flow => exact hd.refuteK4SubBox D hT spec hspec box hIn ⟨cert, hcert, hid, hsb⟩
    | k3Weighted => exact hd.refuteK3Weighted D hT spec hspec box hIn ⟨cert, hcert, hid, hsb⟩
    | k3TwoDeep => exact hd.refuteK3TwoDeep D hT spec hspec box hIn ⟨cert, hcert, hid, hsb⟩
    | k3Tree => exact hd.refuteK3Tree D hT hNoCand spec hspec box hIn ⟨cert, hcert, hid, hsb⟩
    | k5Obstruction => exact hd.refuteK5Obstruction D hT spec hspec box hIn ⟨cert, hcert, hid, hsb⟩
    | centerCount | oneDeepRing | candidateExit => simp at hsbTag

/-! ### Section 5: Pure-Kernel `decide +kernel` Sanity Verifications -/

/-- Canonical `185`-entry partition skeleton certifying structural completeness
of the active cell list. -/
def canonicalActivePartitionCerts : List CellCertificate :=
  activeCells.map fun c =>
    match c.multiDeepSpec with
    | none =>
        let k : WitnessKernel :=
          match c.tier with
          | .singleDeep => .oneDeepRing
          | .centerCount => .k4Flow
          | _ => .frontend
        ⟨c.id, k, []⟩
    | some spec =>
        ⟨c.id, .k4Flow, [(spec.toDomainBox, .k4Flow)]⟩

theorem canonicalActivePartition_aligned_ok :
    checkDomainPartitionAligned canonicalActivePartitionCerts = true := by
  decide +kernel

theorem canonicalActivePartition_complete_ok :
    checkDomainPartitionComplete canonicalActivePartitionCerts = true :=
  checkDomainPartitionAligned_implies_complete canonicalActivePartition_aligned_ok

theorem canonicalActivePartition_tags_ok :
    checkDispatchKernelTags canonicalActivePartitionCerts = true := by
  decide +kernel

/-- Representative multi-axis complementary box-union test (`B = 17, d = 3, c1 = 1`):
`g_max ≤ 2` box union `{gCore ≥ 3} ∪ {gTip ≥ 3}` from `flowSliceToDomainBoxes`
with `gThrPrice = 3` covers the full `[0, 4] × [1, 4] × [0, 1] × {bh, z}` cell
exactly in both directions. -/
def sampleB17D3C1Parent : DomainBox :=
  (⟨17, 3, 0, 0, 0, 0, .one, 5⟩ : MultiDeepCellSpec).toDomainBox

def sampleB17D3C1Children : List DomainBox :=
  flowSliceToDomainBoxes sampleB17D3C1Parent 2 2 0 0 1 1 true ++
  flowSliceToDomainBoxes sampleB17D3C1Parent 4 4 3 0 1 1 true

theorem sampleB17D3C1_exact_union_ok :
    checkBoxUnionExact sampleB17D3C1Parent sampleB17D3C1Children = true := by
  decide +kernel

/-- Duplicate-cover non-inflation test: repeating `{gCore ≤ 2}` twice does NOT
cover `[0, 4]`. -/
def sampleDuplicateGapChildren : List DomainBox :=
  flowSliceToDomainBoxes sampleB17D3C1Parent 2 2 0 0 1 1 true ++
  flowSliceToDomainBoxes sampleB17D3C1Parent 2 2 0 0 1 1 true

theorem sampleDuplicateGap_rejected_ok :
    checkBoxUnionCovers sampleB17D3C1Parent sampleDuplicateGapChildren = false := by
  decide +kernel

/-- Representative `BH ∪ Z` and `f = 0 ∪ f ∈ [1, 2]` multi-axis split test
(`B = 16, d = 4, c1 = 0`). -/
def sampleB16D4C0Parent : DomainBox :=
  (⟨16, 4, 0, 0, 0, 0, .zero, 5⟩ : MultiDeepCellSpec).toDomainBox

def sampleB16D4C0Children : List DomainBox :=
  flowSliceToDomainBoxes sampleB16D4C0Parent 3 0 0 0 0 0 false ++
  flowSliceToDomainBoxes sampleB16D4C0Parent 3 0 0 0 0 2 false ++
  flowSliceToDomainBoxes sampleB16D4C0Parent 3 0 0 1 2 1 false

theorem sampleB16D4C0_exact_union_ok :
    checkBoxUnionExact sampleB16D4C0Parent sampleB16D4C0Children = true := by
  decide +kernel

/-- Representative complement-peel partition test (`peeled ⊔ excl = parent` and
all excluded tuples covered by two receiver lists). -/
def sampleCoreParent : List (Nat × Nat × Nat) :=
  [(0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 3, 3), (0, 3, 4), (0, 4, 4)]

def sampleCorePeeled : List (Nat × Nat × Nat) :=
  [(0, 2, 2), (0, 2, 4), (0, 4, 4)]

def sampleCoreExcl : List (Nat × Nat × Nat) :=
  [(0, 2, 3), (0, 3, 3), (0, 3, 4)]

def sampleCoreReceivers : List (List (Nat × Nat × Nat)) :=
  [[(0, 2, 3), (0, 3, 3)], [(0, 3, 4)]]

theorem sampleCorePeel_ok :
    checkExactDisjointPeel sampleCoreParent sampleCorePeeled sampleCoreExcl = true ∧
    checkPeelPartition sampleCoreParent sampleCoreExcl sampleCoreReceivers = true := by
  decide +kernel

/-- Representative `d = 2` canonical-bucket symmetric partition test
(mirror-closed parent covered by disjoint canonical `gX ≤ gY` parts). -/
def sampleD2ReqBuckets : List D2Bucket :=
  [⟨4, 5, 5, 8, 1, 2⟩, ⟨4, 5, 5, 8, 2, 1⟩, ⟨4, 5, 5, 8, 2, 2⟩,
   ⟨4, 5, 6, 7, 0, 2⟩, ⟨4, 5, 6, 7, 2, 0⟩]

def sampleD2CanonicalParts : List (List D2Bucket) :=
  [[⟨4, 5, 5, 8, 1, 2⟩, ⟨4, 5, 5, 8, 2, 2⟩],
   [⟨4, 5, 6, 7, 0, 2⟩]]

theorem sampleD2CanonicalPartition_ok :
    checkD2CanonicalPartition sampleD2ReqBuckets sampleD2CanonicalParts = true := by
  decide +kernel

/-- Representative `d = 3` coordinate `g_bounds` box-union test across a
3-coordinate slice with one ear tip (`isTip = [false, true, false]`, `gMax = 3`). -/
def sampleD3TipFlags : List Bool := [false, true, false]

def sampleD3GBoundSlices : List (List GBoundConstraint) :=
  [[⟨0, 0, 1⟩],
   [⟨0, 2, 3⟩, ⟨1, 1, 2⟩],
   [⟨0, 2, 3⟩, ⟨1, 3, 3⟩]]

theorem sampleD3GBoundsCover_ok :
    checkD3GBoundsCover sampleD3TipFlags 3 sampleD3GBoundSlices = true := by
  decide +kernel

/-- Exact zero-fan immunity sanity checks matching the `(B, K, gMax)` table:
`(B = 18, K = 10, gMax = 2)` is immune (`max_n0 = 1`), whereas
`(B = 17, K = 11, gMax = 2)` and `(B = 18, K = 10, gMax = 3)` are NOT immune. -/
theorem sampleNo00Immunity_ok :
    checkNo00Immune 10 18 2 = true ∧
    checkNo00Immune 11 17 2 = false ∧
    checkNo00Immune 10 18 3 = false := by
  decide +kernel

end DiskCovering.N30.Lower.Combinatorics.CoveragePartition
