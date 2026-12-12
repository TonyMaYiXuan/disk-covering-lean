module

public import DiskCovering.N20.Root.System
public import DiskCovering.N20.Root.Data
public import DiskCovering.N20.Lower.Candidate.CoordinateRows
public import DiskCovering.N20.Lower.Candidate.IsolationData
public import DiskCovering.N20.Lower.Candidate.AnchorBall
public import DiskCovering.N20.Lower.Candidate.LocalBoxes
public import DiskCovering.N20.Lower.NativeKernel
meta import DiskCovering.N20.Root.System
meta import DiskCovering.N20.Root.Data
meta import DiskCovering.N20.Lower.Candidate.CoordinateRows
meta import DiskCovering.N20.Lower.Candidate.IsolationData
meta import DiskCovering.N20.Lower.Candidate.AnchorBall
meta import DiskCovering.N20.Lower.Candidate.LocalBoxes
meta import DiskCovering.N20.Lower.NativeKernel

@[expose] public section

/-! Binding candidate isolation to the actual 198-coordinate root box.

The same input vector supplies positions, 83 stresses, 12 multipliers, and
the radius square.  The matrix and all 102 LOCAL angular boxes are literal
inputs checked by pure finite arithmetic.  Root existence is intentionally
not inferred from the presence of a midpoint: the theorems consume the
equations and box membership established by `Root`.
-/

namespace DiskCovering.N20.Lower.Candidate.ActualCandidate
open Geometry.Basic (sqNorm vsub)

open scoped BigOperators Matrix
open Exact.Interval
open Geometry.UnitDiskVoronoi

set_option maxRecDepth 100000

def rootBox (i : Root.Index) : Bounds :=
  ⟨Root.Data.midpoint i - Root.Data.tinyRadius,
    Root.Data.midpoint i + Root.Data.tinyRadius⟩

def InTinyBox (x : Root.Vector) : Prop := ∀ i, Contains (rootBox i) (x i)

def nodeBounds (v : Root.Vertex) (axis : Fin 2) : Bounds :=
  if hv : v.val = 0 then pointBounds (if axis.val = 0 then 1 else 0)
  else rootBox (Root.freeIndex v hv axis)

def weightBounds (e : Root.Rod) : Bounds := rootBox (Root.weightIndex e)
def multiplierBounds (a : Root.Anchor) : Bounds := rootBox (Root.anchorWeightIndex a)

theorem nodeBounds_contains (x : Root.Vector) (hx : InTinyBox x)
    (v : Root.Vertex) (axis : Fin 2) :
    Contains (nodeBounds v axis) (Root.nodeCoordinate x v axis) := by
  by_cases hv : v.val = 0
  · by_cases ha : axis.val = 0
    · simp [nodeBounds, Root.nodeCoordinate, hv, ha, pointBounds, Contains]
    · simp [nodeBounds, Root.nodeCoordinate, hv, ha, pointBounds, Contains]
  · simpa [nodeBounds, Root.nodeCoordinate, hv] using
      hx (Root.freeIndex v hv axis)

private abbrev NK := DiskCovering.N20.Lower.NativeKernel.Bounds

private def toBounds (b : DiskCovering.N20.Lower.NativeKernel.Bounds) : Bounds :=
  ⟨b.1, b.2⟩

private def ofBounds (b : Bounds) : DiskCovering.N20.Lower.NativeKernel.Bounds :=
  (b.lo, b.hi)

private theorem toBounds_ofBounds (b : Bounds) : toBounds (ofBounds b) = b := rfl

private theorem toBounds_addB (a b : NK) :
    toBounds (DiskCovering.N20.Lower.NativeKernel.addB a b) =
      addBounds (toBounds a) (toBounds b) := rfl

private theorem toBounds_negB (a : NK) :
    toBounds (DiskCovering.N20.Lower.NativeKernel.negB a) =
      negBounds (toBounds a) := rfl

private theorem toBounds_subB (a b : NK) :
    toBounds (DiskCovering.N20.Lower.NativeKernel.subB a b) =
      subBounds (toBounds a) (toBounds b) := rfl

private theorem toBounds_mulB (a b : NK) :
    toBounds (DiskCovering.N20.Lower.NativeKernel.mulB a b) =
      mulBounds (toBounds a) (toBounds b) := rfl

private theorem toBounds_scaleB (a : NK) (q : ℚ) :
    toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB a q) =
      scaleBounds (toBounds a) q := rfl

private theorem addB_contains {a b : NK} {x y : ℝ}
    (hx : Contains (toBounds a) x) (hy : Contains (toBounds b) y) :
    Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.addB a b)) (x + y) := by
  rw [toBounds_addB]; exact addBounds_contains hx hy

private theorem negB_contains {a : NK} {x : ℝ} (hx : Contains (toBounds a) x) :
    Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.negB a)) (-x) := by
  rw [toBounds_negB]; exact negBounds_contains hx

private theorem subB_contains {a b : NK} {x y : ℝ}
    (hx : Contains (toBounds a) x) (hy : Contains (toBounds b) y) :
    Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.subB a b)) (x - y) := by
  rw [toBounds_subB]; exact subBounds_contains hx hy

private theorem mulB_contains {a b : NK} {x y : ℝ}
    (hx : Contains (toBounds a) x) (hy : Contains (toBounds b) y) :
    Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.mulB a b)) (x * y) := by
  rw [toBounds_mulB]; exact mulBounds_contains hx hy

private theorem scaleB_contains {a : NK} {x : ℝ} (hx : Contains (toBounds a) x) (q : ℚ) :
    Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB a q)) (x * (q : ℝ)) := by
  rw [toBounds_scaleB]; exact scaleBounds_contains hx q

private def matGetB (M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (i j : ℕ) : DiskCovering.N20.Lower.NativeKernel.Bounds :=
  (M.getD i #[]).getD j (0, 0)

private def matGetQ (M : Array (Array ℚ)) (i j : ℕ) : ℚ :=
  (M.getD i #[]).getD j 0

private theorem ratLe_iff (a b : ℚ) :
    DiskCovering.N20.Lower.NativeKernel.ratLe a b = true ↔ a ≤ b := by
  unfold DiskCovering.N20.Lower.NativeKernel.ratLe
  change (!Rat.blt b a) = true ↔ Rat.blt b a = false
  simp

private theorem ratLt_iff (a b : ℚ) :
    DiskCovering.N20.Lower.NativeKernel.ratLt a b = true ↔ a < b := by
  unfold DiskCovering.N20.Lower.NativeKernel.ratLt
  rfl

private theorem ratAbs_eq (a : ℚ) :
    DiskCovering.N20.Lower.NativeKernel.ratAbs a = |a| := by
  unfold DiskCovering.N20.Lower.NativeKernel.ratAbs
  by_cases h : a < 0
  · have h2 : Rat.blt a 0 = true := by change decide (a < 0) = true; simp [h]
    simp only [h2, ↓reduceIte, abs_of_neg h]
    rfl
  · have h2 : Rat.blt a 0 = false := by change decide (a < 0) = false; simp [h]
    simp only [h2, Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (not_lt.mp h)]

private theorem absUpperB_eq (a : DiskCovering.N20.Lower.NativeKernel.Bounds) :
    DiskCovering.N20.Lower.NativeKernel.absUpperB a = absUpper (toBounds a) := by
  unfold DiskCovering.N20.Lower.NativeKernel.absUpperB absUpper toBounds
  simp only [ratAbs_eq]

private theorem allRangeAux_iff (p : ℕ → Bool) :
    ∀ n, DiskCovering.N20.Lower.NativeKernel.allRangeAux p n = true ↔ ∀ i < n, p i = true
  | 0 => by simp [DiskCovering.N20.Lower.NativeKernel.allRangeAux]
  | n + 1 => by
      simp only [DiskCovering.N20.Lower.NativeKernel.allRangeAux, Bool.and_eq_true,
        allRangeAux_iff p n]
      constructor
      · intro ⟨h1, h2⟩ i hi
        by_cases h : i = n
        · subst h; exact h2
        · exact h1 i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

private theorem all2D_iff (r c : ℕ) (p : ℕ → ℕ → Bool) :
    DiskCovering.N20.Lower.NativeKernel.all2D r c p = true ↔
      ∀ i < r, ∀ j < c, p i j = true := by
  unfold DiskCovering.N20.Lower.NativeKernel.all2D
    DiskCovering.N20.Lower.NativeKernel.allRange
  simp only [allRangeAux_iff]

private theorem sumRatAux_eq (f : ℕ → ℚ) :
    ∀ n, DiskCovering.N20.Lower.NativeKernel.sumRatAux f n = ∑ i : Fin n, f i.val
  | 0 => by simp [DiskCovering.N20.Lower.NativeKernel.sumRatAux]
  | n + 1 => by
      rw [DiskCovering.N20.Lower.NativeKernel.sumRatAux, sumRatAux_eq f n,
        Fin.sum_univ_castSucc]
      rfl

private theorem leftEntryAux_contains {n : ℕ} (cong : Array (Array ℚ))
    (H : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (A : Fin n → Fin n → ℝ)
    (hH : ∀ i j : Fin n, Contains (toBounds (matGetB H i.val j.val)) (A i j))
    (i j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : DiskCovering.N20.Lower.NativeKernel.Bounds) (x : ℝ),
      Contains (toBounds acc) x →
      Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.leftEntryAux cong H i.val j.val k acc))
        (x + ∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j)
  | 0, _, acc, x, hacc => by
      simpa [DiskCovering.N20.Lower.NativeKernel.leftEntryAux] using hacc
  | k + 1, hk, acc, x, hacc => by
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      unfold DiskCovering.N20.Lower.NativeKernel.leftEntryAux
      dsimp only
      have hklt : k < n := by omega
      change Contains (toBounds (if (matGetQ cong k i.val == 0) = true then
          DiskCovering.N20.Lower.NativeKernel.leftEntryAux cong H i.val j.val k acc
        else if DiskCovering.N20.Lower.NativeKernel.isZeroB (matGetB H k j.val) = true then
          DiskCovering.N20.Lower.NativeKernel.leftEntryAux cong H i.val j.val k acc
        else DiskCovering.N20.Lower.NativeKernel.leftEntryAux cong H i.val j.val k
          (DiskCovering.N20.Lower.NativeKernel.addB acc
            (DiskCovering.N20.Lower.NativeKernel.mulB
              (matGetQ cong k i.val, matGetQ cong k i.val) (matGetB H k j.val))))) _
      by_cases hs : (matGetQ cong k i.val == 0) = true
      · simp only [hs, ↓reduceIte]
        have hs0 : matGetQ cong k i.val = 0 := beq_iff_eq.mp hs
        have hzero : x + (∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j) +
            ((matGetQ cong k i.val : ℚ) : ℝ) * A ⟨k, hklt⟩ j =
            x + ∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j := by
          simp [hs0]
        rw [hzero]
        exact leftEntryAux_contains cong H A hH i j k (by omega) acc x hacc
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hz : DiskCovering.N20.Lower.NativeKernel.isZeroB (matGetB H k j.val) = true
        · simp only [hz, ↓reduceIte]
          have ⟨h1, h2⟩ : (matGetB H k j.val).1 = 0 ∧ (matGetB H k j.val).2 = 0 := by
            simpa [DiskCovering.N20.Lower.NativeKernel.isZeroB] using hz
          have hA0 : A ⟨k, hklt⟩ j = 0 := by
            have hc := hH ⟨k, hklt⟩ j
            unfold toBounds Contains at hc
            rw [h1, h2] at hc
            simp only [Rat.cast_zero] at hc
            linarith
          have hzero : x + (∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j) +
              ((matGetQ cong k i.val : ℚ) : ℝ) * A ⟨k, hklt⟩ j =
              x + ∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j := by
            simp [hA0]
          rw [hzero]
          exact leftEntryAux_contains cong H A hH i j k (by omega) acc x hacc
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          have hpt : Contains (toBounds (matGetQ cong k i.val, matGetQ cong k i.val))
              ((matGetQ cong k i.val : ℚ) : ℝ) := pointBounds_contains _
          have hstep := addB_contains hacc (mulB_contains hpt (hH ⟨k, hklt⟩ j))
          have hrearr :
              x + (∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j) +
                ((matGetQ cong k i.val : ℚ) : ℝ) * A ⟨k, hklt⟩ j =
              (x + ((matGetQ cong k i.val : ℚ) : ℝ) * A ⟨k, hklt⟩ j) +
                ∑ m : Fin k, ((matGetQ cong m.val i.val : ℚ) : ℝ) * A ⟨m.val, by omega⟩ j := by
            ring
          rw [hrearr]
          exact leftEntryAux_contains cong H A hH i j k (by omega) _ _ hstep

private theorem rightEntryAux_contains {n : ℕ}
    (L : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (cong : Array (Array ℚ)) (Lreal : Fin n → Fin n → ℝ)
    (hL : ∀ i j : Fin n, Contains (toBounds (matGetB L i.val j.val)) (Lreal i j))
    (i j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : DiskCovering.N20.Lower.NativeKernel.Bounds) (x : ℝ),
      Contains (toBounds acc) x →
      Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.rightEntryAux
          (L.getD i.val #[]) cong j.val k acc))
        (x + ∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ))
  | 0, _, acc, x, hacc => by
      simpa [DiskCovering.N20.Lower.NativeKernel.rightEntryAux] using hacc
  | k + 1, hk, acc, x, hacc => by
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      unfold DiskCovering.N20.Lower.NativeKernel.rightEntryAux
      dsimp only
      have hklt : k < n := by omega
      change Contains (toBounds (if (matGetQ cong k j.val == 0) = true then
          DiskCovering.N20.Lower.NativeKernel.rightEntryAux (L.getD i.val #[]) cong j.val k acc
        else if DiskCovering.N20.Lower.NativeKernel.isZeroB (matGetB L i.val k) = true then
          DiskCovering.N20.Lower.NativeKernel.rightEntryAux (L.getD i.val #[]) cong j.val k acc
        else DiskCovering.N20.Lower.NativeKernel.rightEntryAux (L.getD i.val #[]) cong j.val k
          (DiskCovering.N20.Lower.NativeKernel.addB acc
            (DiskCovering.N20.Lower.NativeKernel.mulB
              (matGetB L i.val k) (matGetQ cong k j.val, matGetQ cong k j.val))))) _
      by_cases hs : (matGetQ cong k j.val == 0) = true
      · simp only [hs, ↓reduceIte]
        have hs0 : matGetQ cong k j.val = 0 := beq_iff_eq.mp hs
        have hzero : x + (∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ)) +
            Lreal i ⟨k, hklt⟩ * ((matGetQ cong k j.val : ℚ) : ℝ) =
            x + ∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ) := by
          simp [hs0]
        rw [hzero]
        exact rightEntryAux_contains L cong Lreal hL i j k (by omega) acc x hacc
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hz : DiskCovering.N20.Lower.NativeKernel.isZeroB (matGetB L i.val k) = true
        · simp only [hz, ↓reduceIte]
          have ⟨h1, h2⟩ : (matGetB L i.val k).1 = 0 ∧ (matGetB L i.val k).2 = 0 := by
            simpa [DiskCovering.N20.Lower.NativeKernel.isZeroB] using hz
          have hL0 : Lreal i ⟨k, hklt⟩ = 0 := by
            have hc := hL i ⟨k, hklt⟩
            unfold toBounds Contains at hc
            rw [h1, h2] at hc
            simp only [Rat.cast_zero] at hc
            linarith
          have hzero : x + (∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ)) +
              Lreal i ⟨k, hklt⟩ * ((matGetQ cong k j.val : ℚ) : ℝ) =
              x + ∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ) := by
            simp [hL0]
          rw [hzero]
          exact rightEntryAux_contains L cong Lreal hL i j k (by omega) acc x hacc
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          have hpt : Contains (toBounds (matGetQ cong k j.val, matGetQ cong k j.val))
              ((matGetQ cong k j.val : ℚ) : ℝ) := pointBounds_contains _
          have hstep := addB_contains hacc (mulB_contains (hL i ⟨k, hklt⟩) hpt)
          have hrearr :
              x + (∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ)) +
                Lreal i ⟨k, hklt⟩ * ((matGetQ cong k j.val : ℚ) : ℝ) =
              (x + Lreal i ⟨k, hklt⟩ * ((matGetQ cong k j.val : ℚ) : ℝ)) +
                ∑ m : Fin k, Lreal i ⟨m.val, by omega⟩ * ((matGetQ cong m.val j.val : ℚ) : ℝ) := by
            ring
          rw [hrearr]
          exact rightEntryAux_contains L cong Lreal hL i j k (by omega) _ _ hstep

private theorem sum_fin_prefix_of_zero {n : ℕ} (k : ℕ) (hk : k ≤ n) (f : Fin n → ℝ)
    (hzero : ∀ m : Fin n, k ≤ m.val → f m = 0) :
    (∑ m : Fin k, f ⟨m.val, by omega⟩) = ∑ m : Fin n, f m := by
  have h1 : (∑ m : Fin n, f m) = ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k), f m := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hzero m hnot
  rw [h1]
  refine Finset.sum_bij (fun m _ => ⟨m.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro m _; simp [m.isLt]
  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨⟨m.val, hm⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem checkIntervalPositiveNative_sound {n : ℕ}
    (H : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (cong : Array (Array ℚ))
    (leftB : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j : Fin n, Contains (toBounds (matGetB H i.val j.val)) (A i j))
    (hc : DiskCovering.N20.Lower.NativeKernel.checkIntervalPositiveNative n H cong leftB = true) :
    DiskCovering.N20.Lower.Candidate.IntervalPositive.Positive A := by
  unfold DiskCovering.N20.Lower.NativeKernel.checkIntervalPositiveNative at hc
  change (if (!(DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
        if j < i then matGetQ cong i j == 0 else true) &&
      DiskCovering.N20.Lower.NativeKernel.allRange n (fun i => matGetQ cong i i != 0))) = true then false
    else if (!(DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
        let lb := matGetB leftB i j
        let p := matGetB (DiskCovering.N20.Lower.NativeKernel.leftProductNative n cong H) i j
        DiskCovering.N20.Lower.NativeKernel.ratLe lb.1 p.1 &&
          DiskCovering.N20.Lower.NativeKernel.ratLe p.2 lb.2))) = true then false
    else DiskCovering.N20.Lower.NativeKernel.allRange n (fun i =>
      let rp := DiskCovering.N20.Lower.NativeKernel.rightProductNative n leftB cong
      let rowSum := DiskCovering.N20.Lower.NativeKernel.sumRatRange n fun j =>
        if i == j then 0
        else max (DiskCovering.N20.Lower.NativeKernel.absUpperB (matGetB rp i j))
                 (DiskCovering.N20.Lower.NativeKernel.absUpperB (matGetB rp j i))
      DiskCovering.N20.Lower.NativeKernel.ratLt rowSum (matGetB rp i i).1)) = true at hc
  have hSplit :
      (DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
          if j < i then matGetQ cong i j == 0 else true) = true ∧
        DiskCovering.N20.Lower.NativeKernel.allRange n (fun i => matGetQ cong i i != 0) = true) ∧
      DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
        let lb := matGetB leftB i j
        let p := matGetB (DiskCovering.N20.Lower.NativeKernel.leftProductNative n cong H) i j
        DiskCovering.N20.Lower.NativeKernel.ratLe lb.1 p.1 &&
          DiskCovering.N20.Lower.NativeKernel.ratLe p.2 lb.2) = true ∧
      DiskCovering.N20.Lower.NativeKernel.allRange n (fun i =>
        let rp := DiskCovering.N20.Lower.NativeKernel.rightProductNative n leftB cong
        let rowSum := DiskCovering.N20.Lower.NativeKernel.sumRatRange n fun j =>
          if i == j then 0
          else max (DiskCovering.N20.Lower.NativeKernel.absUpperB (matGetB rp i j))
                   (DiskCovering.N20.Lower.NativeKernel.absUpperB (matGetB rp j i))
        DiskCovering.N20.Lower.NativeKernel.ratLt rowSum (matGetB rp i i).1) = true := by
    by_cases h1 :
        (DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
            if j < i then matGetQ cong i j == 0 else true) &&
          DiskCovering.N20.Lower.NativeKernel.allRange n (fun i => matGetQ cong i i != 0)) = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h2 :
          (DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
            let lb := matGetB leftB i j
            let p := matGetB (DiskCovering.N20.Lower.NativeKernel.leftProductNative n cong H) i j
            DiskCovering.N20.Lower.NativeKernel.ratLe lb.1 p.1 &&
              DiskCovering.N20.Lower.NativeKernel.ratLe p.2 lb.2)) = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨Bool.and_eq_true_iff.mp h1, h2, hc⟩
      · have h2f : (DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
            let lb := matGetB leftB i j
            let p := matGetB (DiskCovering.N20.Lower.NativeKernel.leftProductNative n cong H) i j
            DiskCovering.N20.Lower.NativeKernel.ratLe lb.1 p.1 &&
              DiskCovering.N20.Lower.NativeKernel.ratLe p.2 lb.2)) = false :=
          Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hc
    · have h1f : (DiskCovering.N20.Lower.NativeKernel.all2D n n (fun i j =>
          if j < i then matGetQ cong i j == 0 else true) &&
        DiskCovering.N20.Lower.NativeKernel.allRange n (fun i => matGetQ cong i i != 0)) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hc
  obtain ⟨⟨htri, hdiag⟩, henc, hdom⟩ := hSplit
  have hupper : ∀ i j : Fin n, j < i → matGetQ cong i.val j.val = 0 := by
    intro i j hji
    have h := (all2D_iff n n _).mp htri i.val i.isLt j.val j.isLt
    have hji' : j.val < i.val := hji
    simp only [hji', ↓reduceIte] at h
    exact beq_iff_eq.mp h
  have hdiagNz : ∀ i : Fin n, matGetQ cong i.val i.val ≠ 0 := by
    intro i
    have h := (allRangeAux_iff _ n).mp hdiag i.val i.isLt
    simpa [bne_iff_ne] using h
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => (matGetQ cong i.val j.val : ℝ)
  have hleft : ∀ i j : Fin n,
      Contains (toBounds (matGetB leftB i.val j.val)) (∑ k, S k i * A k j) := by
    intro i j
    have hsub := (all2D_iff n n _).mp henc i.val i.isLt j.val j.isLt
    obtain ⟨hl1, hl2⟩ := Bool.and_eq_true_iff.mp hsub
    have hcs : CheckSubset
        (toBounds (matGetB (DiskCovering.N20.Lower.NativeKernel.leftProductNative n cong H) i.val j.val))
        (toBounds (matGetB leftB i.val j.val)) :=
      ⟨(ratLe_iff _ _).mp hl1, (ratLe_iff _ _).mp hl2⟩
    apply Exact.Interval.subset hcs
    have hget : matGetB (DiskCovering.N20.Lower.NativeKernel.leftProductNative n cong H) i.val j.val =
        DiskCovering.N20.Lower.NativeKernel.leftEntryAux cong H i.val j.val (i.val + 1) (0, 0) := by
      simp [matGetB, DiskCovering.N20.Lower.NativeKernel.leftProductNative, Array.getD, i.isLt, j.isLt]
    rw [hget]
    have h0 : Contains (toBounds (0, 0)) (0 : ℝ) := by simp [toBounds, Contains]
    have he := leftEntryAux_contains cong H A hH i j (i.val + 1) (by omega) (0, 0) 0 h0
    rw [zero_add] at he
    have hsum : (∑ m : Fin (i.val + 1), S ⟨m.val, by omega⟩ i * A ⟨m.val, by omega⟩ j) =
        ∑ m : Fin n, S m i * A m j := by
      apply sum_fin_prefix_of_zero (i.val + 1) (by omega) (fun m => S m i * A m j)
      intro m hm
      have h0q : matGetQ cong m.val i.val = 0 := hupper m i (by change i.val < m.val; omega)
      simp [S, h0q]
    simpa only [S, hsum] using he
  let rp := DiskCovering.N20.Lower.NativeKernel.rightProductNative n leftB cong
  have hcong : ∀ i j : Fin n,
      Contains (toBounds (matGetB rp i.val j.val)) (Energy.Graph.IntervalMatrixPositive.congruence S A i j) := by
    intro i j
    have hget : matGetB rp i.val j.val =
        DiskCovering.N20.Lower.NativeKernel.rightEntryAux (leftB.getD i.val #[]) cong j.val (j.val + 1) (0, 0) := by
      simp [matGetB, rp, DiskCovering.N20.Lower.NativeKernel.rightProductNative, Array.getD, i.isLt, j.isLt]
    rw [hget]
    have h0 : Contains (toBounds (0, 0)) (0 : ℝ) := by simp [toBounds, Contains]
    have he := rightEntryAux_contains leftB cong (fun a b => ∑ k, S k a * A k b) hleft i j (j.val + 1) (by omega) (0, 0) 0 h0
    rw [zero_add] at he
    have hsum : (∑ m : Fin (j.val + 1), (∑ k, S k i * A k ⟨m.val, by omega⟩) * S ⟨m.val, by omega⟩ j) =
        ∑ m : Fin n, (∑ k, S k i * A k m) * S m j := by
      apply sum_fin_prefix_of_zero (j.val + 1) (by omega) (fun m => (∑ k, S k i * A k m) * S m j)
      intro m hm
      have h0q : matGetQ cong m.val j.val = 0 := hupper m j (by change j.val < m.val; omega)
      simp [S, h0q]
    have hcomm : (∑ m : Fin n, (∑ k, S k i * A k m) * S m j) =
        Energy.Graph.IntervalMatrixPositive.congruence S A i j := by
      simp only [Energy.Graph.IntervalMatrixPositive.congruence, Finset.sum_mul]
      exact Finset.sum_comm
    simpa only [S, hsum, hcomm] using he
  have hdomCheck : Energy.Graph.IntervalMatrixPositive.dominanceCheck (fun i j : Fin n => toBounds (matGetB rp i.val j.val)) = true := by
    unfold Energy.Graph.IntervalMatrixPositive.dominanceCheck
    apply decide_eq_true
    intro i
    have hi := (allRangeAux_iff _ n).mp hdom i.val i.isLt
    have hlt := (ratLt_iff _ _).mp hi
    unfold DiskCovering.N20.Lower.NativeKernel.sumRatRange at hlt
    rw [sumRatAux_eq] at hlt
    have hfeq : (∑ j : Fin n, Energy.Graph.IntervalMatrixPositive.pairBound (fun a b : Fin n => toBounds (matGetB rp a.val b.val)) i j) =
        ∑ j : Fin n, (if (i.val == j.val) = true then (0 : ℚ)
          else max (DiskCovering.N20.Lower.NativeKernel.absUpperB (matGetB rp i.val j.val))
                   (DiskCovering.N20.Lower.NativeKernel.absUpperB (matGetB rp j.val i.val))) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold Energy.Graph.IntervalMatrixPositive.pairBound
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp [hij, hne, absUpperB_eq]
    rw [hfeq]
    exact hlt
  intro x hx
  obtain ⟨y, hy⟩ := Energy.Graph.IntervalMatrixPositive.upper_surjective n S
    (by intro i j hij; dsimp [S]; exact_mod_cast hupper i j hij)
    (by intro i; dsimp [S]; exact_mod_cast hdiagNz i) x
  have hy0 : y ≠ 0 := by
    intro hz
    apply hx
    rw [← hy, hz]
    funext i
    simp [Energy.Graph.IntervalMatrixPositive.applyMatrix]
  have h := Energy.Graph.IntervalMatrixPositive.dominanceCheck_sound _ hdomCheck
    (Energy.Graph.IntervalMatrixPositive.congruence S A) hcong y hy0
  rw [Energy.Graph.IntervalMatrixPositive.quad_congruence S A y, hy] at h
  exact h

private def MatShape (nC : ℕ) (M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds)) : Prop :=
  M.size = nC ∧ ∀ i < nC, (M.getD i #[]).size = nC

private theorem addMatEntry_shape {nC i j : ℕ}
    {M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds)}
    (hsh : MatShape nC M) (delta : DiskCovering.N20.Lower.NativeKernel.Bounds) :
    MatShape nC (DiskCovering.N20.Lower.NativeKernel.addMatEntry M i j delta) := by
  unfold DiskCovering.N20.Lower.NativeKernel.addMatEntry
  by_cases hi : i < M.size
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j < M[i].size
    · simp only [hj, ↓reduceDIte]
      refine ⟨by simp [hsh.1], fun a ha => ?_⟩
      have ha' : a < M.size := hsh.1 ▸ ha
      simp only [Array.getD, Array.getInternal_eq_getElem, Array.size_set, ha', ↓reduceDIte]
      by_cases hai : a = i
      · subst hai
        have hrow : M[a].size = nC := by simpa [Array.getD, ha'] using hsh.2 a ha
        simp [hrow]
      · rw [Array.getElem_set_ne hi ha' (Ne.symm hai)]
        simpa [Array.getD, ha'] using hsh.2 a ha
    · simp only [hj, ↓reduceDIte]; exact hsh
  · simp only [hi, ↓reduceDIte]; exact hsh

private theorem addMatEntry_get {nC i j a b : ℕ}
    {M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds)}
    (hsh : MatShape nC M) (hi : i < nC) (hj : j < nC) (ha : a < nC) (hb : b < nC)
    (delta : DiskCovering.N20.Lower.NativeKernel.Bounds) :
    matGetB (DiskCovering.N20.Lower.NativeKernel.addMatEntry M i j delta) a b =
      if a = i ∧ b = j then DiskCovering.N20.Lower.NativeKernel.addB (matGetB M a b) delta
      else matGetB M a b := by
  unfold DiskCovering.N20.Lower.NativeKernel.addMatEntry
  have hi' : i < M.size := hsh.1 ▸ hi
  have hrowi : M[i].size = nC := by simpa [Array.getD, hi'] using hsh.2 i hi
  have hj' : j < M[i].size := hrowi ▸ hj
  simp only [hi', hj', ↓reduceDIte]
  have ha' : a < M.size := hsh.1 ▸ ha
  have hrowa : M[a].size = nC := by simpa [Array.getD, ha'] using hsh.2 a ha
  have hb' : b < M[a].size := hrowa ▸ hb
  unfold matGetB
  simp only [Array.getD, Array.getInternal_eq_getElem, Array.size_set, ha', ↓reduceDIte]
  by_cases hai : a = i
  · subst hai
    simp only [Array.getElem_set_self, Array.size_set, hb', ↓reduceDIte, true_and]
    by_cases hbj : b = j
    · subst hbj; simp
    · rw [Array.getElem_set_ne hj' hb' (Ne.symm hbj)]
      simp [hbj]
  · simp only [Array.getElem_set_ne hi' ha' (Ne.symm hai), hb', ↓reduceDIte, hai, false_and, ↓reduceIte]

private def SparseRowValid (nC : ℕ)
    (row : List (ℕ × DiskCovering.N20.Lower.NativeKernel.Bounds)) (r : ℕ → ℝ) : Prop :=
  (row.map Prod.fst).Nodup ∧
  (∀ p ∈ row, p.1 < nC ∧ Contains (toBounds p.2) (r p.1)) ∧
  (∀ i < nC, (∀ b, (i, b) ∉ row) → r i = 0)

private theorem addOuterRow_inner {nC i : ℕ} (hi : i < nC)
    (row2 : List (ℕ × DiskCovering.N20.Lower.NativeKernel.Bounds))
    (r : ℕ → ℝ)
    (hnodup : (row2.map Prod.fst).Nodup)
    (hmem : ∀ p ∈ row2, p.1 < nC ∧ Contains (toBounds p.2) (r p.1))
    (wri : DiskCovering.N20.Lower.NativeKernel.Bounds) (wriR : ℝ)
    (hwri : Contains (toBounds wri) wriR)
    (M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (X : Fin nC → Fin nC → ℝ)
    (hsh : MatShape nC M)
    (hM : ∀ a b : Fin nC, Contains (toBounds (matGetB M a.val b.val)) (X a b)) :
    let res := row2.foldl (fun M2 (j, rj) =>
      DiskCovering.N20.Lower.NativeKernel.addMatEntry M2 i j
        (DiskCovering.N20.Lower.NativeKernel.mulB wri rj)) M
    MatShape nC res ∧ ∀ a b : Fin nC,
      Contains (toBounds (matGetB res a.val b.val))
        (if a.val = i ∧ b.val ∈ row2.map Prod.fst then X a b + wriR * r b.val else X a b) := by
  induction row2 generalizing M X with
  | nil =>
      refine ⟨hsh, fun a b => by simpa using hM a b⟩
  | cons p rest ih =>
      rcases p with ⟨j0, rj0⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hp0 := hmem (j0, rj0) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < nC ∧ Contains (toBounds q.2) (r q.1) :=
        fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      let M1 := DiskCovering.N20.Lower.NativeKernel.addMatEntry M i j0
        (DiskCovering.N20.Lower.NativeKernel.mulB wri rj0)
      let X1 : Fin nC → Fin nC → ℝ := fun a b =>
        if a.val = i ∧ b.val = j0 then X a b + wriR * r j0 else X a b
      have hsh1 : MatShape nC M1 := addMatEntry_shape hsh _
      have hM1 : ∀ a b : Fin nC, Contains (toBounds (matGetB M1 a.val b.val)) (X1 a b) := by
        intro a b
        rw [addMatEntry_get hsh hi hp0.1 a.isLt b.isLt]
        dsimp only [X1]
        split_ifs with h
        · exact addB_contains (hM a b) (mulB_contains hwri hp0.2)
        · exact hM a b
      obtain ⟨hsh2, hM2⟩ := ih hnodup.2 hrest M1 X1 hsh1 hM1
      refine ⟨hsh2, fun a b => ?_⟩
      have h := hM2 a b
      have heq : (if a.val = i ∧ b.val ∈ rest.map Prod.fst then X1 a b + wriR * r b.val else X1 a b) =
          (if a.val = i ∧ b.val ∈ j0 :: rest.map Prod.fst then X a b + wriR * r b.val else X a b) := by
        dsimp only [X1]
        by_cases hai : a.val = i
        · by_cases hbj : b.val = j0
          · have hnot : b.val ∉ rest.map Prod.fst := by rw [hbj]; exact hnodup.1
            rw [ite_eq_right (fun h => hnot h.2),
              ite_eq_left ⟨hai, hbj⟩,
              ite_eq_left ⟨hai, hbj ▸ List.mem_cons_self⟩, hbj]
          · simp only [hbj, and_false, ↓reduceIte]
            by_cases hbm : b.val ∈ rest.map Prod.fst
            · rw [ite_eq_left ⟨hai, hbm⟩, ite_eq_left ⟨hai, List.mem_cons_of_mem _ hbm⟩]
            · have hmem' : b.val ∉ j0 :: rest.map Prod.fst := fun hm =>
                (List.mem_cons.mp hm).elim hbj hbm
              rw [ite_eq_right (fun h => hbm h.2), ite_eq_right (fun h => hmem' h.2)]
        · simp [hai]
      simpa only [List.foldl_cons, List.map_cons, heq] using h

private theorem addOuterRow_contains {nC : ℕ}
    (row : List (ℕ × DiskCovering.N20.Lower.NativeKernel.Bounds))
    (r : ℕ → ℝ) (hrow : SparseRowValid nC row r)
    (we : DiskCovering.N20.Lower.NativeKernel.Bounds) (wR : ℝ)
    (hw : Contains (toBounds we) wR)
    (M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
    (X : Fin nC → Fin nC → ℝ)
    (hsh : MatShape nC M)
    (hM : ∀ a b : Fin nC, Contains (toBounds (matGetB M a.val b.val)) (X a b)) :
    let res := DiskCovering.N20.Lower.NativeKernel.addOuterRow M we row
    MatShape nC res ∧ ∀ a b : Fin nC,
      Contains (toBounds (matGetB res a.val b.val)) (X a b + wR * r a.val * r b.val) := by
  have houter : ∀ (row1 : List (ℕ × DiskCovering.N20.Lower.NativeKernel.Bounds))
      (hn1 : (row1.map Prod.fst).Nodup)
      (hm1 : ∀ p ∈ row1, p.1 < nC ∧ Contains (toBounds p.2) (r p.1))
      (M0 : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
      (X0 : Fin nC → Fin nC → ℝ),
      MatShape nC M0 → (∀ a b : Fin nC, Contains (toBounds (matGetB M0 a.val b.val)) (X0 a b)) →
      let res := row1.foldl (fun M1 (i, ri) =>
        let wri := DiskCovering.N20.Lower.NativeKernel.mulB we ri
        row.foldl (fun M2 (j, rj) =>
          DiskCovering.N20.Lower.NativeKernel.addMatEntry M2 i j
            (DiskCovering.N20.Lower.NativeKernel.mulB wri rj)) M1) M0
      MatShape nC res ∧ ∀ a b : Fin nC,
        Contains (toBounds (matGetB res a.val b.val))
          (if a.val ∈ row1.map Prod.fst then X0 a b + wR * r a.val * r b.val else X0 a b) := by
    intro row1
    induction row1 with
    | nil =>
        intro _ _ M0 X0 hsh0 hM0
        refine ⟨hsh0, fun a b => by simpa using hM0 a b⟩
    | cons p rest ih =>
        intro hn1 hm1 M0 X0 hsh0 hM0
        rcases p with ⟨i0, ri0⟩
        simp only [List.map_cons, List.nodup_cons] at hn1
        have hp0 := hm1 (i0, ri0) List.mem_cons_self
        have hrest : ∀ q ∈ rest, q.1 < nC ∧ Contains (toBounds q.2) (r q.1) :=
          fun q hq => hm1 q (List.mem_cons_of_mem _ hq)
        let M1 := row.foldl (fun M2 (j, rj) =>
          DiskCovering.N20.Lower.NativeKernel.addMatEntry M2 i0 j
            (DiskCovering.N20.Lower.NativeKernel.mulB
              (DiskCovering.N20.Lower.NativeKernel.mulB we ri0) rj)) M0
        have ⟨hsh1, hM1⟩ := addOuterRow_inner hp0.1 row r hrow.1 hrow.2.1
          (DiskCovering.N20.Lower.NativeKernel.mulB we ri0) (wR * r i0)
          (mulB_contains hw hp0.2) M0 X0 hsh0 hM0
        let X1 : Fin nC → Fin nC → ℝ := fun a b =>
          if a.val = i0 then X0 a b + wR * r a.val * r b.val else X0 a b
        have hM1' : ∀ a b : Fin nC, Contains (toBounds (matGetB M1 a.val b.val)) (X1 a b) := by
          intro a b
          have h := hM1 a b
          have heq : (if a.val = i0 ∧ b.val ∈ row.map Prod.fst then X0 a b + wR * r i0 * r b.val else X0 a b) =
              X1 a b := by
            dsimp only [X1]
            by_cases hai : a.val = i0
            · by_cases hbm : b.val ∈ row.map Prod.fst
              · simp [hai, hbm]
              · have hrb : r b.val = 0 := hrow.2.2 b.val b.isLt (fun bval hmem =>
                  hbm (List.mem_map.mpr ⟨(b.val, bval), hmem, rfl⟩))
                simp [hai, hbm, hrb]
            · simp [hai]
          rwa [heq] at h
        obtain ⟨hsh2, hM2⟩ := ih hn1.2 hrest M1 X1 hsh1 hM1'
        refine ⟨hsh2, fun a b => ?_⟩
        have h := hM2 a b
        have heq : (if a.val ∈ rest.map Prod.fst then X1 a b + wR * r a.val * r b.val else X1 a b) =
            (if a.val ∈ i0 :: rest.map Prod.fst then X0 a b + wR * r a.val * r b.val else X0 a b) := by
          dsimp only [X1]
          by_cases hai : a.val = i0
          · have hnot : a.val ∉ rest.map Prod.fst := by rw [hai]; exact hn1.1
            rw [ite_eq_right hnot, ite_eq_left hai, ite_eq_left (hai ▸ List.mem_cons_self)]
          · rw [ite_eq_right hai]
            by_cases ham : a.val ∈ rest.map Prod.fst
            · rw [ite_eq_left ham, ite_eq_left (List.mem_cons_of_mem _ ham)]
            · have hmem' : a.val ∉ i0 :: rest.map Prod.fst := fun hm =>
                (List.mem_cons.mp hm).elim hai ham
              rw [ite_eq_right ham, ite_eq_right hmem']
        simpa only [List.foldl_cons, List.map_cons, heq] using h
  obtain ⟨hsh', hM'⟩ := houter row hrow.1 hrow.2.1 M X hsh hM
  refine ⟨hsh', fun a b => ?_⟩
  have h := hM' a b
  change Contains (toBounds (matGetB (DiskCovering.N20.Lower.NativeKernel.addOuterRow M we row) a.val b.val)) _ at h
  by_cases ham : a.val ∈ row.map Prod.fst
  · simpa [ham] using h
  · have hra : r a.val = 0 := hrow.2.2 a.val a.isLt (fun bval hmem =>
      ham (List.mem_map.mpr ⟨(a.val, bval), hmem, rfl⟩))
    simpa [ham, hra] using h

private theorem gramSparseAux_contains {nC E : ℕ}
    (wb : Array DiskCovering.N20.Lower.NativeKernel.Bounds)
    (rows : Array (List (ℕ × DiskCovering.N20.Lower.NativeKernel.Bounds)))
    (hwbSz : wb.size = E)
    (w : Fin E → ℝ) (r : Fin E → Fin nC → ℝ)
    (hw : ∀ e : Fin E, Contains (toBounds (wb.getD e.val (0, 0))) (w e))
    (hr : ∀ e : Fin E, SparseRowValid nC (rows.getD e.val [])
      (fun i => if hi : i < nC then r e ⟨i, hi⟩ else 0)) :
    ∀ (k : ℕ) (_hk : k ≤ E)
      (M : Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds))
      (X : Fin nC → Fin nC → ℝ),
      MatShape nC M → (∀ a b : Fin nC, Contains (toBounds (matGetB M a.val b.val)) (X a b)) →
      let res := DiskCovering.N20.Lower.NativeKernel.gramSparseAux wb rows k M
      MatShape nC res ∧ ∀ a b : Fin nC,
        Contains (toBounds (matGetB res a.val b.val))
          (X a b + ∑ e ∈ Finset.univ.filter (fun e : Fin E => E - k ≤ e.val), w e * r e a * r e b)
  | 0, _, M, X, hsh, hM => by
      have hemp : Finset.univ.filter (fun e : Fin E => E ≤ e.val) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e _; have := e.isLt; omega
      simpa [DiskCovering.N20.Lower.NativeKernel.gramSparseAux, hemp] using ⟨hsh, hM⟩
  | k + 1, _hk, M, X, hsh, hM => by
      unfold DiskCovering.N20.Lower.NativeKernel.gramSparseAux
      rw [hwbSz]
      have helt : E - (k + 1) < E := by omega
      let e0 : Fin E := ⟨E - (k + 1), helt⟩
      let M1 := DiskCovering.N20.Lower.NativeKernel.addOuterRow M (wb.getD e0.val (0, 0)) (rows.getD e0.val [])
      obtain ⟨hsh1, hM1⟩ := addOuterRow_contains (rows.getD e0.val [])
        (fun i => if hi : i < nC then r e0 ⟨i, hi⟩ else 0) (hr e0)
        (wb.getD e0.val (0, 0)) (w e0) (hw e0) M X hsh hM
      let X1 : Fin nC → Fin nC → ℝ := fun a b => X a b + w e0 * r e0 a * r e0 b
      have hM1' : ∀ a b : Fin nC, Contains (toBounds (matGetB M1 a.val b.val)) (X1 a b) := by
        intro a b
        simpa [M1, X1, a.isLt, b.isLt] using hM1 a b
      obtain ⟨hsh2, hM2⟩ := gramSparseAux_contains wb rows hwbSz w r hw hr k (by omega) M1 X1 hsh1 hM1'
      refine ⟨hsh2, fun a b => ?_⟩
      have h := hM2 a b
      have hpart : Finset.univ.filter (fun e : Fin E => E - (k + 1) ≤ e.val) =
          insert e0 (Finset.univ.filter (fun e : Fin E => E - k ≤ e.val)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, e0]
        omega
      have hnot : e0 ∉ Finset.univ.filter (fun e : Fin E => E - k ≤ e.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e0]; omega
      rw [hpart, Finset.sum_insert hnot]
      have hrearr :
          X a b + (w e0 * r e0 a * r e0 b +
            ∑ e ∈ Finset.univ.filter (fun e : Fin E => E - k ≤ e.val), w e * r e a * r e b) =
          X1 a b + ∑ e ∈ Finset.univ.filter (fun e : Fin E => E - k ≤ e.val), w e * r e a * r e b := by
        dsimp only [X1]; ring
      rw [hrearr]
      exact h

private theorem gramSparse_contains {nC E : ℕ}
    (wb : Array DiskCovering.N20.Lower.NativeKernel.Bounds)
    (rows : Array (List (ℕ × DiskCovering.N20.Lower.NativeKernel.Bounds)))
    (hwbSz : wb.size = E)
    (w : Fin E → ℝ) (r : Fin E → Fin nC → ℝ)
    (hw : ∀ e : Fin E, Contains (toBounds (wb.getD e.val (0, 0))) (w e))
    (hr : ∀ e : Fin E, SparseRowValid nC (rows.getD e.val [])
      (fun i => if hi : i < nC then r e ⟨i, hi⟩ else 0)) :
    ∀ a b : Fin nC,
      Contains (toBounds (matGetB (DiskCovering.N20.Lower.NativeKernel.gramSparse nC wb rows) a.val b.val))
        (DiskCovering.N20.Lower.Candidate.GramBounds.gram w r a b) := by
  unfold DiskCovering.N20.Lower.NativeKernel.gramSparse
  rw [hwbSz]
  have hsh0 : MatShape nC (Array.replicate nC (Array.replicate nC ((0 : ℚ), (0 : ℚ)))) := by
    refine ⟨by simp, fun i hi => by simp [Array.getD, hi]⟩
  have hM0 : ∀ a b : Fin nC,
      Contains (toBounds (matGetB (Array.replicate nC (Array.replicate nC ((0 : ℚ), (0 : ℚ)))) a.val b.val)) 0 := by
    intro a b
    simp [matGetB, Array.getD, a.isLt, b.isLt, toBounds, Contains]
  have ⟨_, hM⟩ := gramSparseAux_contains wb rows hwbSz w r hw hr E (Nat.le_refl _) _ (fun _ _ => 0) hsh0 hM0
  intro a b
  have hall : Finset.univ.filter (fun e : Fin E => E - E ≤ e.val) = Finset.univ := by
    ext e; simp
  simpa [hall, DiskCovering.N20.Lower.Candidate.GramBounds.gram] using hM a b

private theorem rodRowSparse_valid (u v : DiskCovering.N20.Lower.Candidate.CoordinateRows.Vertex) (axis : Fin 2) :
    SparseRowValid 102 (DiskCovering.N20.Lower.NativeKernel.rodRowSparse u.val v.val axis.val)
      (fun i => if hi : i < 102 then
        ((DiskCovering.N20.Lower.Candidate.CoordinateRows.basis u axis ⟨i, hi⟩ - DiskCovering.N20.Lower.Candidate.CoordinateRows.basis v axis ⟨i, hi⟩ : ℚ) : ℝ) else 0) := by
  unfold DiskCovering.N20.Lower.NativeKernel.rodRowSparse
  have hu := u.isLt; have hv := v.isLt; have ha := axis.isLt
  by_cases huv : u.val ≠ 0 ∧ v.val ≠ 0 ∧ u.val = v.val
  · have hcond : (u.val != 0 && v.val != 0 && u.val == v.val) = true := by
      simp [huv.2.1, huv.2.2]
    simp only [hcond, ↓reduceIte]
    refine ⟨by simp, by simp, fun i hi _ => ?_⟩
    have huveq : u = v := Fin.ext huv.2.2
    simp [hi, huveq]
  · have hcond : (u.val != 0 && v.val != 0 && u.val == v.val) = false := by
      cases h1 : (u.val != 0) <;> cases h2 : (v.val != 0) <;> cases h3 : (u.val == v.val) <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
    · simp only [hu0, hv0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨by simp, by simp, fun i hi _ => by simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0]⟩
    · have hvb : (v.val != 0) = true := bne_iff_ne.mpr hv0
      simp only [hu0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvb, List.nil_append]
      refine ⟨by simp, fun p hp => ?_, fun i hi hnot => ?_⟩
      · simp only [List.mem_singleton] at hp; subst hp
        refine ⟨by omega, ?_⟩
        simp only [show 2 * (v.val - 1) + axis.val < 102 by omega, ↓reduceDIte,
          DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, ↓reduceIte, zero_sub, Rat.cast_neg, Rat.cast_one]
        simp [toBounds, Contains]
      · have hne : i ≠ 2 * (v.val - 1) + axis.val := fun h => hnot (-1, -1) (by simp [h])
        simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, hne]
    · have hub : (u.val != 0) = true := bne_iff_ne.mpr hu0
      simp only [hub, ↓reduceIte, hv0, bne_self_eq_false, Bool.false_eq_true, List.append_nil]
      refine ⟨by simp, fun p hp => ?_, fun i hi hnot => ?_⟩
      · simp only [List.mem_singleton] at hp; subst hp
        refine ⟨by omega, ?_⟩
        simp only [show 2 * (u.val - 1) + axis.val < 102 by omega, ↓reduceDIte,
          DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, ↓reduceIte, sub_zero, Rat.cast_one]
        simp [toBounds, Contains]
      · have hne : i ≠ 2 * (u.val - 1) + axis.val := fun h => hnot (1, 1) (by simp [h])
        simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, hne]
    · have hub : (u.val != 0) = true := bne_iff_ne.mpr hu0
      have hvb : (v.val != 0) = true := bne_iff_ne.mpr hv0
      have hneuv : u.val ≠ v.val := fun h => huv ⟨hu0, hv0, h⟩
      simp only [hub, hvb, ↓reduceIte, List.cons_append, List.nil_append]
      refine ⟨by simp; omega, fun p hp => ?_, fun i hi hnot => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by omega, ?_⟩
          have hne : 2 * (u.val - 1) + axis.val ≠ 2 * (v.val - 1) + axis.val := by omega
          simp only [show 2 * (u.val - 1) + axis.val < 102 by omega, ↓reduceDIte,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, ↓reduceIte, hne, sub_zero, Rat.cast_one]
          simp [toBounds, Contains]
        · refine ⟨by omega, ?_⟩
          have hne : 2 * (v.val - 1) + axis.val ≠ 2 * (u.val - 1) + axis.val := by omega
          simp only [show 2 * (v.val - 1) + axis.val < 102 by omega, ↓reduceDIte,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, ↓reduceIte, hne, zero_sub, Rat.cast_neg, Rat.cast_one]
          simp [toBounds, Contains]
      · have hneu : i ≠ 2 * (u.val - 1) + axis.val := fun h => hnot (1, 1) (by simp [h])
        have hnev : i ≠ 2 * (v.val - 1) + axis.val := fun h => hnot (-1, -1) (by simp [h])
        simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hu0, hv0, hneu, hnev]

private theorem anchorRowSparse_valid (a : DiskCovering.N20.Lower.Candidate.CoordinateRows.Anchor) (axis : Fin 2) :
    SparseRowValid 102 (DiskCovering.N20.Lower.NativeKernel.anchorRowSparse a.val axis.val)
      (fun i => if hi : i < 102 then ((DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow axis a ⟨i, hi⟩ : ℚ) : ℝ) else 0) := by
  unfold DiskCovering.N20.Lower.NativeKernel.anchorRowSparse
  have ha := a.isLt; have hax := axis.isLt
  refine ⟨by simp, fun p hp => ?_, fun i hi hnot => ?_⟩
  · simp only [List.mem_singleton] at hp; subst hp
    refine ⟨by omega, ?_⟩
    simp only [show 2 * a.val + axis.val < 102 by omega, ↓reduceDIte,
      DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Rat.cast_one]
    simp [toBounds, Contains]
  · have hne : i ≠ 2 * a.val + axis.val := fun h => hnot (1, 1) (by simp [h])
    simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hne]

private theorem rodJacSparse_valid (edges : DiskCovering.N20.Lower.Candidate.CoordinateRows.Rod → DiskCovering.N20.Lower.Candidate.CoordinateRows.Vertex × DiskCovering.N20.Lower.Candidate.CoordinateRows.Vertex)
    (e : DiskCovering.N20.Lower.Candidate.CoordinateRows.Rod) (z : DiskCovering.N20.Lower.Candidate.CoordinateRows.Vertex → Point)
    (dx dy : DiskCovering.N20.Lower.NativeKernel.Bounds)
    (hdx : Contains (toBounds dx) ((z (edges e).1).1 - (z (edges e).2).1))
    (hdy : Contains (toBounds dy) ((z (edges e).1).2 - (z (edges e).2).2)) :
    SparseRowValid 102
      (DiskCovering.N20.Lower.NativeKernel.rodJacSparse (edges e).1.val (edges e).2.val dx dy)
      (fun i => if hi : i < 102 then DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian edges z e ⟨i, hi⟩ else 0) := by
  unfold DiskCovering.N20.Lower.NativeKernel.rodJacSparse
  set u := (edges e).1
  set v := (edges e).2
  have hu := u.isLt; have hv := v.isLt
  have hdx2 : Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB dx 2))
      (2 * ((z u).1 - (z v).1)) := by
    simpa [mul_comm] using scaleB_contains hdx 2
  have hdy2 : Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB dy 2))
      (2 * ((z u).2 - (z v).2)) := by
    simpa [mul_comm] using scaleB_contains hdy 2
  have hndx2 : Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB
      (DiskCovering.N20.Lower.NativeKernel.negB dx) 2))
      (2 * ((z v).1 - (z u).1)) := by
    have h := scaleB_contains (negB_contains hdx) 2
    have hneg : -((z u).1 - (z v).1) = (z v).1 - (z u).1 := by ring
    rwa [hneg, mul_comm] at h
  have hndy2 : Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB
      (DiskCovering.N20.Lower.NativeKernel.negB dy) 2))
      (2 * ((z v).2 - (z u).2)) := by
    have h := scaleB_contains (negB_contains hdy) 2
    have hneg : -((z u).2 - (z v).2) = (z v).2 - (z u).2 := by ring
    rwa [hneg, mul_comm] at h
  by_cases huv : u.val ≠ 0 ∧ v.val ≠ 0 ∧ u.val = v.val
  · have hcond : (u.val != 0 && v.val != 0 && u.val == v.val) = true := by
      simp [huv.2.1, huv.2.2]
    simp only [hcond, ↓reduceIte]
    refine ⟨by simp, by simp, fun i hi _ => ?_⟩
    have huveq : u = v := Fin.ext huv.2.2
    simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow, u, v, huveq]
  · have hcond : (u.val != 0 && v.val != 0 && u.val == v.val) = false := by
      cases h1 : (u.val != 0) <;> cases h2 : (v.val != 0) <;> cases h3 : (u.val == v.val) <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
    · simp only [hu0, hv0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨by simp, by simp, fun i hi _ => ?_⟩
      simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0]
    · have hvb : (v.val != 0) = true := bne_iff_ne.mpr hv0
      simp only [hu0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvb, List.nil_append]
      refine ⟨by simp, fun p hp => ?_, fun i hi hnot => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by omega, ?_⟩
          have hne : 2 * (v.val - 1) ≠ 2 * (v.val - 1) + 1 := by omega
          simpa [show 2 * (v.val - 1) < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, hne] using hndx2
        · refine ⟨by omega, ?_⟩
          have hne : 2 * (v.val - 1) + 1 ≠ 2 * (v.val - 1) := by omega
          simpa [show 2 * (v.val - 1) + 1 < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, hne] using hndy2
      · have hne0 : i ≠ 2 * (v.val - 1) := fun h => hnot _ (by subst h; exact List.mem_cons_self)
        have hne1 : i ≠ 2 * (v.val - 1) + 1 := fun h => hnot _ (by subst h; exact List.mem_cons_of_mem _ List.mem_cons_self)
        simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v,
          hu0, hv0, hne0, hne1]
    · have hub : (u.val != 0) = true := bne_iff_ne.mpr hu0
      simp only [hub, ↓reduceIte, hv0, bne_self_eq_false, Bool.false_eq_true, List.append_nil]
      refine ⟨by simp, fun p hp => ?_, fun i hi hnot => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by omega, ?_⟩
          have hne : 2 * (u.val - 1) ≠ 2 * (u.val - 1) + 1 := by omega
          simpa [show 2 * (u.val - 1) < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, hne] using hdx2
        · refine ⟨by omega, ?_⟩
          have hne : 2 * (u.val - 1) + 1 ≠ 2 * (u.val - 1) := by omega
          simpa [show 2 * (u.val - 1) + 1 < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, hne] using hdy2
      · have hne0 : i ≠ 2 * (u.val - 1) := fun h => hnot _ (by subst h; exact List.mem_cons_self)
        have hne1 : i ≠ 2 * (u.val - 1) + 1 := fun h => hnot _ (by subst h; exact List.mem_cons_of_mem _ List.mem_cons_self)
        simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v,
          hu0, hv0, hne0, hne1]
    · have hub : (u.val != 0) = true := bne_iff_ne.mpr hu0
      have hvb : (v.val != 0) = true := bne_iff_ne.mpr hv0
      have hneuv : u.val ≠ v.val := fun h => huv ⟨hu0, hv0, h⟩
      have hneSub : u.val - 1 ≠ v.val - 1 := by omega
      simp only [hub, hvb, ↓reduceIte, List.cons_append, List.nil_append]
      refine ⟨by simp; omega, fun p hp => ?_, fun i hi hnot => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · refine ⟨by omega, ?_⟩
          have h1 : 2 * (u.val - 1) ≠ 2 * (v.val - 1) := by omega
          have h2 : 2 * (u.val - 1) ≠ 2 * (u.val - 1) + 1 := by omega
          have h3 : 2 * (u.val - 1) ≠ 2 * (v.val - 1) + 1 := by omega
          simpa [show 2 * (u.val - 1) < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, h1, h2, h3, hneSub] using hdx2
        · refine ⟨by omega, ?_⟩
          have h1 : 2 * (u.val - 1) + 1 ≠ 2 * (u.val - 1) := by omega
          have h2 : 2 * (u.val - 1) + 1 ≠ 2 * (v.val - 1) := by omega
          have h3 : 2 * (u.val - 1) + 1 ≠ 2 * (v.val - 1) + 1 := by omega
          simpa [show 2 * (u.val - 1) + 1 < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, h1, h2, h3, hneSub] using hdy2
        · refine ⟨by omega, ?_⟩
          have h1 : 2 * (v.val - 1) ≠ 2 * (u.val - 1) := by omega
          have h2 : 2 * (v.val - 1) ≠ 2 * (u.val - 1) + 1 := by omega
          have h3 : 2 * (v.val - 1) ≠ 2 * (v.val - 1) + 1 := by omega
          simpa [show 2 * (v.val - 1) < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, h1, h2, h3, Ne.symm hneSub] using hndx2
        · refine ⟨by omega, ?_⟩
          have h1 : 2 * (v.val - 1) + 1 ≠ 2 * (u.val - 1) := by omega
          have h2 : 2 * (v.val - 1) + 1 ≠ 2 * (v.val - 1) := by omega
          have h3 : 2 * (v.val - 1) + 1 ≠ 2 * (u.val - 1) + 1 := by omega
          simpa [show 2 * (v.val - 1) + 1 < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow,
            DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v, hu0, hv0, h1, h2, h3, Ne.symm hneSub] using hndy2
      · have h1 : i ≠ 2 * (u.val - 1) := fun h => hnot _ (by subst h; exact List.mem_cons_self)
        have h2 : i ≠ 2 * (u.val - 1) + 1 := fun h => hnot _ (by subst h; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have h3 : i ≠ 2 * (v.val - 1) := fun h => hnot _ (by subst h; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have h4 : i ≠ 2 * (v.val - 1) + 1 := fun h => hnot _ (by subst h; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, u, v,
          hu0, hv0, h1, h2, h3, h4]

private theorem anchorJacSparse_valid (a : DiskCovering.N20.Lower.Candidate.CoordinateRows.Anchor) (z : DiskCovering.N20.Lower.Candidate.CoordinateRows.Vertex → Point)
    (zx zy : DiskCovering.N20.Lower.NativeKernel.Bounds)
    (hzx : Contains (toBounds zx) (z (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a)).1)
    (hzy : Contains (toBounds zy) (z (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a)).2) :
    SparseRowValid 102 (DiskCovering.N20.Lower.NativeKernel.anchorJacSparse a.val zx zy)
      (fun i => if hi : i < 102 then DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian z a ⟨i, hi⟩ else 0) := by
  unfold DiskCovering.N20.Lower.NativeKernel.anchorJacSparse
  have ha := a.isLt
  have hzx2 : Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB zx 2))
      (2 * (z (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a)).1) := by
    simpa [mul_comm] using scaleB_contains hzx 2
  have hzy2 : Contains (toBounds (DiskCovering.N20.Lower.NativeKernel.scaleB zy 2))
      (2 * (z (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a)).2) := by
    simpa [mul_comm] using scaleB_contains hzy 2
  refine ⟨by simp, fun p hp => ?_, fun i hi hnot => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by omega, ?_⟩
      have hne : 2 * a.val ≠ 2 * a.val + 1 := by omega
      simpa [show 2 * a.val < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow,
        DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hne] using hzx2
    · refine ⟨by omega, ?_⟩
      have hne : 2 * a.val + 1 ≠ 2 * a.val := by omega
      simpa [show 2 * a.val + 1 < 102 by omega, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow,
        DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor, DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, hne] using hzy2
  · have h1 : i ≠ 2 * a.val := fun h => hnot _ (by subst h; exact List.mem_cons_self)
    have h2 : i ≠ 2 * a.val + 1 := fun h => hnot _ (by subst h; exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp [hi, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor,
      DiskCovering.N20.Lower.Candidate.CoordinateRows.basis, h1, h2]

private def actualEdgesArr : Array (ℕ × ℕ) :=
  Array.ofFn fun e : Root.Rod => ((Root.edges e).1.val, (Root.edges e).2.val)

private def actualZbArr :
    Array (DiskCovering.N20.Lower.NativeKernel.Bounds ×
      DiskCovering.N20.Lower.NativeKernel.Bounds) :=
  Array.ofFn fun v : Root.Vertex => (ofBounds (nodeBounds v 0), ofBounds (nodeBounds v 1))

private def actualWbArr : Array DiskCovering.N20.Lower.NativeKernel.Bounds :=
  Array.ofFn fun e : Root.Rod => ofBounds (weightBounds e)

private def actualMbArr : Array DiskCovering.N20.Lower.NativeKernel.Bounds :=
  Array.ofFn fun a : Root.Anchor => ofBounds (multiplierBounds a)

private def actualCongArr : Array (Array ℚ) :=
  Array.ofFn fun i : Fin 102 => Array.ofFn fun j : Fin 102 => DiskCovering.N20.Lower.Candidate.IsolationData.congruence i j

private def actualLeftArr :
    Array (Array DiskCovering.N20.Lower.NativeKernel.Bounds) :=
  Array.ofFn fun i : Fin 102 => Array.ofFn fun j : Fin 102 => ofBounds (DiskCovering.N20.Lower.Candidate.IsolationData.leftBounds i j)

private theorem matGetB_ofFn102 (f : Fin 102 → Fin 102 → NK) (i j : Fin 102) :
    matGetB (Array.ofFn fun a : Fin 102 => Array.ofFn fun b : Fin 102 => f a b) i.val j.val = f i j := by
  simp [matGetB, Array.getD, i.isLt, j.isLt]

private theorem buildAugmentedMatrixBounds_contains (x : Root.Vector) (hx : InTinyBox x) :
    ∀ i j : DiskCovering.N20.Lower.Candidate.CoordinateRows.Coord,
      Contains (toBounds (matGetB
        (DiskCovering.N20.Lower.NativeKernel.buildAugmentedMatrixBounds
          actualEdgesArr actualZbArr actualWbArr actualMbArr) i.val j.val))
        (DiskCovering.N20.Lower.Candidate.CoordinateRows.matrix Root.edges (Root.nodePos x) (Root.weight x) (Root.anchorWeight x) i j) := by
  have hzx : ∀ v : Root.Vertex, Contains (nodeBounds v 0) (Root.nodePos x v).1 :=
    fun v => nodeBounds_contains x hx v 0
  have hzy : ∀ v : Root.Vertex, Contains (nodeBounds v 1) (Root.nodePos x v).2 :=
    fun v => nodeBounds_contains x hx v 1
  have hwb : ∀ e : Root.Rod, Contains (toBounds (actualWbArr.getD e.val (0, 0))) (Root.weight x e) := by
    intro e
    rw [show actualWbArr.getD e.val (0, 0) = ofBounds (weightBounds e) by simp [actualWbArr, Array.getD, e.isLt],
      toBounds_ofBounds]
    exact hx (Root.weightIndex e)
  have hmb : ∀ a : Root.Anchor, Contains (toBounds (actualMbArr.getD a.val (0, 0))) (Root.anchorWeight x a) := by
    intro a
    rw [show actualMbArr.getD a.val (0, 0) = ofBounds (multiplierBounds a) by simp [actualMbArr, Array.getD, a.isLt],
      toBounds_ofBounds]
    exact hx (Root.anchorWeightIndex a)
  have hwb2 : ∀ e : Root.Rod,
      Contains (toBounds ((actualWbArr.map fun w => DiskCovering.N20.Lower.NativeKernel.mulB w w).getD e.val (0, 0)))
        ((Root.weight x e) ^ 2) := by
    intro e
    have he := mulB_contains (hwb e) (hwb e)
    simpa [actualWbArr, Array.getD, e.isLt, pow_two] using he
  have hnu : ∀ a : Root.Anchor,
      Contains (toBounds ((Array.replicate 12 ((Rat.divInt 9 1000) * (Rat.divInt 9 1000),
        (Rat.divInt 9 1000) * (Rat.divInt 9 1000))).getD a.val (0, 0))) ((9 / 1000 : ℝ) ^ 2) := by
    intro a
    have hq : ((Rat.divInt 9 1000 * Rat.divInt 9 1000 : ℚ) : ℝ) = (9 / 1000 : ℝ) ^ 2 := by
      have : Rat.divInt 9 1000 = (9 / 1000 : ℚ) := by decide +kernel
      rw [this]; push_cast; ring
    simp [Array.getD, a.isLt, toBounds, Contains, hq]
  have hone : ∀ a : Root.Anchor,
      Contains (toBounds ((Array.replicate 12 ((1 : ℚ), (1 : ℚ))).getD a.val (0, 0))) (1 : ℝ) := by
    intro a; simp [Array.getD, a.isLt, toBounds, Contains]
  have hg1 := gramSparse_contains actualWbArr
    (actualEdgesArr.map fun (u, v) => DiskCovering.N20.Lower.NativeKernel.rodRowSparse u v 0)
    (by simp [actualWbArr]) (Root.weight x) (fun e j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow Root.edges 0 e j : ℝ)) hwb (by
      intro e
      simpa [actualEdgesArr, Array.getD, e.isLt, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow] using
        rodRowSparse_valid (Root.edges e).1 (Root.edges e).2 0)
  have hg2 := gramSparse_contains actualWbArr
    (actualEdgesArr.map fun (u, v) => DiskCovering.N20.Lower.NativeKernel.rodRowSparse u v 1)
    (by simp [actualWbArr]) (Root.weight x) (fun e j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow Root.edges 1 e j : ℝ)) hwb (by
      intro e
      simpa [actualEdgesArr, Array.getD, e.isLt, DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow] using
        rodRowSparse_valid (Root.edges e).1 (Root.edges e).2 1)
  have hg3 := gramSparse_contains actualMbArr
    (Array.ofFn fun a : Fin 12 => DiskCovering.N20.Lower.NativeKernel.anchorRowSparse a.val 0)
    (by simp [actualMbArr]) (Root.anchorWeight x) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 0 a j : ℝ)) hmb (by
      intro a
      simpa [Array.getD, a.isLt] using anchorRowSparse_valid a 0)
  have hg4 := gramSparse_contains actualMbArr
    (Array.ofFn fun a : Fin 12 => DiskCovering.N20.Lower.NativeKernel.anchorRowSparse a.val 1)
    (by simp [actualMbArr]) (Root.anchorWeight x) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 1 a j : ℝ)) hmb (by
      intro a
      simpa [Array.getD, a.isLt] using anchorRowSparse_valid a 1)
  have hg5 := gramSparse_contains
    (actualWbArr.map fun w => DiskCovering.N20.Lower.NativeKernel.mulB w w)
    (actualEdgesArr.map fun (u, v) =>
      let zu := actualZbArr.getD u ((0, 0), (0, 0))
      let zv := actualZbArr.getD v ((0, 0), (0, 0))
      DiskCovering.N20.Lower.NativeKernel.rodJacSparse u v
        (DiskCovering.N20.Lower.NativeKernel.subB zu.1 zv.1)
        (DiskCovering.N20.Lower.NativeKernel.subB zu.2 zv.2))
    (by simp [actualWbArr]) (fun e => (Root.weight x e) ^ 2)
    (DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian Root.edges (Root.nodePos x)) hwb2 (by
      intro e
      have hget : (actualEdgesArr.map fun (u, v) =>
          let zu := actualZbArr.getD u ((0, 0), (0, 0))
          let zv := actualZbArr.getD v ((0, 0), (0, 0))
          DiskCovering.N20.Lower.NativeKernel.rodJacSparse u v
            (DiskCovering.N20.Lower.NativeKernel.subB zu.1 zv.1)
            (DiskCovering.N20.Lower.NativeKernel.subB zu.2 zv.2)).getD e.val [] =
          DiskCovering.N20.Lower.NativeKernel.rodJacSparse (Root.edges e).1.val (Root.edges e).2.val
            (DiskCovering.N20.Lower.NativeKernel.subB
              (ofBounds (nodeBounds (Root.edges e).1 0)) (ofBounds (nodeBounds (Root.edges e).2 0)))
            (DiskCovering.N20.Lower.NativeKernel.subB
              (ofBounds (nodeBounds (Root.edges e).1 1)) (ofBounds (nodeBounds (Root.edges e).2 1))) := by
        simp [actualEdgesArr, actualZbArr, Array.getD, e.isLt, (Root.edges e).1.isLt, (Root.edges e).2.isLt]
      rw [hget]
      exact rodJacSparse_valid Root.edges e (Root.nodePos x) _ _
        (subB_contains (a := ofBounds _) (b := ofBounds _) (hzx _) (hzx _))
        (subB_contains (a := ofBounds _) (b := ofBounds _) (hzy _) (hzy _)))
  have hg6 := gramSparse_contains
    (Array.replicate 12 ((Rat.divInt 9 1000) * (Rat.divInt 9 1000),
      (Rat.divInt 9 1000) * (Rat.divInt 9 1000)))
    (Array.ofFn fun a : Fin 12 =>
      let za := actualZbArr.getD (a.val + 1) ((0, 0), (0, 0))
      DiskCovering.N20.Lower.NativeKernel.anchorJacSparse a.val za.1 za.2)
    (by simp) (fun _ : Root.Anchor => (9 / 1000 : ℝ) ^ 2)
    (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian (Root.nodePos x)) hnu (by
      intro a
      have haLt : a.val + 1 < 52 := by omega
      have hget : (Array.ofFn fun a : Fin 12 =>
          let za := actualZbArr.getD (a.val + 1) ((0, 0), (0, 0))
          DiskCovering.N20.Lower.NativeKernel.anchorJacSparse a.val za.1 za.2).getD a.val [] =
          DiskCovering.N20.Lower.NativeKernel.anchorJacSparse a.val
            (ofBounds (nodeBounds (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a) 0))
            (ofBounds (nodeBounds (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a) 1)) := by
        simp [actualZbArr, Array.getD, a.isLt, haLt, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor]
      rw [hget]
      exact anchorJacSparse_valid a (Root.nodePos x) (ofBounds _) (ofBounds _) (hzx _) (hzy _))
  have hg7 := gramSparse_contains
    (Array.replicate 12 ((1 : ℚ), (1 : ℚ)))
    (Array.ofFn fun a : Fin 12 => DiskCovering.N20.Lower.NativeKernel.anchorRowSparse a.val 0)
    (by simp) (fun _ : Root.Anchor => (1 : ℝ)) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 0 a j : ℝ)) hone (by
      intro a; simpa [Array.getD, a.isLt] using anchorRowSparse_valid a 0)
  have hg8 := gramSparse_contains
    (Array.replicate 12 ((1 : ℚ), (1 : ℚ)))
    (Array.ofFn fun a : Fin 12 => DiskCovering.N20.Lower.NativeKernel.anchorRowSparse a.val 1)
    (by simp) (fun _ : Root.Anchor => (1 : ℝ)) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 1 a j : ℝ)) hone (by
      intro a; simpa [Array.getD, a.isLt] using anchorRowSparse_valid a 1)
  intro i j
  unfold DiskCovering.N20.Lower.NativeKernel.buildAugmentedMatrixBounds
  dsimp only
  have h1 := addB_contains (addB_contains (addB_contains (hg1 i j) (hg2 i j)) (hg3 i j)) (hg4 i j)
  have h2 := scaleB_contains (addB_contains (hg5 i j) (hg6 i j)) 200
  have h3 := scaleB_contains (addB_contains (hg7 i j) (hg8 i j)) (Rat.divInt 11 25000)
  have htot := subB_contains (addB_contains h1 h2) h3
  have hlam : ((Rat.divInt 11 25000 : ℚ) : ℝ) = (11 / 25000 : ℝ) := by
    have : Rat.divInt 11 25000 = (11 / 25000 : ℚ) := by decide +kernel
    rw [this]; push_cast; rfl
  have hval :
      ((DiskCovering.N20.Lower.Candidate.GramBounds.gram (Root.weight x) (fun e j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow Root.edges 0 e j : ℝ)) i j +
        DiskCovering.N20.Lower.Candidate.GramBounds.gram (Root.weight x) (fun e j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.rodRow Root.edges 1 e j : ℝ)) i j +
        DiskCovering.N20.Lower.Candidate.GramBounds.gram (Root.anchorWeight x) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 0 a j : ℝ)) i j +
        DiskCovering.N20.Lower.Candidate.GramBounds.gram (Root.anchorWeight x) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 1 a j : ℝ)) i j) +
        (DiskCovering.N20.Lower.Candidate.GramBounds.gram (fun e => (Root.weight x e) ^ 2) (DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian Root.edges (Root.nodePos x)) i j +
         DiskCovering.N20.Lower.Candidate.GramBounds.gram (fun _ => (9 / 1000 : ℝ) ^ 2) (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian (Root.nodePos x)) i j) *
          ((200 : ℚ) : ℝ)) -
      (DiskCovering.N20.Lower.Candidate.GramBounds.gram (fun _ => (1 : ℝ)) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 0 a j : ℝ)) i j +
       DiskCovering.N20.Lower.Candidate.GramBounds.gram (fun _ => (1 : ℝ)) (fun a j => (DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorRow 1 a j : ℝ)) i j) *
        ((Rat.divInt 11 25000 : ℚ) : ℝ) =
      DiskCovering.N20.Lower.Candidate.CoordinateRows.matrix Root.edges (Root.nodePos x) (Root.weight x) (Root.anchorWeight x) i j := by
    rw [hlam]
    simp only [DiskCovering.N20.Lower.Candidate.CoordinateRows.matrix, DiskCovering.N20.Lower.Candidate.GramBounds.augmentedMatrix, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Rat.cast_ofNat]
    ring
  rw [hval] at htot
  rw [matGetB_ofFn102]
  exact htot

/-- This is the actual 102 by 102 rational interval congruence check, compiled
in the pure `Init` native kernel. -/
private theorem isolation_check_native :
    DiskCovering.N20.Lower.NativeKernel.checkIntervalPositiveNative 102
      (DiskCovering.N20.Lower.NativeKernel.buildAugmentedMatrixBounds
        actualEdgesArr actualZbArr actualWbArr actualMbArr)
      actualCongArr actualLeftArr = true := by
  native_decide

theorem weight_bounds_check :
    (∀ e, 0 ≤ (weightBounds e).lo) ∧
    (∀ a, -(9/1000 : ℚ) ≤ (multiplierBounds a).lo) := by
  native_decide

theorem weights_nonnegative (x : Root.Vector) (hx : InTinyBox x) :
    ∀ e, 0 ≤ Root.weight x e := by
  intro e
  have h := (hx (Root.weightIndex e)).1
  have hl : (0 : ℝ) ≤ ((weightBounds e).lo : ℝ) := by
    exact_mod_cast weight_bounds_check.1 e
  exact hl.trans h

theorem multipliers_lower (x : Root.Vector) (hx : InTinyBox x) :
    ∀ a, -(9/1000 : ℝ) ≤ Root.anchorWeight x a := by
  intro a
  have h := (hx (Root.anchorWeightIndex a)).1
  have hl : -(9/1000 : ℝ) ≤ ((multiplierBounds a).lo : ℝ) := by
    have hh := Rat.cast_le (K := ℝ).mpr (weight_bounds_check.2 a)
    norm_num at hh ⊢
    exact hh
  exact hl.trans h

@[simp] theorem root_rodJacobian (x : Root.Vector) (e : Root.Rod) (j : Root.Coord) :
    DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian Root.edges (Root.nodePos x) e j =
      Root.rodJacobian x e j := rfl

@[simp] theorem root_anchorJacobian (x : Root.Vector) (a : Root.Anchor) (j : Root.Coord) :
    DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian (Root.nodePos x) a j =
      Root.anchorJacobian x a j := rfl

theorem stationarity_action (x : Root.Vector) (hx : Root.equations x = 0)
    (d : Root.Vertex → Point) (hd0 : d 0 = (0, 0)) :
    (∑ e, Root.weight x e * DiskCovering.N20.Lower.Candidate.AnchorIsolation.rodDerivative
      (fun e => (Root.edges e).1) (fun e => (Root.edges e).2) (Root.nodePos x) d e) +
    (∑ a, Root.anchorWeight x a * DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorDerivative
      DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor (Root.nodePos x) d a) = 0 := by
  let v := DiskCovering.N20.Lower.Candidate.CoordinateRows.vectorOf d
  have hd : DiskCovering.N20.Lower.Candidate.CoordinateRows.lift v = d := DiskCovering.N20.Lower.Candidate.CoordinateRows.lift_vectorOf d hd0
  conv_lhs => rw [← hd]
  simp_rw [← DiskCovering.N20.Lower.Candidate.CoordinateRows.rodJacobian_action, ← DiskCovering.N20.Lower.Candidate.CoordinateRows.anchorJacobian_action,
    root_rodJacobian, root_anchorJacobian, Finset.mul_sum]
  have hr : (∑ e, ∑ j, Root.weight x e * (Root.rodJacobian x e j * v j)) =
      ∑ j, ∑ e, Root.weight x e * (Root.rodJacobian x e j * v j) := Finset.sum_comm
  have ha : (∑ a, ∑ j, Root.anchorWeight x a * (Root.anchorJacobian x a j * v j)) =
      ∑ j, ∑ a, Root.anchorWeight x a * (Root.anchorJacobian x a j * v j) := Finset.sum_comm
  rw [hr, ha, ← Finset.sum_add_distrib]
  have hzero : ∀ j, (∑ e, Root.weight x e * (Root.rodJacobian x e j * v j)) +
      (∑ a, Root.anchorWeight x a * (Root.anchorJacobian x a j * v j)) = 0 := by
    intro j
    have hs := congrArg (fun t : ℝ => t * v j) (Root.stationarity_of_root hx j)
    simpa only [Root.stationarity, add_mul, Finset.sum_mul, mul_assoc, zero_mul] using hs
  simp only [hzero, Finset.sum_const_zero]

/-- All geometry and multipliers come from one actual root in X80. -/
theorem realization_eq (x : Root.Vector) (hx : InTinyBox x)
    (hroot : Root.equations x = 0) (z : Root.Vertex → Point)
    (hrod : ∀ e, sqDist (z (Root.edges e).1) (z (Root.edges e).2) ≤ Root.radiusSq x)
    (hunit : ∀ a, sqNorm (z (Root.anchor a)) = 1)
    (hfixed : z 0 = (1, 0))
    (hball : DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorSquare DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor
      (DiskCovering.N20.Lower.Candidate.AnchorIsolation.displacement z (Root.nodePos x)) ≤ (11/100 : ℝ)^2) :
    z = Root.nodePos x := by
  have hmpos : DiskCovering.N20.Lower.Candidate.IntervalPositive.Positive
      (DiskCovering.N20.Lower.Candidate.CoordinateRows.matrix Root.edges (Root.nodePos x) (Root.weight x) (Root.anchorWeight x)) :=
    checkIntervalPositiveNative_sound _ actualCongArr actualLeftArr _
      (buildAugmentedMatrixBounds_contains x hx) isolation_check_native
  exact DiskCovering.N20.Lower.Candidate.AnchorIsolation.realization_eq_of_anchor_ball
    (fun e => (Root.edges e).1) (fun e => (Root.edges e).2) DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor 0
    (Root.nodePos x) z (Root.weight x) (Root.anchorWeight x)
    (Root.radiusSq x) (9/1000) 200 (11/25000) (11/100)
    (Root.contact_of_root hroot) hrod
    (fun a => by simpa only [sqNorm, sqDist, sub_zero, DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor, Root.anchor]
      using Root.unit_of_root hroot a)
    hunit (by simpa only [Root.nodePos_zero] using hfixed)
    (weights_nonnegative x hx) (multipliers_lower x hx)
    (by norm_num) (by norm_num) (stationarity_action x hroot)
    (DiskCovering.N20.Lower.Candidate.CoordinateRows.positive_augmented_of_matrix Root.edges (Root.nodePos x) (Root.weight x)
      (Root.anchorWeight x) hmpos)
    hball DiskCovering.N20.Lower.Candidate.AnchorIsolation.isolation_constants20.le

def referenceBox (a : Fin 12) : DiskCovering.N20.Lower.Candidate.AnchorBall.PointBox :=
  (nodeBounds (Root.anchor a) 0, nodeBounds (Root.anchor a) 1)

def localCertificate (k : Fin 102) : DiskCovering.N20.Lower.Candidate.AnchorBall.Certificate 12 where
  reference := referenceBox
  angle := DiskCovering.N20.Lower.Candidate.LocalBoxes.angle k
  radius := 11/100

/-- All LOCAL leaves, with their individual incoming angular intervals. -/
theorem local_checks : ∀ k : Fin 102, DiskCovering.N20.Lower.Candidate.AnchorBall.check (localCertificate k) = true := by
  native_decide

theorem local_anchor_ball (x : Root.Vector) (hx : InTinyBox x)
    (hroot : Root.equations x = 0) (k : Fin 102) (u : Fin 12 → ℝ)
    (hu : ∀ a, Contains (DiskCovering.N20.Lower.Candidate.LocalBoxes.angle k a) (u a)) :
    (∑ a, sqDist (boundaryPoint (u a)) (Root.nodePos x (Root.anchor a))) ≤
      (11/100 : ℝ)^2 := by
  have hrad : ((localCertificate k).radius : ℝ) = 11/100 := by
    norm_num [localCertificate]
  rw [← hrad]
  apply DiskCovering.N20.Lower.Candidate.AnchorBall.check_sound (localCertificate k)
    (fun a => Root.nodePos x (Root.anchor a)) u (local_checks k)
  · intro a
    exact ⟨nodeBounds_contains x hx (Root.anchor a) 0,
      nodeBounds_contains x hx (Root.anchor a) 1⟩
  · intro a
    simpa only [sqNorm, sqDist, sub_zero] using Root.unit_of_root hroot a
  · exact hu

theorem local_realization_eq (x : Root.Vector) (hx : InTinyBox x)
    (hroot : Root.equations x = 0) (k : Fin 102) (u : Fin 12 → ℝ)
    (hu : ∀ a, Contains (DiskCovering.N20.Lower.Candidate.LocalBoxes.angle k a) (u a))
    (z : Root.Vertex → Point)
    (hanchor : ∀ a, z (Root.anchor a) = boundaryPoint (u a))
    (hfixed : z 0 = (1, 0))
    (hrod : ∀ e, sqDist (z (Root.edges e).1) (z (Root.edges e).2) ≤ Root.radiusSq x) :
    z = Root.nodePos x := by
  apply realization_eq x hx hroot z hrod
  · intro a
    rw [hanchor a]
    exact boundaryPoint_sqNorm (u a)
  · exact hfixed
  · have hb := local_anchor_ball x hx hroot k u hu
    have ha (a : Fin 12) : DiskCovering.N20.Lower.Candidate.CoordinateRows.anchor a = Root.anchor a := rfl
    simpa only [DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorSquare, DiskCovering.N20.Lower.Candidate.AnchorIsolation.displacement,
      ha, hanchor, sqNorm, vsub, sqDist] using hb

/-- A strict radius decrease contradicts equality of even one actual rod.
No displacement bound for a free centre or a face witness is assumed. -/
theorem no_strict_local_realization (x : Root.Vector) (hx : InTinyBox x)
    (hroot : Root.equations x = 0) (k : Fin 102) (u : Fin 12 → ℝ)
    (hu : ∀ a, Contains (DiskCovering.N20.Lower.Candidate.LocalBoxes.angle k a) (u a))
    (z : Root.Vertex → Point)
    (hanchor : ∀ a, z (Root.anchor a) = boundaryPoint (u a))
    (hfixed : z 0 = (1, 0)) (s : ℝ) (hs : s < Root.radiusSq x)
    (hrod : ∀ e, sqDist (z (Root.edges e).1) (z (Root.edges e).2) ≤ s) : False := by
  have heq := local_realization_eq x hx hroot k u hu z hanchor hfixed
    (fun e => (hrod e).trans hs.le)
  have hr := hrod 0
  rw [heq, Root.contact_of_root hroot 0] at hr
  exact (not_lt_of_ge hr) hs

end DiskCovering.N20.Lower.Candidate.ActualCandidate
