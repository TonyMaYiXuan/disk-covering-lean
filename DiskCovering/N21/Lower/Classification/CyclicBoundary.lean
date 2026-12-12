module

public import DiskCovering.N21.Lower.Classification.AnchorTransport
public import DiskCovering.N21.Lower.Classification.PhysicalRodTransport
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-! Cyclic transport for actual boundary owners and anchors of a strict cover.
All source layouts use the same cut, reflection, and responsibility arcs. -/

namespace DiskCovering.N21.Lower.Classification.CyclicBoundary

open scoped BigOperators
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi

variable {b : ℕ} [NeZero b]

noncomputable def prefixSum (x : Fin b → ℝ) (j : Fin b) : ℝ :=
  ∑ i, if i.val < j.val then x i else 0

noncomputable def anchor (x : Fin b → ℝ) (j : Fin b) : Point :=
  boundaryPoint (prefixSum x j)

/-- The owner whose responsibility arc is in position `i` of the source layout. -/
def ownerIndex (offset : Fin b) (reversed : Bool) (i : Fin b) : Fin b :=
  if reversed then offset - i else offset + i

/-- Reversal starts each responsibility arc at its other endpoint. -/
def anchorIndex (offset : Fin b) (reversed : Bool) (i : Fin b) : Fin b :=
  if reversed then offset + 1 - i else offset + i

private theorem ownerIndex_bijective (o : Fin b) (r : Bool) :
    Function.Bijective (ownerIndex o r) := by
  cases r
  · change Function.Bijective fun i => o + i
    refine ⟨fun _ _ h => add_left_cancel h, fun i => ⟨i - o, ?_⟩⟩
    change o + (i - o) = i
    rw [add_comm, sub_add_cancel]
  · change Function.Bijective fun i => o - i
    exact (show Function.Involutive (fun i => o - i) from fun i => sub_sub_cancel o i).bijective

private noncomputable def rawGaps (t : Fin (b + 1) → ℝ)
    (o : Fin b) (r : Bool) (i : Fin b) : ℝ :=
  t (ownerIndex o r i).succ - t (ownerIndex o r i).castSucc

private def frame (o : Fin b) (r : Bool) : Geometry.Rod.BoundaryPhase.CyclicMap b :=
  ⟨anchorIndex o r 0, r⟩

private theorem frame_indices (o : Fin b) (r : Bool) (i : Fin b) :
    (frame o r).gapIndex i = (ownerIndex o r i).val ∧
    (frame o r).index i.val = (anchorIndex o r i).val := by
  have ho := o.isLt
  have hi := i.isLt
  cases r
  · simp [frame, anchorIndex, ownerIndex, Geometry.Rod.BoundaryPhase.CyclicMap.gapIndex,
      Geometry.Rod.BoundaryPhase.CyclicMap.index, Fin.val_add]
  · simp only [frame, anchorIndex, ownerIndex, Geometry.Rod.BoundaryPhase.CyclicMap.gapIndex,
      Geometry.Rod.BoundaryPhase.CyclicMap.index, ite_true, sub_zero, Fin.val_sub]
    constructor
    · have hnext : (o + 1 : Fin b).val = (o.val + 1) % b := by
        change (o.val + 1 % b) % b = _
        exact Nat.add_mod_mod _ _ _
      rw [hnext]
      by_cases h : o.val + 1 < b
      · rw [Nat.mod_eq_of_lt h,
          show o.val + 1 + 2 * b - 1 - i.val = b + ((b - i.val) + o.val) by omega,
          Nat.add_mod_left]
      · have he : o.val + 1 = b := by omega
        rw [he, Nat.mod_self]
        congr 1
        omega
    · rw [Nat.add_sub_assoc (Nat.le_of_lt hi), Nat.add_comm]

private noncomputable def lift (t : Fin (b + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < b + 1 then t ⟨k, h⟩ else 0

private noncomputable def frameTurns (t : Fin (b + 1) → ℝ)
    (o : Fin b) (r : Bool) (i : Fin (b + 1)) : ℝ :=
  (frame o r).turn (lift t) i.val

private theorem frameTurns_gap (t : Fin (b + 1) → ℝ)
    (hclose : t (Fin.last b) = t 0 + 1) (o : Fin b) (r : Bool) (i : Fin b) :
    frameTurns t o r i.succ - frameTurns t o r i.castSucc = rawGaps t o r i := by
  have hperiod : lift t b = lift t 0 + 1 := by
    simpa [lift, Fin.last] using hclose
  change (frame o r).turn (lift t) (i.val + 1) - (frame o r).turn (lift t) i.val = _
  rw [(frame o r).turn_step (lift t) hperiod i, (frame_indices o r i).1]
  simp only [rawGaps, lift, dite_eq_left (show (ownerIndex o r i).val + 1 < b + 1 by omega),
    dite_eq_left (show (ownerIndex o r i).val < b + 1 by omega)]
  rfl

/-- A single rigid frame preserves all anchor distances, including across
the cut and in the reflected order. -/
private theorem frameTurns_distances (t : Fin (b + 1) → ℝ)
    (o : Fin b) (r : Bool) (i j : Fin b) :
    sqDist (boundaryPoint (t (anchorIndex o r i).castSucc))
      (boundaryPoint (t (anchorIndex o r j).castSucc)) =
      sqDist (boundaryPoint (frameTurns t o r i.castSucc))
        (boundaryPoint (frameTurns t o r j.castSucc)) := by
  let m := frame o r
  have hpoint (k : Fin b) :
      m.frame (lift t) (boundaryPoint (t (anchorIndex o r k).castSucc)) =
        boundaryPoint (frameTurns t o r k.castSucc) := by
    have h := m.frame_point (lift t) k.val
    rw [show m.index k.val = (anchorIndex o r k).val from (frame_indices o r k).2] at h
    simpa [lift, show (anchorIndex o r k).val < b + 1 by omega, frameTurns, m,
      Fin.castSucc, Fin.castAdd, Fin.castLE] using h
  rw [← hpoint i, ← hpoint j, m.frame_sqDist]

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=b)

noncomputable def turns (i : Fin (b + 1)) : ℝ :=
  D.boundary.turns (Fin.cast (congrArg (fun n => n+1) hB.symm) i)

noncomputable def gap (o : Fin b) (r : Bool) (i : Fin b) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (Fin.cast hB.symm (ownerIndex o r i))

noncomputable def actualAnchor (o : Fin b) (r : Bool) (i : Fin b) : Point :=
  D.anchor (Fin.cast hB.symm (anchorIndex o r i))

noncomputable def owner (o : Fin b) (r : Bool) (i : Fin b) : Fin D.m :=
  D.boundary.owner (Fin.cast hB.symm (ownerIndex o r i))

omit [NeZero b] in
private theorem turns_close : turns D hB (Fin.last b) = turns D hB 0 + 1 := by
  have hlast : Fin.cast (congrArg (fun n => n+1) hB.symm) (Fin.last b) =
      Fin.last D.B := by
    apply Fin.ext
    exact hB.symm
  have hzero : Fin.cast (congrArg (fun n => n+1) hB.symm) (0 : Fin (b + 1))=
      (0 : Fin (D.B+1)) := by apply Fin.ext; rfl
  simp only [turns,hlast,hzero]
  exact D.boundary.period

omit [NeZero b] in
private theorem gap_raw (o : Fin b) (r : Bool) : gap D hB o r=rawGaps (turns D hB) o r := by
  funext i
  rfl

private theorem indexed_arc_sum {n : ℕ} (h : D.B=n) :
    (∑ i : Fin n, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (Fin.cast h.symm i))=1 := by
  subst n
  simpa using (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)

theorem gap_sum (o : Fin b) (r : Bool) : ∑ i, gap D hB o r i=1 := by
  have he := Equiv.sum_comp (Equiv.ofBijective (ownerIndex o r) (ownerIndex_bijective o r))
    (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (Fin.cast hB.symm i))
  exact he.trans (indexed_arc_sum D hB)

theorem actualAnchor_distances (o : Fin b) (r : Bool) (i j : Fin b) :
    sqDist (actualAnchor D hB o r i) (actualAnchor D hB o r j) =
      sqDist (anchor (gap D hB o r) i) (anchor (gap D hB o r) j) := by
  let t := turns D hB
  have hturn (k : Fin b) : frameTurns t o r k.castSucc = prefixSum (gap D hB o r) k := by
    have h := DiskCovering.N21.Lower.Classification.AnchorTransport.prefix_telescope (frameTurns t o r) k.castSucc
    have hzero : frameTurns t o r 0 = 0 := (frame o r).turn_zero _
    simp_rw [frameTurns_gap t (turns_close D hB) o r, hzero, sub_zero] at h
    rw [gap_raw]
    exact h.symm
  change sqDist (boundaryPoint (t (anchorIndex o r i).castSucc))
    (boundaryPoint (t (anchorIndex o r j).castSucc)) = _
  rw [frameTurns_distances t o r i j, hturn, hturn]
  rfl

private theorem cast_next (i : Fin b) :
    Fin.cast hB.symm (i+1) = D.boundary.next (Fin.cast hB.symm i) := by
  apply Fin.ext
  change (i.val + 1 % b) % b = (i.val + 1) % D.B
  rw [hB, Nat.add_mod_mod]

/-- Every reindexed arc keeps both true endpoint rods of its one owner. -/
theorem owner_rods (o : Fin b) (r : Bool) (i : Fin b) :
    sqDist (actualAnchor D hB o r i) (D.center (owner D hB o r i)) ≤ D.rho^2 ∧
    sqDist (actualAnchor D hB o r (i+1)) (D.center (owner D hB o r i)) ≤ D.rho^2 := by
  have h :
      (anchorIndex o r i=ownerIndex o r i ∧
        anchorIndex o r (i+1)=ownerIndex o r i+1) ∨
      (anchorIndex o r i=ownerIndex o r i+1 ∧
        anchorIndex o r (i+1)=ownerIndex o r i) := by
    cases r
    · left
      simp [anchorIndex, ownerIndex, add_assoc]
    · right
      constructor <;> simp only [anchorIndex, ownerIndex, ite_true] <;> abel
  unfold actualAnchor owner
  rcases h with hp | hp
  · rw [hp.1, hp.2, cast_next D hB]
    exact ⟨D.anchor_left_rod _, D.anchor_right_rod _⟩
  · rw [hp.1, hp.2, cast_next D hB]
    exact ⟨D.anchor_right_rod _, D.anchor_left_rod _⟩

/-- One deficit coordinate per actual reindexed responsibility arc. -/
noncomputable def deficit (cap : ℚ) (o : Fin b) (r : Bool) (i : Fin b) : ℝ :=
  D.indexedDeficit hB cap (ownerIndex o r i)

omit [NeZero b] in
theorem deficit_nonneg (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hc : boundaryArcCap ≤ cap) (o : Fin b) (r : Bool) (i : Fin b) :
    0 ≤ deficit D hB cap o r i :=
  D.indexedDeficit_nonneg hR hB cap hc (ownerIndex o r i)

omit [NeZero b] in
theorem deficit_le (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hc : boundaryArcCap ≤ cap) (o : Fin b) (r : Bool) (i : Fin b) :
    deficit D hB cap o r i ≤ (cap : ℝ) / ((b : ℝ) * (cap : ℝ) - 1) :=
  D.indexedDeficit_le hR hB cap hc (ownerIndex o r i)

theorem deficit_sum (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hc : boundaryArcCap ≤ cap) (o : Fin b) (r : Bool) :
    ∑ i, deficit D hB cap o r i = 1 :=
  (Equiv.sum_comp (Equiv.ofBijective (ownerIndex o r) (ownerIndex_bijective o r))
    (D.indexedDeficit hB cap)).trans (D.indexedDeficit_sum hR hB cap hc)

omit [NeZero b] in
private theorem gap_reconstruct (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hc : boundaryArcCap ≤ cap) (o : Fin b) (r : Bool) (i : Fin b) :
    gap D hB o r i = (cap : ℝ) - ((b : ℝ) * (cap : ℝ) - 1) * deficit D hB cap o r i := by
  simpa only [gap, deficit, DiskCovering.N21.Lower.Classification.StrictVoronoiCover.indexedDeficit, hB] using
    D.arc_from_cappedDeficit hR cap hc (Fin.cast hB.symm (ownerIndex o r i))

/-- The residual reference cancels on the same actual reindexed deficit.
Only a common phase and, possibly, a common reflection have been removed. -/
theorem residual_distances {p : ℕ} (hR : R ≤ (upperRadius : ℝ))
    (d : Residual.AngleEnergy.Data b b p) (cap : ℚ) (hc : boundaryArcCap ≤ cap)
    (reference : Fin b → ℚ) (o : Fin b) (r : Bool)
    (hb : ∀ i, d.base i=(i.val : ℚ)*cap-reference i)
    (hd : ∀ i j, d.displacement i j=reference i-
      ((b : ℚ)*cap-1)*(if j.val < i.val then 1 else 0)) (i j : Fin b) :
    sqDist (actualAnchor D hB o r i) (actualAnchor D hB o r j) =
      sqDist (Residual.AngleEnergy.point d (deficit D hB cap o r) i)
        (Residual.AngleEnergy.point d (deficit D hB cap o r) j) := by
  let t := turns D hB
  change sqDist (boundaryPoint (t (anchorIndex o r i).castSucc))
    (boundaryPoint (t (anchorIndex o r j).castSucc)) = _
  rw [frameTurns_distances t o r i j]
  apply DiskCovering.N21.Lower.Classification.AnchorTransport.distances_of_affine_gaps d (frameTurns t o r) cap
    ((b : ℚ) * cap - 1) reference (deficit D hB cap o r)
    (deficit_sum D hB hR cap hc o r) _ hb hd i j
  intro k
  rw [frameTurns_gap t (turns_close D hB) o r, ← gap_raw]
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] using
    gap_reconstruct D hB hR cap hc o r k

end
end DiskCovering.N21.Lower.Classification.CyclicBoundary
