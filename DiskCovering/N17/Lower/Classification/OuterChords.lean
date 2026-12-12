module

public import DiskCovering.N17.Lower.Classification.BranchCounts
public import DiskCovering.N17.Lower.Classification.InnerFilling
public import DiskCovering.N17.Lower.Classification.RodBounds

@[expose] public section

/-! Four actual rods restrict every outer chord before any collar or ear
decomposition is made.  The endpoints are owner-start anchors, so owner i
has the same responsibility arc i as in `PreparedCover.arc`.

The only finite computation below concerns the cyclic indices 11, 12,
and 13.  The rods, real angle lift, short-branch exclusion, and identity of
each actual outer edge are proved separately.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteRodArc
open scoped BigOperators

noncomputable section

open scoped Classical

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- Owner-start lift on one closed turn.  Values beyond that interval are
irrelevant; this total function is used by the common telescoping lemma. -/
def ownerTurn (k : ℕ) : ℝ :=
  if hk : k ≤ G.boundary.count then G.boundary.turns ⟨k, by omega⟩ else 0

theorem ownerTurn_at (i : Fin (G.boundary.count + 1)) :
    G.ownerTurn i.val = G.boundary.turns i := by
  simp only [ownerTurn, dite_eq_left (by have := i.isLt; omega : i.val ≤ G.boundary.count)]

theorem ownerTurn_period : G.ownerTurn G.boundary.count = G.ownerTurn 0 + 1 := by
  simpa only [← G.ownerTurn_at, Fin.val_last, Fin.val_zero] using G.boundary.period

theorem ownerTurn_ordered {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.boundary.count) :
    G.ownerTurn i ≤ G.ownerTurn j := by
  simp only [ownerTurn, dite_eq_left (hij.trans hj), dite_eq_left hj]
  exact G.boundary.turns_strict.monotone (show (⟨i, by omega⟩ : Fin _) ≤ ⟨j, by omega⟩ from hij)

theorem ownerTurn_gap (i : ℕ) (hi : i < G.boundary.count) :
    G.ownerTurn (i + 1) - G.ownerTurn i < arcTurnCap := by
  simpa only [arc, ← G.ownerTurn_at, Fin.val_succ, Fin.val_castSucc] using G.arc_lt_cap ⟨i, hi⟩

/-- Forward turn between two owner-start anchors, including the wrap. -/
def forwardTurn (i j : Fin G.boundary.count) : ℝ :=
  G.ownerTurn j.val - G.ownerTurn i.val + if j.val < i.val then 1 else 0

def forwardCount (i j : Fin G.boundary.count) : ℕ :=
  (j.val + G.boundary.count - i.val) % G.boundary.count

theorem forwardTurn_nonneg (i j : Fin G.boundary.count) : 0 ≤ G.forwardTurn i j := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hji : j.val < i.val
  · have hfirst := G.ownerTurn_ordered (show i.val ≤ G.boundary.count by omega) (le_refl _)
    have hlast := G.ownerTurn_ordered (Nat.zero_le j.val) (show j.val ≤ G.boundary.count by omega)
    rw [G.ownerTurn_period] at hfirst
    simp only [forwardTurn, hji, ite_true]
    linarith
  · have h := G.ownerTurn_ordered (show i.val ≤ j.val by omega)
      (show j.val ≤ G.boundary.count by omega)
    simp only [forwardTurn, hji, ite_false, add_zero]
    linarith

theorem forwardTurn_le_one (i j : Fin G.boundary.count) : G.forwardTurn i j ≤ 1 := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hji : j.val < i.val
  · have h := G.ownerTurn_ordered hji.le (show i.val ≤ G.boundary.count by omega)
    simp only [forwardTurn, hji, ite_true]
    linarith
  · have hfirst := G.ownerTurn_ordered (Nat.zero_le i.val) (show i.val ≤ G.boundary.count by omega)
    have hlast := G.ownerTurn_ordered (show j.val ≤ G.boundary.count by omega) (le_refl _)
    rw [G.ownerTurn_period] at hlast
    simp only [forwardTurn, hji, ite_false, add_zero]
    linarith

theorem forwardTurn_add_reverse (i j : Fin G.boundary.count) (hne : i ≠ j) :
    G.forwardTurn i j + G.forwardTurn j i = 1 := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases hij : i.val < j.val
  · have hji : ¬ j.val < i.val := by omega
    simp only [forwardTurn, hij, hji, ite_true, ite_false]
    ring
  · have hji : j.val < i.val := by omega
    simp only [forwardTurn, hij, hji, ite_true, ite_false]
    ring

theorem forwardTurn_upper (i j : Fin G.boundary.count) :
    G.forwardTurn i j ≤ (G.forwardCount i j : ℝ) * arcTurnCap := by
  exact lift_forward_upper G.ownerTurn G.boundary.count arcTurnCap
    G.boundary.count_pos G.ownerTurn_period (fun k hk => (G.ownerTurn_gap k hk).le)
    i.val j.val i.isLt j.isLt

theorem startAnchor_eq_ownerTurn (i : Fin G.boundary.count) :
    G.startAnchor i = boundaryPoint (G.ownerTurn i.val) := by
  change boundaryPoint (G.boundary.turns i.castSucc) = boundaryPoint (G.ownerTurn i.val)
  exact congrArg boundaryPoint (G.ownerTurn_at i.castSucc).symm

theorem startAnchor_shifted (i j : Fin G.boundary.count) :
    boundaryPoint (G.ownerTurn j.val + if j.val < i.val then 1 else 0) =
      G.startAnchor j := by
  rw [G.startAnchor_eq_ownerTurn]
  by_cases h : j.val < i.val
  · simp only [h, ite_true, boundaryPoint_period_one]
  · simp only [h, ite_false, add_zero]

/-- A genuine outer edge supplies the original four-rod path from the
first owner's starting anchor to the second owner's ending anchor. -/
theorem outer_edge_four_rods (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    length (vsub (G.startAnchor i) (G.startAnchor (G.next j))) ≤ 4 * ρ := by
  obtain ⟨f, hif, hjf⟩ := G.adjacent_pair_face_exists hedge
  have hi := G.cell_rod (G.boundary.arc_endpoints i).1
  change length (vsub (G.startAnchor i) (G.centers (G.boundary.owner i))) ≤ ρ at hi
  have hj := (G.anchor_rods j).1
  have hpi := G.face_witness_rods f _ hif
  have hpj := G.face_witness_rods f _ hjf
  have h1 := length_vsub_triangle (G.startAnchor i) (G.centers (G.boundary.owner i)) f.witness
  have h2 := length_vsub_triangle (G.startAnchor i) f.witness (G.centers (G.boundary.owner j))
  have h3 := length_vsub_triangle (G.startAnchor i) (G.centers (G.boundary.owner j)) (G.anchor j)
  rw [G.next_eq_finRotate, G.start_anchor_next]
  rw [length_vsub_swap (G.centers (G.boundary.owner i)) f.witness] at h1
  rw [length_vsub_swap (G.centers (G.boundary.owner j)) (G.anchor j)] at h3
  linarith

theorem four_rods_forward_short (i j : Fin G.boundary.count)
    (hrod : length (vsub (G.startAnchor i) (G.startAnchor j)) ≤ 4 * ρ)
    (hcount : G.forwardCount i j ≤ 8) :
    G.forwardTurn i j < 2037 / 10000 := by
  have hupper := G.forwardTurn_upper i j
  have hc : (G.forwardCount i j : ℝ) ≤ 8 := by exact_mod_cast hcount
  have hbranch : G.forwardTurn i j < 1 - 20370 / 100000 := by
    norm_num [arcTurnCap] at hupper
    linarith
  have hrod' : length (vsub (boundaryPoint (G.ownerTurn i.val))
      (boundaryPoint (G.ownerTurn j.val + if j.val < i.val then 1 else 0))) ≤ 4 * ρ := by
    rw [G.startAnchor_shifted, ← G.startAnchor_eq_ownerTurn]
    exact hrod
  have h := DiskCovering.N17.Lower.Classification.RodBounds.four_rod_short_arc ρ (G.ownerTurn i.val)
    (G.ownerTurn j.val + if j.val < i.val then 1 else 0) G.radius_upper.le
    (by have := G.forwardTurn_nonneg i j; dsimp [forwardTurn] at this; linarith)
    (by have := G.forwardTurn_le_one i j; dsimp [forwardTurn] at this; linarith)
    (by dsimp [forwardTurn] at hbranch; linarith) hrod'
  dsimp only [forwardTurn]
  linarith

/-- Two short complementary arcs cannot surround a full turn. -/
theorem outer_edge_not_eight_eight (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j))
    (hne : i ≠ G.next j)
    (hforward : G.forwardCount i (G.next j) ≤ 8)
    (hbackward : G.forwardCount (G.next j) i ≤ 8) : False := by
  have hrod := G.outer_edge_four_rods i j hedge
  have hfirst := G.four_rods_forward_short i (G.next j) hrod hforward
  have hsecond := G.four_rods_forward_short (G.next j) i
    (by simpa only [length_vsub_swap] using hrod) hbackward
  have hsum := G.forwardTurn_add_reverse i (G.next j) hne
  linarith

end

/-- This is an index-only obstruction.  The soundness theorem above
supplies it from actual rods and actual angular gaps. -/
def EightEight (B i j : ℕ) : Prop :=
  i ≠ (j + 1) % B ∧
    (((j + 1) % B + B - i) % B ≤ 8) ∧
    ((i + B - (j + 1) % B) % B ≤ 8)

def OneNear (B i j : ℕ) : Prop :=
  j = (i + 1) % B ∨ i = (j + 1) % B

def TwoNear (B i j : ℕ) : Prop :=
  OneNear B i j ∨ j = (i + 2) % B ∨ i = (j + 2) % B

def ThreeNear (B i j : ℕ) : Prop :=
  TwoNear B i j ∨ j = (i + 3) % B ∨ i = (j + 3) % B

private theorem index_span_eleven : ∀ i j : Fin 11, i ≠ j →
    ¬ EightEight 11 i.val j.val → ¬ EightEight 11 j.val i.val →
    OneNear 11 i.val j.val := by
  unfold EightEight OneNear
  decide +kernel

private theorem index_span_twelve : ∀ i j : Fin 12, i ≠ j →
    ¬ EightEight 12 i.val j.val → ¬ EightEight 12 j.val i.val →
    TwoNear 12 i.val j.val := by
  unfold EightEight TwoNear OneNear
  decide +kernel

private theorem index_span_thirteen : ∀ i j : Fin 13, i ≠ j →
    ¬ EightEight 13 i.val j.val → ¬ EightEight 13 j.val i.val →
    ThreeNear 13 i.val j.val := by
  unfold EightEight ThreeNear TwoNear OneNear
  decide +kernel

noncomputable section

open scoped Classical

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem not_eightEight (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    ¬ EightEight G.boundary.count i.val j.val := by
  rintro ⟨hne, hf, hb⟩
  apply G.outer_edge_not_eight_eight i j hedge
  · intro he
    exact hne (congrArg Fin.val he)
  · exact hf
  · exact hb

theorem outer_edge_oneNear (hB : G.boundary.count = 11)
    (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    OneNear G.boundary.count i.val j.val := by
  let i' : Fin 11 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let j' : Fin 11 := ⟨j.val, by simpa only [hB] using j.isLt⟩
  have hn : i' ≠ j' := by
    intro h
    apply hedge.1
    exact congrArg G.boundary.owner (Fin.ext (congrArg (fun x : Fin 11 => x.val) h))
  have h := index_span_eleven i' j' hn
    (by simpa only [← hB] using G.not_eightEight i j hedge)
    (by simpa only [← hB] using G.not_eightEight j i (((actualLinkSkeleton G.centers).adj_comm _ _).mp hedge))
  simpa only [← hB] using h

theorem outer_edge_twoNear (hB : G.boundary.count = 12)
    (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    TwoNear G.boundary.count i.val j.val := by
  let i' : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let j' : Fin 12 := ⟨j.val, by simpa only [hB] using j.isLt⟩
  have hn : i' ≠ j' := by
    intro h
    apply hedge.1
    exact congrArg G.boundary.owner (Fin.ext (congrArg (fun x : Fin 12 => x.val) h))
  have h := index_span_twelve i' j' hn
    (by simpa only [← hB] using G.not_eightEight i j hedge)
    (by simpa only [← hB] using G.not_eightEight j i (((actualLinkSkeleton G.centers).adj_comm _ _).mp hedge))
  simpa only [← hB] using h

theorem outer_edge_threeNear (hB : G.boundary.count = 13)
    (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    ThreeNear G.boundary.count i.val j.val := by
  let i' : Fin 13 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let j' : Fin 13 := ⟨j.val, by simpa only [hB] using j.isLt⟩
  have hn : i' ≠ j' := by
    intro h
    apply hedge.1
    exact congrArg G.boundary.owner (Fin.ext (congrArg (fun x : Fin 13 => x.val) h))
  have h := index_span_thirteen i' j' hn
    (by simpa only [← hB] using G.not_eightEight i j hedge)
    (by simpa only [← hB] using G.not_eightEight j i (((actualLinkSkeleton G.centers).adj_comm _ _).mp hedge))
  simpa only [← hB] using h

/-- B11 has no nonboundary outer edge. -/
theorem outer_edge_boundary_eleven (hB : G.boundary.count = 11)
    (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    G.BoundaryPair (G.boundary.owner i) (G.boundary.owner j) := by
  apply (G.boundaryPair_iff_neighbors hedge.1).mpr
  rcases G.outer_edge_oneNear hB i j hedge with h | h
  · have hj : j = G.next i := Fin.ext h
    exact ⟨i, Or.inl ⟨rfl, congrArg G.boundary.owner hj⟩⟩
  · have hi : i = G.next j := Fin.ext h
    exact ⟨j, Or.inr ⟨rfl, congrArg G.boundary.owner hi⟩⟩

end
end DiskCovering.N17.Lower.Classification.PreparedCover
