module

public import DiskCovering.N15.Lower.Classification.FanBounds
public import DiskCovering.N15.Lower.Classification.Census.FourRodGeometry
public import DiskCovering.N15.Lower.Classification.Census.AngleTransport
meta import DiskCovering.N15.Lower.Classification.FanBounds
meta import DiskCovering.N15.Lower.Classification.Census.FourRodGeometry
meta import DiskCovering.N15.Lower.Classification.Census.AngleTransport

@[expose] public section

/-! Four-rod bounds for actual outer chords.

The face, its witness and the two outer owners are all taken from the same
prepared covering.  A block sum is used only after identifying it with
the actual turn difference between the selected boundary contacts.
-/
namespace DiskCovering.N15.Lower.Classification
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

namespace OwnerBlocks

def distance (B i j : Nat) : Nat := (j+B-i)%B

def indices (B i j : Nat) : Finset (Fin B) :=
  Finset.univ.filter (fun k => distance B i k.val ≤ distance B i j)

def expression (B i j : Nat) : DiskCovering.N15.Lower.Classification.Census.TurnExpr :=
  Census.TurnExpr.sum B (fun k : Fin B =>
    if k ∈ indices B i j then DiskCovering.N15.Lower.Classification.Census.sourceGapExpr B k.val
    else Census.TurnExpr.const B 0)

def spanExpression (B i j : Nat) : DiskCovering.N15.Lower.Classification.Census.TurnExpr :=
  Census.TurnExpr.shift
    ((if j+1 = B then 1 else 0)+(if j < i then 1 else 0))
    (Census.TurnExpr.sub B (Census.TurnExpr.basis B ((j+1)%B))
      (Census.TurnExpr.basis B i))

/-- Only finite cyclic-index arithmetic and integer coefficient identities
are checked here; the actual real turns are supplied by the soundness below. -/
def Spec (B : Nat) (i j : Fin B) : Prop :=
  (indices B i.val j.val).card = distance B i.val j.val+1 ∧
  expression B i.val j.val = spanExpression B i.val j.val ∧
  (2*distance B i.val j.val ≤ B → distance B i.val j.val+1 ≤ 7) ∧
  (2*distance B i.val j.val ≤ B ∨ 2*distance B j.val i.val ≤ B)

instance (B : Nat) (i j : Fin B) : Decidable (Spec B i j) := by
  unfold Spec
  infer_instance

private theorem ten_gate : ∀ i j : Fin 10,Spec 10 i j := by native_decide
private theorem eleven_gate : ∀ i j : Fin 11,Spec 11 i j := by native_decide

theorem actual_spec (B : Nat) (hB : B=10 ∨ B=11) (i j : Fin B) : Spec B i j := by
  rcases hB with rfl | rfl
  · exact ten_gate i j
  · exact eleven_gate i j

theorem expression_eval (B i j : Nat) (u : Nat → ℝ) :
    (expression B i j).eval B u =
      ∑ k ∈ indices B i j,DiskCovering.N15.Lower.Classification.Census.cyclicGap B u k.val := by
  rw [expression,Census.TurnExpr.eval_sum]
  have hterms : (∑ k : Fin B,
      (if k ∈ indices B i j then DiskCovering.N15.Lower.Classification.Census.sourceGapExpr B k.val
        else Census.TurnExpr.const B 0).eval B u) =
      ∑ k : Fin B,if k ∈ indices B i j then DiskCovering.N15.Lower.Classification.Census.cyclicGap B u k.val else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ indices B i j
    · simp only [ite_eq_left hk,DiskCovering.N15.Lower.Classification.Census.sourceGapExpr_eval B k.val k.isLt u]
    · simp only [ite_eq_right hk,Census.TurnExpr.eval_const,Int.cast_zero]
  rw [hterms]
  have hf : Finset.univ.filter (fun k : Fin B => k ∈ indices B i j) = indices B i j := by
    ext k
    simp
  rw [← Finset.sum_filter,hf]

end OwnerBlocks

noncomputable section
namespace ActualBoundaryData
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem common_face_contacts_four_rod
    (f : D.prepared.toPreparedCover.Face) (i j : Fin D.prepared.m)
    (hi : i ∈ f.val) (hj : j ∈ f.val) (q q' : Point)
    (hq : VoronoiCell D.prepared.center i q)
    (hq' : VoronoiCell D.prepared.center j q') :
    sqDist q q' ≤ 16*ρ^2 := by
  let w := D.prepared.toPreparedCover.faceWitness f
  have hqi := cell_distance_le D.prepared.cover hq
  have hqj := cell_distance_le D.prepared.cover hq'
  have hwi := D.actual_face_rods f hi
  have hwj := D.actual_face_rods f hj
  have hcomm (p p' : Point) : sqDist p p' = sqDist p' p := by
    unfold sqDist
    ring
  apply DiskCovering.N15.Lower.Classification.Census.four_segment_sqDist q (D.prepared.center i) w
    (D.prepared.center j) q' ρ hqi
  · rw [hcomm]
    exact hwi
  · exact hwj
  · rw [hcomm]
    exact hqj

theorem common_face_contact_turn_alternative (hρ : ρ < radiusMajorant)
    (f : D.prepared.toPreparedCover.Face) (i j : Fin D.prepared.m)
    (hi : i ∈ f.val) (hj : j ∈ f.val) (u v : ℝ)
    (hu : VoronoiCell D.prepared.center i (boundaryPoint u))
    (hv : VoronoiCell D.prepared.center j (boundaryPoint v))
    (hspan0 : 0 ≤ v-u) (hspan1 : v-u ≤ 1) :
    v-u ≤ fourRodCap ∨ 1-fourRodCap ≤ v-u :=
  DiskCovering.N15.Lower.Classification.Census.four_rod_turn_alternative D.prepared.cover.1 hρ.le hspan0 hspan1
    (D.common_face_contacts_four_rod f i j hi hj _ _ hu hv)

theorem responsibility_subset_between_zero_one (owners : Finset (Fin D.boundaryCount)) :
    0 ≤ (∑ i ∈ owners,D.responsibility i) ∧
      (∑ i ∈ owners,D.responsibility i) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => (D.responsibility_pos i).le)
  · rw [← D.responsibility_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners)
      (fun i _ _ => (D.responsibility_pos i).le)

/-- Once the original owner block and its endpoint contacts are identified,
the actual common-face path rules out all long chords for B=10 and permits
only a single isolated-ear span for B=11.  No chord-cap premise remains.
-/
theorem outer_chord_steps_of_actual_contacts (hρ : ρ < radiusMajorant)
    (f : D.prepared.toPreparedCover.Face) (i j : Fin D.prepared.m)
    (hi : i ∈ f.val) (hj : j ∈ f.val)
    (owners : Finset (Fin D.boundaryCount)) {d : Nat}
    (hcard : owners.card = d+1) (hsmall : d+1 ≤ 7)
    (u v : ℝ)
    (hu : VoronoiCell D.prepared.center i (boundaryPoint u))
    (hv : VoronoiCell D.prepared.center j (boundaryPoint v))
    (hspan : v-u = ∑ k ∈ owners,D.responsibility k) :
    d ≤ D.boundaryCount-9 := by
  have hsum := D.responsibility_subset_between_zero_one owners
  have hfour := D.common_face_contact_turn_alternative hρ f i j hi hj u v hu hv
    (by rw [hspan]; exact hsum.1) (by rw [hspan]; exact hsum.2)
  rw [hspan] at hfour
  exact outer_chord_span_bound D.responsibility D.responsibility_sum
    (fun k => (D.responsibility_lt_cap hρ k).le) owners hcard hsmall hfour

/-- Left endpoints, on the actual owner's original common turn lift. -/
def ownerLeftTurns (i : Nat) : ℝ :=
  if hi : i < D.boundaryCount then D.cycle.turns (⟨i,hi⟩ : Fin D.boundaryCount).castSucc
  else 0

theorem ownerLeftTurns_gap (i : Fin D.boundaryCount) :
    DiskCovering.N15.Lower.Classification.Census.cyclicGap D.boundaryCount D.ownerLeftTurns i.val = D.responsibility i := by
  have hB : 0 < D.boundaryCount := D.cycle.count_pos
  by_cases hi : i.val+1 < D.boundaryCount
  · have hmod := Nat.mod_eq_of_lt hi
    have hne : i.val+1 ≠ D.boundaryCount := by omega
    have hnext : (⟨i.val+1,hi⟩ : Fin D.boundaryCount).castSucc = i.succ := Fin.ext rfl
    simp only [DiskCovering.N15.Lower.Classification.Census.cyclicGap,hmod,hne,ite_false,add_zero,
      ownerLeftTurns,dite_eq_left hi,dite_eq_left i.isLt,hnext,responsibility]
  · have hlast : i.val+1 = D.boundaryCount := by have := i.isLt; omega
    have htop : i.succ = Fin.last D.cycle.count := Fin.ext hlast
    simp only [DiskCovering.N15.Lower.Classification.Census.cyclicGap,hlast,Nat.mod_self,ite_eq_left,ownerLeftTurns,
      dite_eq_left hB,dite_eq_left i.isLt,responsibility,htop,D.cycle.period]
    change D.cycle.turns 0 - D.cycle.turns i.castSucc + 1 =
      D.cycle.turns 0 + 1 - D.cycle.turns i.castSucc
    ring

theorem ownerLeftTurns_right (j : Fin D.boundaryCount) :
    D.ownerLeftTurns ((j.val+1)%D.boundaryCount) +
      (if j.val+1 = D.boundaryCount then (1:ℝ) else 0) = D.cycle.turns j.succ := by
  have h := D.ownerLeftTurns_gap j
  have hl : D.ownerLeftTurns j.val = D.cycle.turns j.castSucc := by
    simp only [ownerLeftTurns,dite_eq_left j.isLt]
  simp only [DiskCovering.N15.Lower.Classification.Census.cyclicGap,responsibility,hl] at h
  linarith

/-- Exact telescoping for every cyclic original-owner block, including a
block crossing the chosen turn cut. The identity is interpreted at the
actual left endpoint turns, not at independently chosen real variables. -/
theorem ownerBlock_span (hB : D.boundaryCount=10 ∨ D.boundaryCount=11)
    (i j : Fin D.boundaryCount) :
    D.cycle.turns j.succ + (if j.val < i.val then (1:ℝ) else 0) -
      D.cycle.turns i.castSucc =
        ∑ k ∈ DiskCovering.N15.Lower.Classification.OwnerBlocks.indices D.boundaryCount i.val j.val,D.responsibility k := by
  have hg := DiskCovering.N15.Lower.Classification.OwnerBlocks.actual_spec D.boundaryCount hB i j
  have he := congrArg (fun e : DiskCovering.N15.Lower.Classification.Census.TurnExpr => e.eval D.boundaryCount D.ownerLeftTurns)
    hg.2.1
  have hBp : 0 < D.boundaryCount := D.cycle.count_pos
  rw [DiskCovering.N15.Lower.Classification.OwnerBlocks.expression_eval] at he
  simp_rw [D.ownerLeftTurns_gap] at he
  rw [DiskCovering.N15.Lower.Classification.OwnerBlocks.spanExpression,Census.TurnExpr.eval_shift,
    Census.TurnExpr.eval_sub,
    Census.TurnExpr.eval_basis D.boundaryCount _ (Nat.mod_lt _ hBp),
    Census.TurnExpr.eval_basis D.boundaryCount _ i.isLt] at he
  have hr := D.ownerLeftTurns_right j
  have hl : D.ownerLeftTurns i.val = D.cycle.turns i.castSucc := by
    simp only [ownerLeftTurns,dite_eq_left i.isLt]
  rw [hl] at he
  split_ifs at he hr ⊢ <;> push_cast at he <;> linarith

/-- The short cyclic distance of two actual outer labels on a common face
is at most B-9. All turn/block/contact premises are discharged here. -/
theorem actual_outer_face_distance (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount=10 ∨ D.boundaryCount=11)
    (f : D.prepared.toPreparedCover.Face) (i j : Fin D.boundaryCount)
    (hi : D.cycle.owner i ∈ f.val) (hj : D.cycle.owner j ∈ f.val) :
    min (DiskCovering.N15.Lower.Classification.OwnerBlocks.distance D.boundaryCount i.val j.val)
      (DiskCovering.N15.Lower.Classification.OwnerBlocks.distance D.boundaryCount j.val i.val) ≤ D.boundaryCount-9 := by
  have hforward (a b : Fin D.boundaryCount)
      (ha : D.cycle.owner a ∈ f.val) (hb : D.cycle.owner b ∈ f.val)
      (hshort : 2*DiskCovering.N15.Lower.Classification.OwnerBlocks.distance D.boundaryCount a.val b.val ≤ D.boundaryCount) :
      DiskCovering.N15.Lower.Classification.OwnerBlocks.distance D.boundaryCount a.val b.val ≤ D.boundaryCount-9 := by
    have hs := DiskCovering.N15.Lower.Classification.OwnerBlocks.actual_spec D.boundaryCount hB a b
    let u := D.cycle.turns a.castSucc
    let v := D.cycle.turns b.succ + (if b.val < a.val then (1:ℝ) else 0)
    have hu : VoronoiCell D.prepared.center (D.cycle.owner a) (boundaryPoint u) :=
      (D.cycle.arc_endpoints a).1
    have hv : VoronoiCell D.prepared.center (D.cycle.owner b) (boundaryPoint v) := by
      have hp : boundaryPoint v = boundaryPoint (D.cycle.turns b.succ) := by
        dsimp [v]
        split_ifs <;> simp only [boundaryPoint_period_one,add_zero]
      rw [hp]
      exact (D.cycle.arc_endpoints b).2
    exact D.outer_chord_steps_of_actual_contacts hρ f (D.cycle.owner a)
      (D.cycle.owner b) ha hb (DiskCovering.N15.Lower.Classification.OwnerBlocks.indices D.boundaryCount a.val b.val)
      hs.1 (hs.2.2.1 hshort) u v hu hv (D.ownerBlock_span hB a b)
  rcases (DiskCovering.N15.Lower.Classification.OwnerBlocks.actual_spec D.boundaryCount hB i j).2.2.2 with h | h
  · exact (Nat.min_le_left _ _).trans (hforward i j hi hj h)
  · exact (Nat.min_le_right _ _).trans (hforward j i hj hi h)

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
