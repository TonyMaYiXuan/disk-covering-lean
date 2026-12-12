module

public import DiskCovering.N29.Lower.B15.OwnerFace
public import DiskCovering.N29.Lower.B18.Ears
public import DiskCovering.N29.Lower.Residual.Bridge.Turns
meta import DiskCovering.N29.Lower.B15.OwnerFace
meta import DiskCovering.N29.Lower.Residual.Bridge.Turns

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOwner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim arcStart arcTurnCap cycleNext diskEdges positiveOwners rimEdges)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Residual.Bridge.Receiver.BridgeLeaf Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
abbrev OwnerSlot := Fin 15
def owner (D : PhysicalDiagram d mark r) (B : (positiveOwners d).card=15) (i : OwnerSlot) :=
  D.owner (finCongr B.symm i)

private theorem cast_next {m : ℕ} (eq : 15=m) (i : OwnerSlot) :
    finCongr eq (i+1)=cycleNext (finCongr eq i) := by
  subst m; apply Fin.ext; rfl
private theorem cast_steps {m : ℕ} (eq : 15=m) (i j : OwnerSlot) :
    steps (finCongr eq i) (finCongr eq j)=steps i j := by subst m; rfl
private theorem cast_image {m : ℕ} (e : m=15) (o : Fin m→Fin n) :
    Finset.univ.image (fun i : OwnerSlot => o (finCongr e.symm i))=Finset.univ.image o := by subst m; rfl

theorem rim (D : PhysicalDiagram d mark r) (B : (positiveOwners d).card=15) (i : OwnerSlot) :
    ({owner D B i,owner D B (i+1)}:Finset (Fin n))∈rimEdges D.labels.2 := by
  dsimp only [owner]
  rw [cast_next]
  apply Finset.mem_image.mpr
  let j := finCongr B.symm i
  refine ⟨(D.owner j, D.owner (cycleNext j)), ?_, rfl⟩
  rw [←D.listed.2.2]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (finCongr B.symm i))

private theorem four_margin : (4:ℝ)*(Root.cap:ℝ)<2*Real.sin (Real.pi*(3/20)) := by
  have s := (Exact.Interval.RationalTrig.sinTurnBounds_sound (3/40) (45/100) 1 (by native_decide)).1
  have same : 2*Real.pi*((3/40:ℚ):ℝ)=Real.pi*(3/20) := by push_cast; ring
  rw [same] at s
  norm_num [Root.cap] at s ⊢
  linarith

private theorem finite_steps : ∀ i j : OwnerSlot,3≤steps i j → steps i j≤7 →
    (steps i (j+1):ℚ)*arcTurnCap<1-3/20 ∧ (steps (j+1) i:ℚ)*arcTurnCap<1-3/20 ∧ i≠j+1 := by native_decide
private theorem split_pair : ∀ i j : OwnerSlot, i≠j →
    (j=i+1 ∨ i=j+1) ∨ (j=(i+1)+1 ∨ i=(j+1)+1) ∨
      (3≤steps i j ∧ steps i j≤7) ∨ (3≤steps j i ∧ steps j i≤7) := by decide

private theorem long_impossible (D : PhysicalDiagram d mark r) (B : (positiveOwners d).card=15)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (i j : OwnerSlot)
    (edge : owner D B j∈neighbors D.labels.1 (owner D B i)) (lo : 3≤steps i j) (hi : steps i j≤7) :
    False := by
  let e := finCongr B.symm
  obtain ⟨a,b,ne⟩ := finite_steps i j lo hi
  have fw : (steps (e i) (e (j+1)):ℝ)*(arcTurnCap:ℝ)<1-(3/20:ℝ) := by
    rw [cast_steps]
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
      using (show (_ : ℝ) < _ from Rat.cast_lt.mpr a)
  have bw : (steps (e (j+1)) (e i):ℝ)*(arcTurnCap:ℝ)<1-(3/20:ℝ) := by
    rw [cast_steps]
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
      using (show (_ : ℝ) < _ from Rat.cast_lt.mpr b)
  have one := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc
    (D.arcs.closed_arcs.cell_at (e i) ⟨le_rfl,D.arcs.closed_arcs.2.1 _⟩))
  have endRod : length (vsub (arcStart D.turns (e (j+1))) (d (owner D B j)))≤r := by
    dsimp only [e]; rw [cast_next,←D.arcs.closed_arcs.switch_next]
    exact length_le_radius_of_sqDist_le hc.1 (D.arcs.closed_arcs.switch_incidence hc (e j)).2.2
  have mid := edge_length D hc edge
  have h1 := length_vsub_triangle (arcStart D.turns (e i)) (d (owner D B i)) (arcStart D.turns (e (j+1)))
  have h2 := length_vsub_triangle (d (owner D B i)) (d (owner D B j)) (arcStart D.turns (e (j+1)))
  rw [length_vsub_swap (d (owner D B j)) (arcStart D.turns (e (j+1)))] at h2
  change length (vsub (arcStart D.turns (e i)) (d (owner D B i)))≤r at one
  have distance : length (vsub (arcStart D.turns (e i)) (arcStart D.turns (e (j+1)))) ≤ (4:ℝ)*r := by
    calc
      _ ≤ r+(2*r+r) := h1.trans (add_le_add one (h2.trans (add_le_add mid endRod)))
      _ = _ := by ring
  have castCut : ((3/20 : ℚ) : ℝ) = (3/20 : ℝ) := by norm_num
  have cutLo : 0 ≤ ((3/20 : ℚ) : ℝ) := by rw [castCut]; norm_num
  have cutHi : ((3/20 : ℚ) : ℝ) ≤ 1/2 := by rw [castCut]; norm_num
  have lower : liftDiff D.turns (e i) (e (j+1)) < (3/20 : ℝ) := by
    rw [← castCut]
    apply lifted_short_of_rod D hu 4 (3/20) cutLo cutHi
    · rw [castCut]; exact fw
    · simpa only [Nat.cast_ofNat] using distance
    · simpa only [castCut, Nat.cast_ofNat] using four_margin
  have upper := (lifted_step_bound D.arcs (e (j+1)) (e i)).trans_lt bw
  have ne' : (e i).val≠(e (j+1)).val := fun h => ne (e.injective (Fin.ext h))
  have sum : liftDiff D.turns (e i) (e (j+1))+liftDiff D.turns (e (j+1)) (e i)=1 := by
    rcases lt_or_gt_of_ne ne' with h|h <;> simp [liftDiff,h,not_lt_of_gt h] <;> ring
  linarith only [lower, upper, sum]

/-- Every true edge with two original owner endpoints is a rim edge. The
two-step case uses irredundancy to fill the original triangular clique. -/
theorem no_interior_chord (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (B : (positiveOwners d).card=15) :
    ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2 := by
  let o := owner D B
  have labels : Finset.univ.image o=positiveOwners d := (cast_image B D.owner).trans D.listed.2.1
  have owned (i : OwnerSlot) : o i∈positiveOwners d := labels ▸ Finset.mem_image_of_mem o (Finset.mem_univ i)
  have rimEdge (i : OwnerSlot) : o (i+1)∈neighbors D.labels.1 (o i) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (rim D B i))
  have two (i : OwnerSlot) (h : o (i+1+1)∈neighbors D.labels.1 (o i)) : False := by
    have f := original_three D (rimEdge i) (rimEdge (i+1)) (neighbor_symm h)
    apply no_owner_face D M hu B f
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨owned i, owned (i+1), owned (i+1+1)⟩
  intro edge E S
  obtain ⟨f,_,pair⟩ := Finset.mem_biUnion.mp E
  obtain ⟨_,card⟩ := Finset.mem_powersetCard.mp pair
  obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp card
  subst edge
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (labels.symm ▸ S (Finset.mem_insert_self x _))
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (labels.symm ▸ S (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  have adj := mem_neighbors.mpr E
  rcases split_pair i j (fun e => xy (congrArg o e)) with (h|h)|(h|h)|h|h
  · rw [h]; exact rim D B i
  · rw [h,Finset.pair_comm]; exact rim D B j
  · rw [h] at adj; exact (two i adj).elim
  · have rev := neighbor_symm adj; rw [h] at rev; exact (two j rev).elim
  · exact (long_impossible D B M.covering hu i j adj h.1 h.2).elim
  · exact (long_impossible D B M.covering hu j i (neighbor_symm adj) h.1 h.2).elim

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOwner
