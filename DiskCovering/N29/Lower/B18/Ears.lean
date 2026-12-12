module

public import DiskCovering.N29.Lower.B18.ShortChords
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N29.Lower.B18.ShortChords

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (NineLabels slot slot_succ slot_zero)
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim normalized_edges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors shell)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators Classical
noncomputable section

theorem neighbor_symm {n : ℕ} {F : FaceSet n} {i j : Fin n}
    (h : j∈neighbors F i) : i∈neighbors F j :=
  mem_neighbors.mpr (by simpa only [Finset.pair_comm] using mem_neighbors.mp h)

theorem adjacent_of_face {n : ℕ} {F : FaceSet n} {f : Finset (Fin n)} (hf : f∈F)
    {i j : Fin n} (hne : i≠j) (hi : i∈f) (hj : j∈f) : j∈neighbors F i := by
  apply mem_neighbors.mpr
  apply Finset.mem_biUnion.mpr
  refine ⟨f,hf,Finset.mem_powersetCard.mpr ⟨?_,by simp [hne]⟩⟩
  intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hi
  · exact hj

theorem original_three {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {i j k : Fin n} (hij : j∈neighbors D.labels.1 i)
    (hjk : k∈neighbors D.labels.1 j) (hki : i∈neighbors D.labels.1 k) :
    ({i,j,k} : Finset (Fin n))∈D.labels.1 := by
  obtain ⟨_,_,_,e,C,ha,hh,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  have lift {a b : Fin n} (h : b∈neighbors D.labels.1 a) : VoronoiAdjacent e a b := by
    apply (pair_mem_voronoiEdges_iff e a b).mp
    rw [← normalized_edges C ha.normalized hh,hF]
    exact mem_neighbors.mp h
  exact hF ▸ Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces ha.normalized ha.privatePoints
    (lift hij) (lift hjk) (lift hki)

theorem row_step {n : ℕ} {F : FaceSet n} {S O : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels S O F v o) (i : Fin 9) : v (slot i 1)∈neighbors F (v i) := by
  have ne : ∀ j : Fin 9,j≠slot j 1 := by native_decide
  have one : slot i 1=finRotate 9 i := by simpa only [slot_zero] using slot_succ i 0
  apply adjacent_of_face (P.2.2.2 i) (P.1.ne (ne i)) (by simp)
  simp [one]

def twoStepFace {n : ℕ} (v : Fin 9→Fin n) (i : Fin 9) : Finset (Fin n) :=
  {v i,v (slot i 1),v (slot i 2)}

theorem true_ear {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    {i : Fin 9} (chord : v (slot i 2)∈neighbors D.labels.1 (v i)) :
    twoStepFace v i∈onBlock D.labels.1 Q := by
  have mem (j : Fin 9) : v j∈Q :=
    (Finset.mem_filter.mp (show v j∈shell Q (positiveOwners d) D.labels.1 from
      P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))).1
  refine Finset.mem_filter.mpr ⟨original_three D (row_step P i)
    (by simpa only [slot_add] using row_step P (slot i 1)) (neighbor_symm chord),?_⟩
  intro j hj
  simp only [twoStepFace,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl <;> exact mem _

theorem pair_at_most_two {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {i j : Fin n} (hne : i≠j) :
    (D.labels.1.filter (fun f => i∈f ∧ j∈f)).card≤2 := by
  let E : Finset (Fin n) := {i,j}
  have hE : E.card=2 := by simp [E,hne]
  have eq : D.labels.1.filter (fun f => i∈f ∧ j∈f) = D.labels.1.filter (fun f => E⊆f) := by
    congr 1
    funext f
    exact propext (by simp [E, Finset.insert_subset_iff])
  rw [eq]
  by_cases nonempty : (D.labels.1.filter (fun f => E⊆f)).Nonempty
  · obtain ⟨f,hf⟩ := nonempty
    obtain ⟨hf,sub⟩ := Finset.mem_filter.mp hf
    rw [D.incidences.recurs.edge_incidence hf sub hE]; split <;> decide
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem perimeter_at_most_one {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (i : Fin 9) :
    ((onBlock D.labels.1 Q).filter (fun f => v i∈f ∧ v (slot i 1)∈f)).card≤1 := by
  let a := v i
  let b := v (slot i 1)
  let F := D.labels.1.filter (fun f => a∈f ∧ b∈f)
  let f : Finset (Fin n) := {a,b,o i}
  have one : slot i 1=finRotate 9 i := by simpa only [slot_zero] using slot_succ i 0
  have fmem : f∈F := by
    apply Finset.mem_filter.mpr
    exact ⟨by simpa [f,a,b,one] using P.2.2.2 i,by simp [f]⟩
  have sub : (onBlock D.labels.1 Q).filter (fun g => a∈g ∧ b∈g) ⊆ F.erase f := by
    intro g hg
    obtain ⟨hg,hpair⟩ := Finset.mem_filter.mp hg
    obtain ⟨hmem,hQ⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨hmem,hpair⟩⟩
    rintro rfl
    exact Finset.disjoint_left.mp A.nonowners (hQ (by simp [f])) (P.2.2.1 i)
  have ne : ∀ j : Fin 9,j≠slot j 1 := by native_decide
  have hc : F.card≤2 := pair_at_most_two D (P.1.ne (ne i))
  have card := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem fmem] at card
  exact card.trans (Nat.sub_le_sub_right hc 1)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
