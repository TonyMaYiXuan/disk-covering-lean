module

public import DiskCovering.N27.Lower.Exact.BoundaryCycleRelabel
public import DiskCovering.N27.Lower.Classification.BoundaryGraph
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual

@[expose] public section

/-! One actual complete central boundary, with arbitrary cardinalities
and two fixed finite-cycle coordinate maps. All faces and site labels
below are those of the original competitor. In particular, no annular
monotonicity or graph completeness is part of this interface. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open scoped Classical
noncomputable section

structure ActualBoundaryDiagram {R : ℝ} {b k : ℕ}
    (C : ActualCompetitor R) (support : Fin k → Fin b) where
  owner_count : C.owners.card=b
  shell_count : C.interfaceShell.card=k
  relabel : Exact.BoundaryCycleRelabel b k
  support_binding : ∀ j,
    BoundaryLabels.support C owner_count shell_count (relabel.edge j)=relabel.owner (support j)

namespace ActualBoundaryDiagram
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

theorem count (D : ActualBoundaryDiagram C u) : C.ownerCycle.count=b :=
  C.ownerCycle_count.trans D.owner_count

def owner (i : Fin b) : Fin C.siteCount :=
  BoundaryLabels.center C D.owner_count D.shell_count
    (BoundaryLabels.ownerLabel (D.relabel.owner i))
def shell (j : Fin k) : Fin C.siteCount :=
  BoundaryLabels.center C D.owner_count D.shell_count
    (BoundaryLabels.shellLabel (D.relabel.shell j))
def outerFace (j : Fin k) : C.Face :=
  BoundaryLabels.face C D.shell_count (D.relabel.edge j)
def innerFace (j : Fin k) : C.Face :=
  C.actualBoundary.insideFace (BoundaryLabels.shellEquiv C D.shell_count (D.relabel.edge j))

theorem owner_binding (i : Fin b) : D.owner i=
    C.ownerCycle.owner (Fin.cast D.count.symm (D.relabel.owner i)) := by
  rw [owner,BoundaryLabels.center_owner]
  rfl

theorem owner_injective : Function.Injective D.owner := by
  intro a b hab
  have h := BoundaryLabels.center_injective C D.owner_count D.shell_count hab
  have hv := congrArg Fin.val h
  change (D.relabel.owner a).val=(D.relabel.owner b).val at hv
  exact D.relabel.owner.injective (Fin.ext hv)

theorem shell_injective : Function.Injective D.shell := by
  intro a c hac
  have h := BoundaryLabels.center_injective C D.owner_count D.shell_count hac
  have hv := congrArg Fin.val h
  apply D.relabel.shell.injective
  apply Fin.ext
  change b+(D.relabel.shell a).val=b+(D.relabel.shell c).val at hv
  omega

theorem owner_ne_shell (i : Fin b) (j : Fin k) : D.owner i≠D.shell j := by
  rw [owner,shell,BoundaryLabels.center_owner,BoundaryLabels.center_shell]
  exact BoundaryLabels.owner_ne_shell C D.owner_count D.shell_count
    (D.relabel.owner i) (D.relabel.shell j)

theorem owner_mem (i : Fin b) : D.owner i∈C.owners := by
  rw [owner,BoundaryLabels.center_owner]
  exact (C.ownerCycle_exact _).mpr ⟨_,rfl⟩

theorem owner_surjective {v : Fin C.siteCount} (hv : v∈C.owners) :
    ∃ i : Fin b,D.owner i=v := by
  obtain ⟨j,hj⟩ := (C.ownerCycle_exact v).mp hv
  let e : Fin b ≃ Fin C.ownerCycle.count := D.relabel.owner.trans (finCongr D.count.symm)
  obtain ⟨i,hi⟩ := e.surjective j
  refine ⟨i,?_⟩
  rw [owner,BoundaryLabels.center_owner]
  change C.ownerCycle.owner (e i)=v
  rw [hi,hj]

theorem shell_mem (j : Fin k) : D.shell j∈C.interfaceShell := by
  rw [shell,BoundaryLabels.center_shell]
  exact C.actualBoundary.vertex_mem _

theorem shell_surjective {v : Fin C.siteCount} (hv : v∈C.interfaceShell) :
    ∃ j : Fin k,D.shell j=v := by
  rw [← C.actualBoundary_vertex_image] at hv
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  obtain ⟨a,ha⟩ := (BoundaryLabels.shellEquiv C D.shell_count).surjective i
  obtain ⟨j,hj⟩ := D.relabel.shell.surjective a
  refine ⟨j,?_⟩
  simp only [shell,BoundaryLabels.center_shell,hj,ha,hi]

theorem outer_labels (j : Fin k) : (D.outerFace j).val=
    {D.shell j,D.shell (finRotate k j),D.owner (u j)} := by
  have h := BoundaryLabels.face_labels C D.owner_count D.shell_count (D.relabel.edge j)
  rw [D.support_binding] at h
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simpa only [outerFace,shell,owner,ha,hb] using h
  · simpa only [outerFace,shell,owner,ha,hb,Finset.insert_comm] using h

theorem inner_members (j : Fin k) :
    D.shell j∈(D.innerFace j).val ∧ D.shell (finRotate k j)∈(D.innerFace j).val := by
  let a := BoundaryLabels.shellEquiv C D.shell_count (D.relabel.edge j)
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (C.actualBoundary.insideFace a) (C.actualBoundary.inside_edge a)
  rw [← BoundaryLabels.shellEquiv_rotate] at hb
  rcases D.relabel.shell_edge j with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · constructor
    · simpa only [shell,BoundaryLabels.center_shell,innerFace,a,h0] using ha
    · simpa only [shell,BoundaryLabels.center_shell,innerFace,a,h1] using hb
  · constructor
    · simpa only [shell,BoundaryLabels.center_shell,innerFace,a,h0] using hb
    · simpa only [shell,BoundaryLabels.center_shell,innerFace,a,h1] using ha

theorem inner_subset (j : Fin k) : (D.innerFace j).val⊆C.block :=
  C.actualBoundary.inside_subset _

theorem shell_size (D : ActualBoundaryDiagram C u) : 8≤k := by
  rw [← D.shell_count]
  exact C.interfaceShell_ge_eight

theorem next_ne (D : ActualBoundaryDiagram C u) (j : Fin k) : j≠finRotate k j := by
  intro h
  have hv := congrArg Fin.val h
  rw [FiniteDirectedCycles.finRotate_val] at hv
  have hk := D.shell_size
  have hj := j.isLt
  by_cases hlast : j.val+1<k
  · rw [Nat.mod_eq_of_lt hlast] at hv
    omega
  · have he : j.val+1=k := by omega
    rw [he,Nat.mod_self] at hv
    omega

theorem support_left_adj (j : Fin k) :
    VoronoiAdjacent C.centers (D.owner (u j)) (D.shell j) := by
  apply C.face_adjacency (D.outerFace j)
  · rw [D.outer_labels]; simp
  · rw [D.outer_labels]; simp
  · exact D.owner_ne_shell _ _

theorem support_right_adj (j : Fin k) :
    VoronoiAdjacent C.centers (D.owner (u j)) (D.shell (finRotate k j)) := by
  apply C.face_adjacency (D.outerFace j)
  · rw [D.outer_labels]; simp
  · rw [D.outer_labels]; simp
  · exact D.owner_ne_shell _ _

theorem shell_adj (j : Fin k) :
    VoronoiAdjacent C.centers (D.shell j) (D.shell (finRotate k j)) := by
  exact C.face_adjacency (D.outerFace j)
    (by rw [D.outer_labels]; simp) (by rw [D.outer_labels]; simp)
    (fun h => D.next_ne j (D.shell_injective h))

theorem owner_path_span_three (hb : b≤16) {a c : Fin b}
    (p : (VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner a) (D.owner c))
    (hp : p.length≤3) :
    ShortPaths.cyclicSpan (D.relabel.owner a) (D.relabel.owner c)≤b-10 := by
  have ha : D.owner a=C.ownerCycle.owner
      (BoundaryLabels.ownerIndex C D.owner_count (D.relabel.owner a)) := by
    rw [owner,BoundaryLabels.center_owner]
  have hc : D.owner c=C.ownerCycle.owner
      (BoundaryLabels.ownerIndex C D.owner_count (D.relabel.owner c)) := by
    rw [owner,BoundaryLabels.center_owner]
  have hcast : ∀ (u v : Fin C.siteCount),D.owner a=u → D.owner c=v →
      (∀ (q : (VoronoiInteriorLink.siteGraph C.centers).Walk u v),q.length≤3 →
        ShortPaths.cyclicSpan (D.relabel.owner a) (D.relabel.owner c)≤b-10) →
      ShortPaths.cyclicSpan (D.relabel.owner a) (D.relabel.owner c)≤b-10 := by
    intro u v hu hv H
    subst hu hv
    exact H p hp
  refine hcast _ _ ha hc fun q hq => ?_
  have h := C.owner_three_edge_span (by rw [D.owner_count]; exact hb) q hq
  simpa only [ShortPaths.cyclicSpan,BoundaryLabels.ownerIndex,Fin.val_cast,
    D.count,D.owner_count] using h

theorem third_mem_block (j : Fin k) :
    ∃ v : Fin C.siteCount,v∈C.block ∧ v≠D.shell j ∧
      v≠D.shell (finRotate k j) ∧
      (D.innerFace j).val={D.shell j,D.shell (finRotate k j),v} := by
  obtain ⟨v,hv,hv0,hv1⟩ := face_exists_third_label (D.innerFace j)
    (D.shell j) (D.shell (finRotate k j))
  exact ⟨v,D.inner_subset j hv,hv0,hv1,
    (D.innerFace j).eq_three_members
      (fun h => D.next_ne j (D.shell_injective h)) hv0.symm hv1.symm
      (D.inner_members j).1 (D.inner_members j).2 hv⟩



end ActualBoundaryDiagram
end
end DiskCovering.N27.Classification
