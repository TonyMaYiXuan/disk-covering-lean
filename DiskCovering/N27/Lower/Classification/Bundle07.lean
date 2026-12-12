module

public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Classification.BoundaryGraph
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
public import DiskCovering.N27.Lower.Classification.SupportSecondPrice
public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.N27.Lower.Classification.OneDeepEndpoints
public import DiskCovering.N27.Lower.Classification.FifteenSupportPrice
public import DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator
public import DiskCovering.N27.Lower.Classification.OneDeepCentralPartition
public import DiskCovering.N27.Lower.Classification.ShellChordFilling
public import DiskCovering.N27.Lower.Classification.ShellCycleCoordinates
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Classification.Bundle05
public import DiskCovering.N27.Lower.Classification.OneDeepRows

@[expose] public section

open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_quarter upperRadius)

section
/-! One actual complete central boundary, with arbitrary cardinalities
and two fixed finite-cycle coordinate maps. All faces and site labels
below are those of the original competitor. In particular, no annular
monotonicity or graph completeness is part of this interface. -/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section

structure ActualBoundaryDiagram {R : ℝ} {b k : ℕ}
    (C : ActualCompetitor R) (support : Fin k → Fin b) where
  owner_count : C.owners.card=b
  shell_count : C.interfaceShell.card=k
  relabel : DiskCovering.N27.Lower.Exact.BoundaryCycleRelabel b k
  support_binding : ∀ j,
    BoundaryLabels.support C owner_count shell_count (relabel.edge j)=relabel.owner (support j)

namespace ActualBoundaryDiagram
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

theorem count (D : ActualBoundaryDiagram C u) : C.ownerCycle.count=b :=
  C.ownerCycle_count.trans D.owner_count

def owner (i : Fin b) : Fin C.siteCount :=
  DiskCovering.N27.Lower.Classification.BoundaryLabels.center C D.owner_count D.shell_count
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (D.relabel.owner i))
def shell (j : Fin k) : Fin C.siteCount :=
  DiskCovering.N27.Lower.Classification.BoundaryLabels.center C D.owner_count D.shell_count
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellLabel (D.relabel.shell j))
def outerFace (j : Fin k) : C.Face :=
  DiskCovering.N27.Lower.Classification.BoundaryLabels.face C D.shell_count (D.relabel.edge j)
def innerFace (j : Fin k) : C.Face :=
  C.actualBoundary.insideFace (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (D.relabel.edge j))

theorem owner_binding (i : Fin b) : D.owner i=
    C.ownerCycle.owner (Fin.cast D.count.symm (D.relabel.owner i)) := by
  rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  rfl

theorem owner_injective : Function.Injective D.owner := by
  intro a b hab
  have h := DiskCovering.N27.Lower.Classification.BoundaryLabels.center_injective C D.owner_count D.shell_count hab
  have hv := congrArg Fin.val h
  change (D.relabel.owner a).val=(D.relabel.owner b).val at hv
  exact D.relabel.owner.injective (Fin.ext hv)

theorem shell_injective : Function.Injective D.shell := by
  intro a c hac
  have h := DiskCovering.N27.Lower.Classification.BoundaryLabels.center_injective C D.owner_count D.shell_count hac
  have hv := congrArg Fin.val h
  apply D.relabel.shell.injective
  apply Fin.ext
  change b+(D.relabel.shell a).val=b+(D.relabel.shell c).val at hv
  omega

theorem owner_ne_shell (i : Fin b) (j : Fin k) : D.owner i≠D.shell j := by
  rw [owner,shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]
  exact DiskCovering.N27.Lower.Classification.BoundaryLabels.owner_ne_shell C D.owner_count D.shell_count
    (D.relabel.owner i) (D.relabel.shell j)

theorem owner_mem (i : Fin b) : D.owner i∈C.owners := by
  rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  exact (C.ownerCycle_exact _).mpr ⟨_,rfl⟩

theorem owner_surjective {v : Fin C.siteCount} (hv : v∈C.owners) :
    ∃ i : Fin b,D.owner i=v := by
  obtain ⟨j,hj⟩ := (C.ownerCycle_exact v).mp hv
  let e : Fin b ≃ Fin C.ownerCycle.count := D.relabel.owner.trans (finCongr D.count.symm)
  obtain ⟨i,hi⟩ := e.surjective j
  refine ⟨i,?_⟩
  rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  change C.ownerCycle.owner (e i)=v
  rw [hi,hj]

theorem shell_mem (j : Fin k) : D.shell j∈C.interfaceShell := by
  rw [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]
  exact C.actualBoundary.vertex_mem _

theorem shell_surjective {v : Fin C.siteCount} (hv : v∈C.interfaceShell) :
    ∃ j : Fin k,D.shell j=v := by
  rw [← C.actualBoundary_vertex_image] at hv
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  obtain ⟨a,ha⟩ := (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count).surjective i
  obtain ⟨j,hj⟩ := D.relabel.shell.surjective a
  refine ⟨j,?_⟩
  simp only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,hj,ha,hi]

theorem outer_labels (j : Fin k) : (D.outerFace j).val=
    {D.shell j,D.shell (finRotate k j),D.owner (u j)} := by
  have h := DiskCovering.N27.Lower.Classification.BoundaryLabels.face_labels C D.owner_count D.shell_count (D.relabel.edge j)
  rw [D.support_binding] at h
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simpa only [outerFace,shell,owner,ha,hb] using h
  · simpa only [outerFace,shell,owner,ha,hb,Finset.insert_comm] using h

theorem inner_members (j : Fin k) :
    D.shell j∈(D.innerFace j).val ∧ D.shell (finRotate k j)∈(D.innerFace j).val := by
  let a := DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (D.relabel.edge j)
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (C.actualBoundary.insideFace a) (C.actualBoundary.inside_edge a)
  rw [← DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate] at hb
  rcases D.relabel.shell_edge j with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · constructor
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,a,h0] using ha
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,a,h1] using hb
  · constructor
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,a,h0] using hb
    · simpa only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,innerFace,a,h1] using ha

theorem inner_subset (j : Fin k) : (D.innerFace j).val⊆C.block :=
  C.actualBoundary.inside_subset _

theorem shell_size (D : ActualBoundaryDiagram C u) : 8≤k := by
  rw [← D.shell_count]
  exact C.interfaceShell_ge_eight

theorem next_ne (D : ActualBoundaryDiagram C u) (j : Fin k) : j≠finRotate k j := by
  intro h
  have hv := congrArg Fin.val h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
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
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner a) (D.owner c))
    (hp : p.length≤3) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (D.relabel.owner a) (D.relabel.owner c)≤b-10 := by
  have ha : D.owner a=C.ownerCycle.owner
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.owner a)) := by
    rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  have hc : D.owner c=C.ownerCycle.owner
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.owner c)) := by
    rw [owner,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  have hcast : ∀ (u v : Fin C.siteCount),D.owner a=u → D.owner c=v →
      (∀ (q : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk u v),q.length≤3 →
        DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (D.relabel.owner a) (D.relabel.owner c)≤b-10) →
      DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (D.relabel.owner a) (D.relabel.owner c)≤b-10 := by
    intro u v hu hv H
    subst hu hv
    exact H p hp
  refine hcast _ _ ha hc fun q hq => ?_
  have h := C.owner_three_edge_span (by rw [D.owner_count]; exact hb) q hq
  simpa only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex,Fin.val_cast,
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
end DiskCovering.N27.Lower.Classification
end

section
/-! The complete actual eighteen-owner input to the one-deep prices.
The common F₂ cycle, all physical support fibers, and the unique original
deep label are retained. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Classification.SupportAccounting
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem eighteen_shell_card (hB : C.owners.card = 18) : C.interfaceShell.card = 8 :=
  congrArg DiskCovering.N27.Lower.Classification.ParentDomain.shell (C.actual_eighteen_counts hB)

theorem eighteen_boundary_length (hB : C.owners.card = 18) :
    C.boundaryCycleOfBlock.length = 8 :=
  C.interfaceShell_card_eq_cycle_length.symm.trans (C.eighteen_shell_card hB)

theorem eighteen_no_auxiliary (hB : C.owners.card = 18) : C.outsideBlock.card = 0 :=
  congrArg DiskCovering.N27.Lower.Classification.ParentDomain.auxiliary (C.actual_eighteen_counts hB)

/-- Exactly the two physical patterns consumed by the one-deep proof.
In particular a separate assumption excluding two repeated owners is not
hidden in the nine radius-band certificates. -/
theorem eighteen_support_patterns (hB : C.owners.card = 18) :
    (∀ o, multiplicity C.cycleSupportOwner o ≤ 2) ∧
      (((singles C.cycleSupportOwner).card = 8 ∧ (repeated C.cycleSupportOwner).card = 0) ∨
        ((singles C.cycleSupportOwner).card = 6 ∧ (repeated C.cycleSupportOwner).card = 1)) :=
  eight_eighteen_multiplicity_patterns_of_counts C.cycleSupportOwner
    (C.eighteen_boundary_length hB) hB C.actual_cycle_second_paid_bound

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Exact half-incidence accounting.  A physical owner is paid once, a
physical shell vertex is paid once, and each shell edge receives the mean
of its two endpoint prices.  Repeated owners may occur anywhere in the
cycle.  No cyclic monotonicity of the support word is used. -/
namespace DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting
open DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped BigOperators

theorem sum_fibers {k b : ℕ} (owner : Fin k → Fin b) (f : Fin k → ℝ) :
    (∑ o ∈ used owner, ∑ i ∈ Finset.univ.filter (fun i => owner i = o), f i) =
      ∑ i : Fin k, f i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : owner i ∈ used owner := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp [hmem]

theorem sum_owner_weighted {k b : ℕ} (owner : Fin k → Fin b)
    (w : Fin b → ℝ) (f : Fin k → ℝ) :
    (∑ i : Fin k, w (owner i) * f i) =
      ∑ o ∈ used owner, w o * ∑ i ∈ Finset.univ.filter (fun i => owner i = o), f i := by
  rw [← sum_fibers owner (fun i => w (owner i) * f i)]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem sum_owner_share {k b : ℕ} (owner : Fin k → Fin b) (f : Fin b → ℝ) :
    (∑ i : Fin k, f (owner i) / multiplicity owner (owner i)) =
      ∑ o ∈ used owner, f o := by
  rw [← sum_fibers owner (fun i => f (owner i) / multiplicity owner (owner i))]
  apply Finset.sum_congr rfl
  intro o ho
  have hm : (multiplicity owner o : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (multiplicity_pos owner ho))
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => owner i = o), f o / multiplicity owner o := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = (multiplicity owner o : ℝ) * (f o / multiplicity owner o) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by field_simp [hm]

theorem vertex_half_sum {k : ℕ} (next : Equiv.Perm (Fin k)) (v : Fin k → ℝ) :
    (∑ i : Fin k, (v i + v (next i)) / 2) = ∑ i : Fin k, v i := by
  rw [(Finset.sum_div Finset.univ (fun i => v i + v (next i)) 2).symm,
    Finset.sum_add_distrib, Equiv.sum_comp next v]
  ring

noncomputable def direction {k b : ℕ} (owner : Fin k → Fin b) (eta common : Fin b → ℝ)
    (endpoint : Fin k → ℝ) : ℝ :=
  ∑ o ∈ used owner, ((1 - eta o) *
    ∑ i ∈ Finset.univ.filter (fun i => owner i = o), endpoint i + eta o * common o)

noncomputable def contribution {k b : ℕ} (owner : Fin k → Fin b) (next : Equiv.Perm (Fin k))
    (eta common outer : Fin b → ℝ) (endpoint vertex : Fin k → ℝ) (i : Fin k) : ℝ :=
  (1 - eta (owner i)) * endpoint i +
    (eta (owner i) * common (owner i) + outer (owner i)) / multiplicity owner (owner i) +
      (vertex i + vertex (next i)) / 2

theorem contribution_sum {k b : ℕ} (owner : Fin k → Fin b) (next : Equiv.Perm (Fin k))
    (eta common outer : Fin b → ℝ) (endpoint vertex : Fin k → ℝ) :
    (∑ i : Fin k, contribution owner next eta common outer endpoint vertex i) =
      direction owner eta common endpoint + (∑ o ∈ used owner, outer o) +
        ∑ i : Fin k, vertex i := by
  unfold contribution
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_owner_weighted owner (fun o => 1 - eta o) endpoint,
    sum_owner_share owner (fun o => eta o * common o + outer o),
    vertex_half_sum, Finset.sum_add_distrib]
  unfold direction
  rw [Finset.sum_add_distrib]
  ring

theorem sum_limit {k b : ℕ} (owner : Fin k → Fin b) (c1 c2 : ℝ)
    (hmax : ∀ o, multiplicity owner o ≤ 2) :
    (∑ i : Fin k, if multiplicity owner (owner i) = 1 then c1 else c2) =
      ((singles owner).card : ℝ) * c1 + 2 * (repeated owner).card * c2 := by
  classical
  rw [← sum_fibers owner (fun i => if multiplicity owner (owner i) = 1 then c1 else c2)]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      (∑ i ∈ Finset.univ.filter (fun i => owner i = o),
        if multiplicity owner (owner i) = 1 then c1 else c2) =
      (if multiplicity owner o = 1 then c1 else 0) +
        (if 2 ≤ multiplicity owner o then 2 * c2 else 0) := by
    have hpos := multiplicity_pos owner ho
    have hm := hmax o
    have he : (∑ i ∈ Finset.univ.filter (fun i => owner i = o),
        if multiplicity owner (owner i) = 1 then c1 else c2) =
        (multiplicity owner o : ℝ) * (if multiplicity owner o = 1 then c1 else c2) := by
      calc
        _ = ∑ _i ∈ Finset.univ.filter (fun i => owner i = o),
            if multiplicity owner o = 1 then c1 else c2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl
    rw [he]
    rcases (show multiplicity owner o = 1 ∨ multiplicity owner o = 2 by omega) with hm | hm
    · simp [hm]
    · simp [hm]
  rw [Finset.sum_congr rfl hlocal, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [singles, repeated, Finset.sum_const, nsmul_eq_mul]
  ring

theorem paid_bound {k b : ℕ} (owner : Fin k → Fin b) (next : Equiv.Perm (Fin k))
    (eta common outer : Fin b → ℝ) (endpoint vertex : Fin k → ℝ)
    (mass c1 c2 cO : ℝ) (hk : 0 < k)
    (hmax : ∀ o, multiplicity owner o ≤ 2)
    (hbudget : Real.pi * mass ≤ direction owner eta common endpoint +
      (∑ o : Fin b, outer o) + ∑ i : Fin k, vertex i)
    (hpoint : ∀ i, contribution owner next eta common outer endpoint vertex i <
      if multiplicity owner (owner i) = 1 then c1 else c2)
    (houter : ∀ o ∉ used owner, outer o ≤ cO) :
    Real.pi * mass < ((singles owner).card : ℝ) * c1 +
      2 * (repeated owner).card * c2 +
      ((b : ℝ) - (singles owner).card - (repeated owner).card) * cO := by
  classical
  have husedCount := singles_add_repeated owner
  have hstrict : (∑ i : Fin k, contribution owner next eta common outer endpoint vertex i) <
      ∑ i : Fin k, if multiplicity owner (owner i) = 1 then c1 else c2 := by
    apply Finset.sum_lt_sum
    · exact fun i hi => (hpoint i).le
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _, hpoint _⟩
  rw [contribution_sum, sum_limit owner c1 c2 hmax] at hstrict
  have hout : (∑ o ∈ Finset.univ \ used owner, outer o) ≤
      ((Finset.univ \ used owner).card : ℝ) * cO := by
    calc
      _ ≤ ∑ _o ∈ Finset.univ \ used owner, cO := by
        apply Finset.sum_le_sum
        intro o ho
        exact houter o (Finset.mem_sdiff.mp ho).2
      _ = _ := by simp
  have hsplit : (∑ o : Fin b, outer o) =
      (∑ o ∈ used owner, outer o) + ∑ o ∈ Finset.univ \ used owner, outer o := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    ring
  have hcard : (Finset.univ \ used owner).card + (singles owner).card +
      (repeated owner).card = b := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
    simpa only [Finset.card_univ, Fintype.card_fin, ← husedCount, add_assoc] using hc
  have hcardR : ((Finset.univ \ used owner).card : ℝ) + (singles owner).card +
      (repeated owner).card = b := by exact_mod_cast hcard
  rw [hsplit] at hbudget
  have hco : ((Finset.univ \ used owner).card : ℝ) * cO =
      ((b : ℝ) - (singles owner).card - (repeated owner).card) * cO := by
    rw [← hcardR]
    ring
  linarith

theorem paid_bound_with_extra {k b : ℕ} (owner : Fin k → Fin b)
    (next : Equiv.Perm (Fin k)) (eta common outer : Fin b → ℝ)
    (endpoint vertex : Fin k → ℝ) (mass extra c1 c2 cO : ℝ) (hk : 0 < k)
    (hmax : ∀ o, multiplicity owner o ≤ 2)
    (hbudget : Real.pi * mass ≤ direction owner eta common endpoint +
      (∑ o : Fin b, outer o) + (∑ i : Fin k, vertex i) + extra)
    (hpoint : ∀ i, contribution owner next eta common outer endpoint vertex i <
      if multiplicity owner (owner i) = 1 then c1 else c2)
    (houter : ∀ o ∉ used owner, outer o ≤ cO) :
    Real.pi * mass < ((singles owner).card : ℝ) * c1 +
      2 * (repeated owner).card * c2 +
      ((b : ℝ) - (singles owner).card - (repeated owner).card) * cO + extra := by
  have he : Real.pi * (mass - extra / Real.pi) = Real.pi * mass - extra := by
    field_simp [Real.pi_ne_zero]
  have h := paid_bound owner next eta common outer endpoint vertex
    (mass - extra / Real.pi) c1 c2 cO hk hmax
    (by rw [he]; linarith) hpoint houter
  rw [he] at h
  linarith

end DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting
end

section
/-! Actual membership in the complete one-deep central generator.  One
injective center map is used for the star, every polygon and every actual
face.  The finite member is constructed from the actual filling choices,
then its membership and its complete face image are proved. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.OneDeepCentralActual DiskCovering.N27.Lower.Classification.OneDeepCentralData
open DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator DiskCovering.N27.Lower.Classification.OneDeepCentralPartition DiskCovering.N27.Lower.Classification.ShellArcData
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

abbrev size := C.actualBoundary.size

def center : Label (size C) → Fin C.siteCount :=
  Fin.addCases (vertex C) (fun _ : Fin 1 => C.originLabel)

@[simp] theorem center_shell (j : Fin (size C)) : center C (shellLabel j)=vertex C j := by
  simp only [center,shellLabel,Fin.addCases_left]

@[simp] theorem center_deep : center C (deepLabel (size C))=C.originLabel := by
  simp only [center,deepLabel,Fin.addCases_right]

theorem center_injective : Function.Injective (center C) := by
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro i b
    refine Fin.addCases ?_ ?_ b
    · intro j hij
      have h : vertex C i=vertex C j := by simpa only [center,Fin.addCases_left] using hij
      exact congrArg (Fin.castAdd 1) (C.actualBoundary.vertex.injective h)
    · intro j hij
      exact False.elim (origin_ne_shell C i (by
        simpa only [center,Fin.addCases_left,Fin.addCases_right] using hij.symm))
  · intro i b
    refine Fin.addCases ?_ ?_ b
    · intro j hij
      exact False.elim (origin_ne_shell C j (by
        simpa only [center,Fin.addCases_left,Fin.addCases_right] using hij))
    · intro j hij
      exact congrArg (Fin.natAdd (size C)) (Subsingleton.elim i j)

theorem center_image (hdeep : C.blockDeep.card=1) :
    Finset.univ.image (center C)=C.block := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    refine Fin.addCases ?_ ?_ a
    · intro j
      simpa only [center,Fin.addCases_left] using
        DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_mem_block C C.actualBoundary j
    · intro j
      simpa only [center,Fin.addCases_right] using C.originLabel_mem_block
  · intro hv
    rcases C.oneDeep_block_member hdeep hv with hs | he
    · rw [← C.actualBoundary_vertex_image] at hs
      obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨shellLabel j,Finset.mem_univ _,by rw [center_shell]; exact hjv⟩
    · exact Finset.mem_image.mpr ⟨deepLabel (size C),Finset.mem_univ _,by rw [center_deep]; exact he.symm⟩

def patch (hdeep : C.blockDeep.card=1) (ab : Fin (size C)×Fin (size C)) : Complex (size C) :=
  if hab : ab∈gaps (neighborIndices C) then
    polygonImage ab.1
      (DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.faces C ab.1 (endpoint ab.1 ab.2) (gapChord C hdeep ⟨ab,hab⟩))
  else ∅

def generated (hdeep : C.blockDeep.card=1) : Complex (size C) :=
  star (neighborIndices C)∪(gaps (neighborIndices C)).biUnion (patch C hdeep)

theorem patch_mem (hdeep : C.blockDeep.card=1) (ab : Fin (size C)×Fin (size C))
    (hab : ab∈gaps (neighborIndices C)) :
    patch C hdeep ab∈
      polygonChoices (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary) ab.1 ab.2 := by
  rw [patch,dite_eq_left hab]
  exact Finset.mem_image.mpr ⟨_,gap_triangulations C hdeep ⟨ab,hab⟩,rfl⟩

theorem generated_mem (hdeep : C.blockDeep.card=1) (degree : ℕ)
    (hdegree : degree≤C.deepNeighbors.card) :
    generated C hdeep∈
      DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
        degree := by
  apply all_complete
  · rw [neighborIndices_card C hdeep]
    exact hdegree
  · exact patch_mem C hdeep

theorem generated_mem_four (hdeep : C.blockDeep.card=1) :
    generated C hdeep∈
      DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary) 4 :=
  generated_mem C hdeep 4 C.deepNeighbors_card_ge_four

theorem center_polygonMap (a : Fin (size C)) (i : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex) :
    center C (polygonMap a i)=DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.label C a i := by
  rw [polygonMap,center_shell]
  rfl

theorem patch_image (hdeep : C.blockDeep.card=1)
    (ab : ↥(gaps (neighborIndices C))) :
    (patch C hdeep ab.val).image (fun f => f.image (center C))=
      (fillingFaces C (gapFilling C hdeep ab)).image Subtype.val := by
  rw [patch,dite_eq_left ab.property]
  change ((DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.faces C ab.val.1 (endpoint ab.val.1 ab.val.2)
    (gapChord C hdeep ab)).image (fun f => f.image (polygonMap ab.val.1))).image
      (fun f => f.image (center C))=_
  unfold DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.faces
  simp only [Finset.image_image]
  have hlocal (f : C.Face) (hf : f∈fillingFaces C (gapFilling C hdeep ab)) :
      ((DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.normalizedFace C ab.val.1 (endpoint ab.val.1 ab.val.2) f).image
        (polygonMap ab.val.1)).image (center C)=f.val := by
    rw [Finset.image_image]
    refine Eq.trans (Finset.image_congr (fun i _ => center_polygonMap C ab.val.1 i)) ?_
    apply DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.normalizedFace_image
    rw [DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.positions_image]
    exact empty_arc_faces_supported C hdeep ab.val.1 ab.val.2
      (gap_empty ab.property) (gapChord C hdeep ab) f hf
  ext T
  constructor
  · intro hT
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨f,hf,(hlocal f hf).symm.trans hfT⟩
  · intro hT
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨f,hf,(hlocal f hf).trans hfT⟩

theorem star_image (hdeep : C.blockDeep.card=1) :
    (star (neighborIndices C)).image (fun f => f.image (center C))=
      (starFaces C).image Subtype.val := by
  rw [star_induced,Finset.image_image]
  refine Eq.trans ?_ (star_faces_exact C hdeep).symm
  apply Finset.image_congr
  intro ab _
  simp only [Function.comp_apply,Finset.image_insert,Finset.image_singleton,center_deep,center_shell]

/-- All and only the complete original central faces, under the same
injective center map used for every selected finite triangle. -/
theorem generated_image (hdeep : C.blockDeep.card=1) :
    (generated C hdeep).image (fun f => f.image (center C))=
      C.blockFaces.image Subtype.val := by
  rw [blockFaces_partition C hdeep,Finset.image_union,generated,Finset.image_union,star_image C hdeep]
  congr 1
  ext T
  constructor
  · intro hT
    obtain ⟨F,hF,hFT⟩ := Finset.mem_image.mp hT
    obtain ⟨ab,hab,hFab⟩ := Finset.mem_biUnion.mp hF
    have hp : T∈(patch C hdeep ab).image (fun f => f.image (center C)) :=
      Finset.mem_image.mpr ⟨F,hFab,hFT⟩
    rw [patch_image C hdeep ⟨ab,hab⟩] at hp
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨f,Finset.mem_biUnion.mpr ⟨⟨ab,hab⟩,Finset.mem_univ _,hf⟩,hfT⟩
  · intro hT
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hT
    obtain ⟨ab,hab,hfab⟩ := Finset.mem_biUnion.mp hf
    have hp : T∈(fillingFaces C (gapFilling C hdeep ab)).image Subtype.val :=
      Finset.mem_image.mpr ⟨f,hfab,hfT⟩
    rw [←patch_image C hdeep ab] at hp
    obtain ⟨F,hF,hFT⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨F,Finset.mem_biUnion.mpr ⟨ab.val,ab.property,hF⟩,hFT⟩

theorem generated_actual_face (hdeep : C.blockDeep.card=1)
    {f : Face (size C)} (hf : f∈generated C hdeep) :
    ∃ g : C.Face,g∈C.blockFaces ∧ g.val=f.image (center C) := by
  have hi : f.image (center C)∈C.blockFaces.image Subtype.val := by
    rw [← generated_image C hdeep]
    exact Finset.mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hi
  exact ⟨g,hg,hgf⟩

theorem all_actual_faces_generated (hdeep : C.blockDeep.card=1)
    (g : C.Face) (hg : g∈C.blockFaces) :
    ∃ f∈generated C hdeep,g.val=f.image (center C) := by
  have hi : g.val∈(generated C hdeep).image (fun f => f.image (center C)) := by
    rw [generated_image C hdeep]
    exact Finset.mem_image.mpr ⟨g,hg,rfl⟩
  obtain ⟨f,hf,hfg⟩ := Finset.mem_image.mp hi
  exact ⟨f,hf,hfg.symm⟩


end
end DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual
end

section
/-! The two complete actual shell constructions have one identical
directed edge family.  Their chosen starting labels may differ, so this
module constructs the physical-label equivalence and proves that it
commutes with successor.  An `ActualBoundaryDiagram` then composes its
single shell relabeling with that equivalence. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem face_positiveEdges_eq_directed (f : C.Face) :
    f.positiveEdges=directedEdges (positiveTriangle f) := by
  unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveSecond DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveThird
    positiveTriangle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.originalOrientation orient
  split_ifs <;> rfl

theorem blockBoundary_eq_rim : C.blockBoundary=rim C.centers C.block := by
  have hfaces : C.blockFaces=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces C.centers C.block := rfl
  unfold blockBoundary DiskCovering.N27.Lower.Classification.ActualFaceGeometry.actualDirectedBoundary
    DiskCovering.N27.Lower.Classification.ActualFaceGeometry.actualDirectedEdges rim
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
  rw [hfaces]
  have he : (ActualFaceGeometry.Face.positiveEdges (centers := C.centers)) =
      (fun f : C.Face => directedEdges (positiveTriangle f)) := by
    funext f
    unfold ActualFaceGeometry.Face.positiveEdges ActualFaceGeometry.Face.positiveSecond
      ActualFaceGeometry.Face.positiveThird positiveTriangle
      ActualFaceGeometry.Face.originalOrientation orient
    split_ifs <;> rfl
  rw [he]

def boundaryBlockIndex (D : Data C.centers C.block) (i : Fin D.size) :
    Fin C.boundaryCycleOfBlock.length := by
  have hi : D.vertex i∈C.interfaceShell := D.vertex_mem i
  rw [C.interfaceShell_eq_cycle_vertices] at hi
  exact (Finset.mem_image.mp hi).choose

theorem boundaryBlockIndex_binding (D : Data C.centers C.block) (i : Fin D.size) :
    C.boundaryCycleOfBlock.vertex (C.boundaryBlockIndex D i)=D.vertex i := by
  exact (Finset.mem_image.mp (show D.vertex i∈
    Finset.univ.image C.boundaryCycleOfBlock.vertex by
      change D.vertex i ∈ C.blockCycleVertices
      rw [← C.interfaceShell_eq_cycle_vertices]
      exact D.vertex_mem i)).choose_spec.2

theorem boundaryBlockIndex_injective (D : Data C.centers C.block) :
    Function.Injective (C.boundaryBlockIndex D) := by
  intro i j hij
  apply D.vertex.injective
  rw [← C.boundaryBlockIndex_binding D i,← C.boundaryBlockIndex_binding D j,hij]

theorem boundaryBlockIndex_surjective (D : Data C.centers C.block) :
    Function.Surjective (C.boundaryBlockIndex D) := by
  intro j
  have hj : C.boundaryCycleOfBlock.vertex j∈C.interfaceShell :=
    (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem j)).1
  change C.boundaryCycleOfBlock.vertex j ∈ C.block ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites C.centers at hj
  rw [← D.vertex_image] at hj
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
  refine ⟨i,C.boundaryCycleOfBlock.vertex_injective ?_⟩
  rw [C.boundaryBlockIndex_binding D i,hij]

def boundaryBlockEquiv (D : Data C.centers C.block) :
    Fin D.size ≃ Fin C.boundaryCycleOfBlock.length :=
  Equiv.ofBijective (C.boundaryBlockIndex D)
    ⟨C.boundaryBlockIndex_injective D,C.boundaryBlockIndex_surjective D⟩

theorem boundaryBlockEquiv_binding (D : Data C.centers C.block) (i : Fin D.size) :
    C.boundaryCycleOfBlock.vertex (C.boundaryBlockEquiv D i)=D.vertex i :=
  C.boundaryBlockIndex_binding D i

theorem boundaryBlockEquiv_next (D : Data C.centers C.block) (i : Fin D.size) :
    C.boundaryBlockEquiv D (finRotate D.size i)=
      finRotate C.boundaryCycleOfBlock.length (C.boundaryBlockEquiv D i) := by
  have he : (D.vertex i,D.vertex (finRotate D.size i))∈C.blockBoundary := by
    rw [C.blockBoundary_eq_rim,D.rim_complete]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [C.blockBoundary_eq_cycle_edges] at he
  obtain ⟨j,hj,hpair⟩ := Finset.mem_image.mp he
  have hfirst : j=C.boundaryBlockEquiv D i := by
    apply C.boundaryCycleOfBlock.vertex_injective
    exact (congrArg Prod.fst hpair).trans (C.boundaryBlockEquiv_binding D i).symm
  apply C.boundaryCycleOfBlock.vertex_injective
  rw [C.boundaryBlockEquiv_binding D (finRotate D.size i),← hfirst]
  exact (congrArg Prod.snd hpair).symm

theorem boundaryBlock_outsideFace (D : Data C.centers C.block) (i : Fin D.size) :
    C.cycleSupportFace (C.boundaryBlockEquiv D i)=D.outsideFace i := by
  let j := C.boundaryBlockEquiv D i
  let a := C.boundaryCycleOfBlock.vertex j
  let b := C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length j)
  have ha : a=D.vertex i := C.boundaryBlockEquiv_binding D i
  have hb : b=D.vertex (finRotate D.size i) := by
    change C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length
      (C.boundaryBlockEquiv D i))=D.vertex (finRotate D.size i)
    rw [← C.boundaryBlockEquiv_next D i]
    exact C.boundaryBlockEquiv_binding D _
  have hne : a≠b := (C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem j)).1
  have hinside : a∈(D.insideFace i).val ∧ b∈(D.insideFace i).val := by
    obtain ⟨_,_,hi,hj,_⟩ := directed_edge_owners C.prepared.normalizedCover
      (D.insideFace i) (D.inside_edge i)
    exact ⟨by simpa only [ha] using hi,by simpa only [hb] using hj⟩
  have houtside : a∈(D.outsideFace i).val ∧ b∈(D.outsideFace i).val := by
    rw [D.outside_vertices,ha,hb]
    simp
  have hinB : D.insideFace i∈C.blockFaces := (C.mem_blockFaces _).mpr (D.inside_subset i)
  have houtB : D.outsideFace i∉C.blockFaces := C.owner_face_not_blockFaces _
    (D.support_outer i) (by rw [D.outside_vertices]; simp)
  have hio : D.insideFace i≠D.outsideFace i := fun he => houtB (he ▸ hinB)
  have hpair := C.actualEdge_faces_eq_pair (C.blockCycleEdge j)
    (D.insideFace i) (D.outsideFace i) hio
    (((D.insideFace i).linkTriangle_edge a b).mpr ⟨hne,hinside⟩)
    (((D.outsideFace i).linkTriangle_edge a b).mpr ⟨hne,houtside⟩)
  have hs := C.cycleSupport_spec j
  have hmem : C.cycleSupportFace j∈({D.insideFace i,D.outsideFace i} : Finset C.Face) := by
    rw [← hpair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((C.cycleSupportFace j).linkTriangle_edge a b).mpr ⟨hne,hs.1,hs.2.1⟩⟩
  have hnB := C.owner_face_not_blockFaces (C.cycleSupportFace j) hs.2.2.2.2 hs.2.2.1
  rcases Finset.mem_insert.mp hmem with he | he
  · exact False.elim (hnB (he.symm ▸ hinB))
  · exact Finset.mem_singleton.mp he

theorem boundaryBlock_support_label (D : Data C.centers C.block) (i : Fin D.size) :
    C.cycleSupportLabel (C.boundaryBlockEquiv D i)=D.support i := by
  let j := C.boundaryBlockEquiv D i
  have hs := C.cycleSupport_spec j
  have hmem := hs.2.2.1
  rw [C.boundaryBlock_outsideFace D i,D.outside_vertices] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with he | he | he
  · exact False.elim (hs.2.2.2.1 (by
      simpa only [he] using (Finset.mem_inter.mp (D.vertex_mem i)).1))
  · exact False.elim (hs.2.2.2.1 (by
      simpa only [he] using (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1))
  · exact he

theorem boundaryBlock_support_owner (D : Data C.centers C.block) (i : Fin D.size) :
    C.cycleSupportOwner (C.boundaryBlockEquiv D i)=C.edgeOwner D i := by
  apply C.ownerEnumeration_injective
  rw [C.cycleSupportOwner_label,C.boundaryBlock_support_label]
  exact (C.boundarySupportOwner_label D i).symm

theorem cycleSupportOwner_injective_of_boundary (D : Data C.centers C.block)
    (hinj : Function.Injective (C.edgeOwner D)) : Function.Injective C.cycleSupportOwner := by
  intro i j hij
  obtain ⟨a,rfl⟩ := (C.boundaryBlockEquiv D).surjective i
  obtain ⟨b,rfl⟩ := (C.boundaryBlockEquiv D).surjective j
  rw [C.boundaryBlock_support_owner,C.boundaryBlock_support_owner] at hij
  exact congrArg (C.boundaryBlockEquiv D) (hinj hij)

theorem cycleSupportOwner_injective_of_labels {b k : ℕ}
    (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hinj : Function.Injective (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)) :
    Function.Injective C.cycleSupportOwner := by
  apply C.cycleSupportOwner_injective_of_boundary C.actualBoundary
  exact (DiskCovering.N27.Lower.Classification.SupportAccounting.reindex_injective_iff (C.edgeOwner C.actualBoundary)
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk) (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerEquiv C hB)).mp hinj

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor

namespace DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.N27.Lower.Classification.ShellCycleCoordinates
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

def blockIndex : Fin k ≃ Fin C.boundaryCycleOfBlock.length :=
  D.relabel.shell.trans ((DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count).trans
    (C.boundaryBlockEquiv C.actualBoundary))

theorem blockIndex_binding (j : Fin k) :
    C.boundaryCycleOfBlock.vertex (D.blockIndex j)=D.shell j := by
  simpa only [blockIndex,Equiv.trans_apply,ActualBoundaryDiagram.shell,
    DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell] using
    C.boundaryBlockEquiv_binding C.actualBoundary
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (D.relabel.shell j))

theorem blockIndex_steps (j : Fin k) :
    D.blockIndex (finRotate k j)=
        finRotate C.boundaryCycleOfBlock.length (D.blockIndex j) ∨
      D.blockIndex j=finRotate C.boundaryCycleOfBlock.length
        (D.blockIndex (finRotate k j)) := by
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    change C.boundaryBlockEquiv C.actualBoundary
        (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (D.relabel.shell (finRotate k j)))=_
    rw [hb,DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,C.boundaryBlockEquiv_next]
    rw [← ha]
    rfl
  · right
    change C.boundaryBlockEquiv C.actualBoundary
        (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (D.relabel.shell j))=_
    rw [ha,DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,C.boundaryBlockEquiv_next]
    rw [← hb]
    rfl

theorem blockIndex_length (D : ActualBoundaryDiagram C u) :
    k=C.boundaryCycleOfBlock.length := by
  simpa only [Fintype.card_fin] using Fintype.card_congr D.blockIndex

private theorem cycle_size_le_twelve : C.boundaryCycleOfBlock.length≤12 := by
  rw [← Fintype.card_fin C.boundaryCycleOfBlock.length,
    ← Fintype.card_congr (C.boundaryBlockEquiv C.actualBoundary),Fintype.card_fin]
  exact DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary

private theorem cycle_size_ge_three : 3≤C.boundaryCycleOfBlock.length := by
  rw [← Fintype.card_fin C.boundaryCycleOfBlock.length,
    ← Fintype.card_congr (C.boundaryBlockEquiv C.actualBoundary),Fintype.card_fin]
  exact C.actualBoundary.size_ge_three

theorem crossing_across (a b c d : Fin k) (h : DiskCovering.Exact.Certificate.TwoDeepGraph.Crossing a b c d) :
    Across (D.blockIndex a) (D.blockIndex b) (D.blockIndex c) (D.blockIndex d) :=
  across_of_crossing_equiv (cycle_size_le_twelve (C := C)) (cycle_size_ge_three (C := C))
    D.blockIndex_length D.blockIndex D.blockIndex_steps a b c d h

private def shellEquiv : Fin k ≃ Fin C.actualBoundary.size :=
  D.relabel.shell.trans (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count)

private theorem shellEquiv_binding (j : Fin k) :
    C.actualBoundary.vertex (shellEquiv D j)=D.shell j := by
  rw [ActualBoundaryDiagram.shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]
  rfl

private theorem shellEquiv_steps (j : Fin k) :
    shellEquiv D (finRotate k j)=finRotate C.actualBoundary.size (shellEquiv D j) ∨
      shellEquiv D j=finRotate C.actualBoundary.size (shellEquiv D (finRotate k j)) := by
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    simp only [shellEquiv,Equiv.trans_apply,hb,DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,← ha]
  · right
    simp only [shellEquiv,Equiv.trans_apply,ha,DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,← hb]

private theorem shellEquiv_length (D : ActualBoundaryDiagram C u) :
    k=C.actualBoundary.size := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (shellEquiv D)

/-- Strictly interleaved original shell chords are incompatible, in the
exact labels and possible reflected order of this actual diagram. -/
theorem no_interleaving_shell_chords (a b c d : Fin k)
    (hcross : DiskCovering.Exact.Certificate.TwoDeepGraph.Crossing a b c d)
    (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b)) :
    ¬VoronoiAdjacent C.centers (D.shell c) (D.shell d) := by
  let start := shellEquiv D a
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint start (shellEquiv D b)
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point start length.val=shellEquiv D b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      C.actualBoundary.size_ge_three start (shellEquiv D b)
  have chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val) := by
    simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,hend,
      start,shellEquiv_binding D] using hab
  have hc := across_of_crossing_equiv (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three (shellEquiv_length D) (shellEquiv D)
    (shellEquiv_steps D) a b c d hcross
  intro hcd
  rcases hc.2.2.2.2 with hforward | hbackward
  · apply DiskCovering.N27.Lower.Classification.ShellChordFilling.no_interleaving_chord C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D c) (shellEquiv D d) chord hforward.1 hforward.2 hc.2.2.1
      (by simpa only [hend] using hc.2.2.2.1)
    simpa only [shellEquiv_binding D] using hcd
  · have hdc : VoronoiAdjacent C.centers (D.shell d) (D.shell c) :=
      voronoiDualGraph_symmetric C.centers hcd
    apply DiskCovering.N27.Lower.Classification.ShellChordFilling.no_interleaving_chord C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D d) (shellEquiv D c) chord hbackward.1 hbackward.2 hc.1
      (by simpa only [hend] using hc.2.1)
    simpa only [shellEquiv_binding D] using hdc

/-- A fixed actual deep label cannot have neighbors on both sides of
the same actual shell chord.  No condition on the number of deep labels
or outside attachments occurs in this theorem. -/
theorem no_deep_split (a b c d : Fin k)
    (hcross : DiskCovering.Exact.Certificate.TwoDeepGraph.Crossing a b c d)
    (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b))
    {x : Fin C.siteCount} (hx : x∈C.blockDeep)
    (hxc : VoronoiAdjacent C.centers x (D.shell c))
    (hxd : VoronoiAdjacent C.centers x (D.shell d)) : False := by
  let start := shellEquiv D a
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint start (shellEquiv D b)
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point start length.val=shellEquiv D b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      C.actualBoundary.size_ge_three start (shellEquiv D b)
  have chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val) := by
    simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,hend,
      start,shellEquiv_binding D] using hab
  have hc := across_of_crossing_equiv (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three (shellEquiv_length D) (shellEquiv D)
    (shellEquiv_steps D) a b c d hcross
  rcases hc.2.2.2.2 with hforward | hbackward
  · apply DiskCovering.N27.Lower.Classification.ShellChordFilling.no_deep_neighbors_both_sides C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D c) (shellEquiv D d) chord hx hforward.1 hforward.2 hc.2.2.1
      (by simpa only [hend] using hc.2.2.2.1)
    · simpa only [shellEquiv_binding D] using hxc
    · simpa only [shellEquiv_binding D] using hxd
  · apply DiskCovering.N27.Lower.Classification.ShellChordFilling.no_deep_neighbors_both_sides C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D d) (shellEquiv D c) chord hx hbackward.1 hbackward.2 hc.1
      (by simpa only [hend] using hc.2.1)
    · simpa only [shellEquiv_binding D] using hxd
    · simpa only [shellEquiv_binding D] using hxc


end
end DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
end

section
/-! Actual shell chords have two genuine block faces. This uses the
complete F₂ rim already proved for the original block, with no assumption
on attachments outside it. It is the local operation needed to remove a
triangular shell ear while keeping the second physical face and witness. -/
namespace DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open scoped Classical
noncomputable section
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

theorem rim_implies_next {a c : Fin k} (hne : a≠c)
    (h : (D.shell a,D.shell c)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (D.shell c,D.shell a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) :
    finRotate k a=c ∨ finRotate k c=a := by
  obtain ⟨index,hi⟩ := (C.actualBoundary.rim_pair_iff_cycle (D.shell a) (D.shell c)).mp h
  let e := DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count
  let j : Fin k := D.relabel.edge.symm (e.symm index)
  have hj : DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count (D.relabel.edge j)=index := by
    dsimp only [j,e]
    simp only [Equiv.apply_symm_apply]
  have hp : ({D.shell j,D.shell (finRotate k j)} : Finset (Fin C.siteCount))=
      {C.actualBoundary.vertex index,
        C.actualBoundary.vertex (finRotate C.actualBoundary.size index)} := by
    rcases D.relabel.shell_edge j with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · simp only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,h0,h1,
        DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,hj]
    · simp only [shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,h0,h1,
        DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,hj,Finset.pair_comm]
  have he : ({D.shell a,D.shell c} : Finset (Fin C.siteCount))=
      {D.shell j,D.shell (finRotate k j)} := by
    rw [hp]
    rcases hi with ⟨ha,hc⟩|⟨hc,ha⟩
    · rw [ha,hc]
    · rw [ha,hc,Finset.pair_comm]
  have ha : a=j ∨ a=finRotate k j := by
    have hm : D.shell a∈({D.shell j,D.shell (finRotate k j)} : Finset (Fin C.siteCount)) := by
      rw [← he]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,D.shell_injective.eq_iff] using hm
  have hc : c=j ∨ c=finRotate k j := by
    have hm : D.shell c∈({D.shell j,D.shell (finRotate k j)} : Finset (Fin C.siteCount)) := by
      rw [← he]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,D.shell_injective.eq_iff] using hm
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
  · exact False.elim (hne rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hne rfl)

theorem chord_other_block_face {a c : Fin k} (hne : a≠c)
    (hchord : ¬(finRotate k a=c ∨ finRotate k c=a))
    (f : C.Face) (hf : f.val⊆C.block) (ha : D.shell a∈f.val) (hc : D.shell c∈f.val) :
    ∃ g : C.Face,g≠f ∧ g.val⊆C.block ∧ D.shell a∈g.val ∧ D.shell c∈g.val := by
  let S := pairFaces C.centers C.block (D.shell a) (D.shell c)
  have hfm : f∈S := mem_pairFaces.mpr ⟨hf,ha,hc⟩
  have hab : D.shell a≠D.shell c := fun h => hne (D.shell_injective h)
  have hnot : ¬((D.shell a,D.shell c)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (D.shell c,D.shell a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) :=
    fun h => hchord (D.rim_implies_next hne h)
  have hcard : S.card=2 := by
    dsimp only [S]
    rw [pair_card C.prepared.normalizedCover hab ⟨f,hfm⟩,ite_eq_right hnot]
  have hpos : 0<(S.erase f).card := by
    rw [Finset.card_erase_of_mem hfm,hcard]
    norm_num
  obtain ⟨g,hg⟩ := Finset.card_pos.mp hpos
  exact ⟨g,(Finset.mem_erase.mp hg).1,mem_pairFaces.mp (Finset.mem_erase.mp hg).2⟩

/-- A noncyclic shell chord cannot have any actual common owner neighbour.
Its two block faces already exhaust the pair's two possible actual faces. -/
theorem chord_no_common_owner {a c : Fin k}
    (hchord : ¬(finRotate k a=c ∨ finRotate k c=a))
    (hac : VoronoiAdjacent C.centers (D.shell a) (D.shell c)) (o : Fin b)
    (hoa : VoronoiAdjacent C.centers (D.owner o) (D.shell a))
    (hoc : VoronoiAdjacent C.centers (D.owner o) (D.shell c)) : False := by
  have hne : a≠c := fun h => hac.1 (congrArg D.shell h)
  obtain ⟨f,hf,ha,hc⟩ := C.blockEdge_has_blockFace
    (Finset.mem_inter.mp (D.shell_mem a)).1
    (Finset.mem_inter.mp (D.shell_mem c)).1 hac
  have hfB := (C.mem_blockFaces f).mp hf
  obtain ⟨g,hgf,hgB,hga,hgc⟩ := D.chord_other_block_face hne hchord f hfB ha hc
  obtain ⟨h,hh⟩ := C.clique_has_actual_face hoa hac
    (voronoiDualGraph_symmetric C.centers hoc)
  have hoB : D.owner o∉C.block := by
    intro ho
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners ho) (D.owner_mem o)
  have hhf : h≠f := by
    intro he
    have hm : D.owner o∈h.val := by rw [hh];simp
    rw [he] at hm
    exact hoB (hfB hm)
  have hhg : h≠g := by
    intro he
    have hm : D.owner o∈h.val := by rw [hh];simp
    rw [he] at hm
    exact hoB (hgB hm)
  have hsub : ({f,g,h} : Finset C.Face)⊆
      pairFaces C.centers Finset.univ (D.shell a) (D.shell c) := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,ha,hc⟩
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,hga,hgc⟩
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [hh];simp,by rw [hh];simp⟩
  have hthree : ({f,g,h} : Finset C.Face).card=3 := by
    simp [hgf.symm,hhf.symm,hhg.symm]
  have hle := (Finset.card_le_card hsub).trans
    (pair_card_le_two C.prepared.normalizedCover Finset.univ hac.1)
  rw [hthree] at hle
  omega


end
end DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
end

section
/-! The actual shared deep radius selects one complete price row. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem oneDeep_mem_band (hdeep : C.blockDeep.card = 1) :
    ∃ i : Fin 9, length C.scaledDeep ∈
      Set.Icc ((bands i).low : ℝ) ((bands i).high : ℝ) := by
  apply bands_cover
  rw [eccentricity_cast]
  exact ⟨length_nonneg _, C.scaledDeep_eccentricity hdeep⟩

theorem oneDeep_row_star_budget (hdeep : C.blockDeep.card = 1) (i : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows i).low : ℝ) ((rows i).high : ℝ)) :
    Real.pi ≤ ∑ j ∈ C.interfaceShell, C.starMass (rows i).linear (rows i).quadratic j := by
  obtain ⟨hlow, horder, hhigh, hc, hden, hp, hs, hm1, hm1u,
    hm2, hm2u, hcount, howners, hmass, hbudget⟩ := (rows i).check_sound (row_check i)
  have hcR : (0 : ℝ) < (rows i).quadratic := by exact_mod_cast hc
  have hhR : (0 : ℝ) ≤ (rows i).high := by exact_mod_cast (hlow.trans horder)
  apply C.oneDeep_starMass_budget hdeep (rows i).linear (rows i).quadratic
    (rows i).high hcR hhR
  · rw [← length_sq C.scaledDeep]
    nlinarith [length_nonneg C.scaledDeep, hband.2]
  · exact ((rows i).density_positive (row_check i)).le

theorem oneDeep_distinct_row_star_budget (hdeep : C.blockDeep.card = 1) :
    Real.pi ≤ ∑ j ∈ C.interfaceShell, C.starMass (rows 0).linear (rows 0).quadratic j := by
  apply C.oneDeep_row_star_budget hdeep 0
  constructor
  · simpa [rows] using length_nonneg C.scaledDeep
  · have h := C.scaledDeep_eccentricity hdeep
    simp only [rows]
    norm_num [DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity, DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius,
      upperRadius, upperRadiusQ] at h ⊢
    exact h

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Concentric test-circle budgets on the original covering disks. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.N27.Lower.Classification.OneDeepTail
noncomputable section

def beta (radius centerRadius : ℝ) : ℝ :=
  Real.arccos ((radius ^ 2 + centerRadius ^ 2 - 1) / (2 * radius * centerRadius))

theorem beta_scale (radius centerRadius : ℝ) :
    beta radius (centerRadius / upperRadius) =
      circleHalfCapacity (upperRadius * radius) centerRadius := by
  unfold beta circleHalfCapacity circleCos
  by_cases hr : radius = 0
  · simp [hr]
  by_cases ht : centerRadius = 0
  · simp [ht]
  congr 1
  field_simp [upperRadius_pos.ne', hr, ht]

theorem footprint_eq_beta (d : ℝ) :
    DiskCovering.N27.Lower.Classification.SupportPrices.footprint d = beta outerRadius (d / upperRadius) := by
  rw [beta_scale]
  have he : upperRadius * outerRadius = 1 := by
    unfold outerRadius
    field_simp [upperRadius_pos.ne']
  rw [he]
  unfold DiskCovering.N27.Lower.Classification.SupportPrices.footprint DiskCovering.N27.Lower.Classification.SupportPrices.footprintCos circleHalfCapacity circleCos
  congr 1
  simp only [one_pow, mul_one, mul_one]
  congr 1
  ring

end
end DiskCovering.N27.Lower.Classification.OneDeepMass

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepGeometry DiskCovering.N27.Lower.Classification.OneDeepTail
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem eighteen_site_partition (hB : C.owners.card = 18) (j : Fin C.siteCount) :
    j ∈ C.owners ∨ j ∈ C.interfaceShell ∨ j = C.originLabel := by
  classical
  by_cases ho : j ∈ C.owners
  · exact Or.inl ho
  · have hn : j ∈ C.nonowners := mem_interiorSites.mpr ho
    have hout : C.outsideBlock = ∅ := Finset.card_eq_zero.mp (C.eighteen_no_auxiliary hB)
    have hblock : j ∈ C.block := by
      by_contra hnot
      have hmem : j ∈ C.outsideBlock := Finset.mem_sdiff.mpr ⟨hn, hnot⟩
      rw [hout] at hmem
      exact Finset.notMem_empty j hmem
    exact Or.inr (C.oneDeep_block_member (C.eighteen_oneDeep hB) hblock)

theorem owners_shell_disjoint : Disjoint C.owners C.interfaceShell := by
  classical
  apply Finset.disjoint_left.mpr
  intro j ho hs
  have hn := C.block_subset_nonowners (Finset.mem_inter.mp hs).1
  exact mem_interiorSites.mp hn ho

theorem owner_or_shell_length_pos {j : Fin C.siteCount}
    (hj : j ∈ C.owners ∪ C.interfaceShell) : 0 < length (C.centers j) := by
  rcases Finset.mem_union.mp hj with ho | hs
  · have h := C.owner_far ho
    linarith [C.below_upper, upperRadius_lt_quarter]
  · have h := C.interfaceShell_radial_lower hs
    linarith [C.below_upper, upperRadius_lt_quarter]

theorem eighteen_circle_covered_by_owner_shell (hB : C.owners.card = 18)
    {r : ℝ} (hr : upperRadius + DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound < r) (hr1 : r ≤ 1)
    (θ : ℝ) : ∃ j ∈ C.owners ∪ C.interfaceShell,
      sqDist (vsmul r (unitPoint θ)) (C.centers j) ≤ upperRadius ^ 2 := by
  have hr0 : 0 < r := by linarith [upperRadius_pos, DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound_pos]
  have hnorm : sqNorm (vsmul r (unitPoint θ)) = r ^ 2 := by
    rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
  have hunit : inUnitDisk (vsmul r (unitPoint θ)) := by
    dsimp [inUnitDisk]
    rw [show sqDist (vsmul r (unitPoint θ)) (0, 0) = sqNorm (vsmul r (unitPoint θ)) by
      simp [sqDist, sqNorm], hnorm]
    nlinarith
  obtain ⟨j, hj⟩ := C.covers_actual.2 _ hunit
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  rcases C.eighteen_site_partition hB j with ho | hs | hroot
  · exact ⟨j, Finset.mem_union_left _ ho, hj.trans hrad⟩
  · exact ⟨j, Finset.mem_union_right _ hs, hj.trans hrad⟩
  · rw [hroot] at hj
    have hnear := length_le_radius_of_sqDist_le C.radius_nonneg hj
    have ht := length_vsub_triangle (vsmul r (unitPoint θ)) (C.centers C.originLabel) (0, 0)
    rw [length_vsub_zero, length_vsub_zero] at ht
    have hlen : length (vsmul r (unitPoint θ)) = r := by
      nlinarith [length_sq (vsmul r (unitPoint θ)), length_nonneg (vsmul r (unitPoint θ))]
    rw [hlen] at ht
    exfalso
    linarith [C.oneDeep_eccentricity (C.eighteen_oneDeep hB), C.below_upper]

/-- Every original test circle is paid by all the actual owners and all
the actual shell labels, each once. -/
theorem eighteen_circle_budget (hB : C.owners.card = 18)
    {r : ℝ} (hr : 1 + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity < r) (hr1 : r ≤ 17 / 5) :
    Real.pi ≤ (∑ j ∈ C.owners, beta r (length (C.scaledSite j))) +
      ∑ j ∈ C.interfaceShell, beta r (length (C.scaledSite j)) := by
  classical
  have hr0 : 0 < r := by linarith [DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity_pos]
  have hU0 : 0 < upperRadius * r := mul_pos upperRadius_pos hr0
  have hUr : upperRadius + DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound < upperRadius * r := by
    have h := mul_lt_mul_of_pos_left hr upperRadius_pos
    have he : upperRadius * (1 + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity) =
        upperRadius + DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound := by
      unfold DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound
      field_simp [upperRadius_pos.ne']
    rwa [he] at h
  have hU1 : upperRadius * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr1 upperRadius_pos.le
    have hsmall : upperRadius * (17 / 5) ≤ 1 := by norm_num [upperRadius, upperRadiusQ]
    exact h.trans hsmall
  have hbudget := DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover.pi_le_sum_of_circle_cover
    (C.owners ∪ C.interfaceShell) (fun j => DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (C.centers j))
    (fun j => circleHalfCapacity (upperRadius * r) (length (C.centers j)))
    (fun j hj => ⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1, (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (fun j hj => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hd⟩ := C.eighteen_circle_covered_by_owner_shell hB hUr hU1 θ
      have hpositive := C.owner_or_shell_length_pos hj
      have hnorm : sqNorm (vsmul (upperRadius * r) (unitPoint θ)) = (upperRadius * r) ^ 2 := by
        rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
      have ha := circleHalfCapacity_of_disk hU0 hpositive hnorm hd
      obtain ⟨z, hz⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray hpositive
        (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ hpositive) hU0 rfl ha
      exact ⟨j, hj, z, hz⟩)
  rw [Finset.sum_union C.owners_shell_disjoint] at hbudget
  simpa only [scaledSite, length_scaled, beta_scale] using hbudget

theorem owner_sum_enumeration (f : Fin C.siteCount → ℝ) :
    (∑ o : Fin C.owners.card, f (C.ownerEnumeration o)) = ∑ j ∈ C.owners, f j := by
  calc
    _ = ∑ j : C.owners, f j.val := Equiv.sum_comp C.owners.equivFin.symm (fun j => f j.val)
    _ = _ := Finset.sum_attach C.owners f

theorem eighteen_circle_budget_enumerated (hB : C.owners.card = 18)
    {r : ℝ} (hr : 1 + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity < r) (hr1 : r ≤ 17 / 5) :
    Real.pi ≤ (∑ o : Fin C.owners.card, beta r (C.ownerRadial o / upperRadius)) +
      ∑ i : Fin C.boundaryCycleOfBlock.length,
        beta r (length (C.scaledSite (C.boundaryCycleOfBlock.vertex i))) := by
  have h := C.eighteen_circle_budget hB hr hr1
  have howners := C.owner_sum_enumeration (fun j => beta r (length (C.scaledSite j)))
  have hshell : (∑ i : Fin C.boundaryCycleOfBlock.length,
      beta r (length (C.scaledSite (C.boundaryCycleOfBlock.vertex i)))) =
        ∑ j ∈ C.interfaceShell, beta r (length (C.scaledSite j)) := by
    rw [C.interfaceShell_eq_cycle_vertices, blockCycleVertices,
      Finset.sum_image (fun i _ j _ he => C.boundaryCycleOfBlock.vertex_injective he)]
  rw [← howners, ← hshell] at h
  simpa only [scaledSite, length_scaled, ownerRadial] using h

theorem outer_beta_budget : Real.pi ≤
    ∑ o : Fin C.owners.card, beta outerRadius (C.ownerRadial o / upperRadius) := by
  rw [← C.ownerHalfAngle_sum]
  apply Finset.sum_le_sum
  intro o ho
  rw [← footprint_eq_beta]
  exact C.ownerHalfAngle_le_footprint o

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Common-neighbor counts are the actual central-face incidences.
The only enumeration supplied here is one bijection onto the original
central block. The actual three-clique theorem constructs the face;
the full central rim determines whether its pair has one or two faces. -/
namespace DiskCovering.N27.Lower.Classification.BlockCommonNeighbors
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open scoped Classical
noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)

def common (v : Fin n → Fin C.siteCount) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun z => VoronoiAdjacent C.centers (v a) (v z) ∧
    VoronoiAdjacent C.centers (v b) (v z))

@[simp] theorem mem_common (v : Fin n → Fin C.siteCount) (a b z : Fin n) :
    z∈common C v a b ↔ VoronoiAdjacent C.centers (v a) (v z) ∧
      VoronoiAdjacent C.centers (v b) (v z) := by simp only [common,Finset.mem_filter,Finset.mem_univ,true_and]

theorem pairFaces_image (v : Fin n → Fin C.siteCount)
    (hv : ∀ a,v a∈C.block) (hsurj : ∀ z∈C.block,∃ a,v a=z)
    (a b : Fin n) (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (pairFaces C.centers C.block (v a) (v b)).image Subtype.val=
      (common C v a b).image (fun z => ({v a,v b,v z} : Finset (Fin C.siteCount))) := by
  ext F
  constructor
  · rintro hF
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hB,ha,hb⟩ := mem_pairFaces.mp hf
    obtain ⟨z,hz,hza,hzb⟩ := face_exists_third_label f (v a) (v b)
    obtain ⟨c,rfl⟩ := hsurj z (hB hz)
    refine Finset.mem_image.mpr ⟨c,(mem_common C v a b c).mpr ⟨?_,?_⟩,?_⟩
    · exact C.face_adjacency f ha hz hza.symm
    · exact C.face_adjacency f hb hz hzb.symm
    · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hab.1 hza.symm hzb.symm ha hb hz).symm
  · rintro hF
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hac,hbc⟩ := (mem_common C v a b c).mp hc
    obtain ⟨f,hf⟩ := C.clique_has_actual_face hab hbc
      (voronoiDualGraph_symmetric C.centers hac)
    refine Finset.mem_image.mpr ⟨f,mem_pairFaces.mpr ⟨?_,?_,?_⟩,hf⟩
    · rw [hf]
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> exact hv _
    · rw [hf]; simp
    · rw [hf]; simp

theorem common_card (v : Fin n → Fin C.siteCount) (hinj : Function.Injective v)
    (hv : ∀ a,v a∈C.block) (hsurj : ∀ z∈C.block,∃ a,v a=z)
    (a b : Fin n) (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (common C v a b).card=(pairFaces C.centers C.block (v a) (v b)).card := by
  have hi : Set.InjOn (fun z => ({v a,v b,v z} : Finset (Fin C.siteCount)))
      (common C v a b) := by
    intro c hc d hd hcd
    dsimp only at hcd
    have hne := (mem_common C v a b c).mp hc
    have hm : v c∈({v a,v b,v d} : Finset (Fin C.siteCount)) := by rw [← hcd]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hca|hcb|hcd
    · exact False.elim (hne.1.1 hca.symm)
    · exact False.elim (hne.2.1 hcb.symm)
    · exact hinj hcd
  have he := congrArg Finset.card (pairFaces_image C v hv hsurj a b hab)
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injOn hi] at he
  exact he.symm

theorem common_card_rim (v : Fin n → Fin C.siteCount) (hinj : Function.Injective v)
    (hv : ∀ a,v a∈C.block) (hsurj : ∀ z∈C.block,∃ a,v a=z)
    (a b : Fin n) (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (common C v a b).card=
      if (v a,v b)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
          (v b,v a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block then 1 else 2 := by
  rw [common_card C v hinj hv hsurj a b hab]
  apply pair_card C.prepared.normalizedCover hab.1
  obtain ⟨f,hf,ha,hb⟩ := C.blockEdge_has_blockFace (hv a) (hv b) hab
  exact ⟨f,mem_pairFaces.mpr ⟨(C.mem_blockFaces f).mp hf,ha,hb⟩⟩


end
end DiskCovering.N27.Lower.Classification.BlockCommonNeighbors
end

section
/-! Exact endpoint-envelope monotonicity in the witness radial lower bound.
This justifies using the same owner cell's lower endpoint in the finite
price checker, while the owner-circle charges retain the full owner cell. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepTail
noncomputable section

theorem circleHalfCapacity_le_radial_arcsin {v t : ℝ}
    (hv : 0 < v) (ht : upperRadius < t) :
    circleHalfCapacity v t ≤ Real.arcsin (upperRadius / t) := by
  have ht0 := upperRadius_pos.trans ht
  let q := Real.sqrt (t ^ 2 - upperRadius ^ 2)
  have hrad : 0 < t ^ 2 - upperRadius ^ 2 := by nlinarith [upperRadius_pos]
  have hq : 0 < q := Real.sqrt_pos.mpr hrad
  have hqSq : q ^ 2 = t ^ 2 - upperRadius ^ 2 := Real.sq_sqrt hrad.le
  have hmin : circleCos t q ≤ circleCos t v := by
    have he : circleCos t q = q / t := by
      unfold circleCos
      field_simp [ht0.ne', hq.ne']
      nlinarith only [hqSq]
    rw [he]
    unfold circleCos
    apply (le_div_iff₀ (by positivity : 0 < 2 * t * v)).2
    have he' : q / t * (2 * t * v) = 2 * q * v := by
      field_simp [ht0.ne']
    rw [he']
    nlinarith only [hqSq, sq_nonneg (v - q)]
  have h := Real.antitone_arccos hmin
  change circleHalfCapacity t v ≤ circleHalfCapacity t q at h
  rw [circleHalfCapacity_symm t v, circleHalfCapacity_symm t q] at h
  exact h.trans_eq (endpoint_junction hq ht0 (by linarith only [hqSq]))

theorem endpointCapacity_antitone_lower {a b t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : upperRadius < t) :
    endpointCapacity b t ≤ endpointCapacity a t := by
  have hb := ha.trans_le hab
  by_cases hA : a ^ 2 ≤ t ^ 2 - upperRadius ^ 2
  · simp only [endpointCapacity, ite_eq_left hA]
    by_cases hB : b ^ 2 ≤ t ^ 2 - upperRadius ^ 2
    · simp only [ite_eq_left hB, le_refl]
    · simp only [ite_eq_right hB]
      exact circleHalfCapacity_le_radial_arcsin hb ht
  · have hB : ¬ b ^ 2 ≤ t ^ 2 - upperRadius ^ 2 := by
      have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
      exact fun hb' => hA (hsq.trans hb')
    simp only [endpointCapacity, ite_eq_right hA, ite_eq_right hB]
    rw [circleHalfCapacity_symm b t, circleHalfCapacity_symm a t]
    exact circleHalfCapacity_antitone (upperRadius_pos.trans ht) ha hab (le_of_not_ge hA)

end
end DiskCovering.N27.Lower.Classification.OneDeepTail

namespace DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.N27.Lower.Classification.OneDeepTail
noncomputable section

def endpoint (ownerRadius shellRadius : ℝ) : ℝ :=
  if (ownerRadius - 1) ^ 2 ≤ shellRadius ^ 2 - 1 then Real.arcsin (1 / shellRadius)
  else beta (ownerRadius - 1) shellRadius

theorem endpoint_scale (o t : ℝ) :
    endpoint o t = endpointCapacity (upperRadius * (o - 1)) (upperRadius * t) := by
  have hcondition : (upperRadius * (o - 1)) ^ 2 ≤ (upperRadius * t) ^ 2 - upperRadius ^ 2 ↔
      (o - 1) ^ 2 ≤ t ^ 2 - 1 := by
    rw [mul_pow, show (upperRadius * t) ^ 2 - upperRadius ^ 2 =
      upperRadius ^ 2 * (t ^ 2 - 1) by ring]
    constructor
    · intro h
      by_contra hlt
      exact absurd h (not_le_of_gt (mul_lt_mul_of_pos_left (lt_of_not_ge hlt)
        (sq_pos_of_pos upperRadius_pos)))
    · intro h
      exact mul_le_mul_of_nonneg_left h (sq_nonneg upperRadius)
  unfold endpoint endpointCapacity
  simp only [hcondition]
  split_ifs
  · congr 1
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [upperRadius_pos.ne', ht]
  · have h := beta_scale (o - 1) (upperRadius * t)
    simpa [upperRadius_pos.ne'] using h

theorem endpoint_antitone_owner {a b t : ℝ} (ha : 1 < a) (hab : a ≤ b) (ht : 1 < t) :
    endpoint b t ≤ endpoint a t := by
  rw [endpoint_scale, endpoint_scale]
  apply endpointCapacity_antitone_lower
  · exact mul_pos upperRadius_pos (sub_pos.mpr ha)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hab 1) upperRadius_pos.le
  · nlinarith [upperRadius_pos]

end
end DiskCovering.N27.Lower.Classification.OneDeepMass
end
