module

public import DiskCovering.N18.Lower.Classification.ActualFanDegree
public import DiskCovering.N18.Lower.Classification.ActualInnerLabeling
public import DiskCovering.N18.Lower.Classification.KernelPhysicalLabeling

@[expose] public section

/-! The core-degree column is exactly the number of actual II neighbours.
Together with the physical fan owner word this proves the final literal
integer degree check, including empty fans. -/

namespace DiskCovering.N18.Lower.Classification.Census
open Geometry.Basic (length)

open scoped Classical

private theorem eraseDups_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
      cases xs with
      | nil => simp
      | cons a xs =>
          rw [List.eraseDups_cons]
          apply List.nodup_cons.mpr
          constructor
          · simp [List.mem_eraseDups]
          · apply ih (xs.filter (fun b => !b == a)).length ?_ _ rfl
            have hf := List.length_filter_le (fun b : Nat => !b == a) xs
            simp only [List.length_cons] at hlen
            omega

theorem coreDegree_eq_vertexNeighbors (fs : Faces) (v : Nat) :
    coreDegree fs v=(vertexNeighbors (tableSets fs) v).card := by
  classical
  unfold coreDegree
  rw [← List.toFinset_card_of_nodup (eraseDups_nodup _)]
  congr 1
  ext w
  simp only [List.mem_toFinset,List.mem_eraseDups,List.mem_filter,
    List.mem_flatten,List.contains_iff_mem,decide_eq_true_eq,
    vertexNeighbors,Finset.mem_erase,Finset.mem_biUnion,Finset.mem_filter,
    tableSets,Finset.mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨⟨f,⟨hf,hvf⟩,hwf⟩,hwv⟩
    refine ⟨hwv,⟨f.toFinset,⟨?_,?_⟩,?_⟩⟩
    · exact ⟨f,hf,rfl⟩
    · exact List.mem_toFinset.mpr hvf
    · exact List.mem_toFinset.mpr hwf
  · rintro ⟨hwv,⟨s,⟨⟨f,hf,rfl⟩,hvf⟩,hwf⟩⟩
    exact ⟨⟨f,⟨hf,List.mem_toFinset.mp hvf⟩,List.mem_toFinset.mp hwf⟩,hwv⟩

end DiskCovering.N18.Lower.Classification.Census

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem circle_label_value (i : Fin L.branch.k) :
    innerLabelValue P L.innerLabel (L.circle.vertex i)=i.val := by
  rw [← L.circle_label i]
  exact DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_label P L.innerLabel _

def circleInnerNeighbors (i : Fin L.branch.k) : Finset (Vertex P) :=
  ((graph P).neighborFinset (L.circle.vertex i)).filter (fun v => v∈P.innerSites)

theorem innerNeighborCodes (i : Fin L.branch.k) :
    (L.circleInnerNeighbors P i).image (innerLabelValue P L.innerLabel)=
      DiskCovering.N18.Lower.Classification.Census.vertexNeighbors (actualInnerFaceSets P L.innerLabel) i.val := by
  ext w
  constructor
  · intro hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    have hai := (Finset.mem_filter.mp ha).2
    have hadj := ((graph P).mem_neighborFinset _ _).1 (Finset.mem_filter.mp ha).1
    let e : Edge P := ⟨s(L.circle.vertex i,a), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
    have hII : ∀ v, v∈e.val → v∈P.innerSites := by
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact L.circle_vertex_inner P i
      · exact hai
    obtain ⟨f,hf,hfe⟩ := L.II_edge_has_III P e hII
    have hmembers := ((pair_incident_iff P f _ _).1 hfe).2
    have hne : innerLabelValue P L.innerLabel a≠i.val := by
      intro hc
      have heq : a=L.circle.vertex i := DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_injective P L.innerLabel
        hai (L.circle_vertex_inner P i) (hc.trans (L.circle_label_value P i).symm)
      exact hadj.ne heq.symm
    apply Finset.mem_erase.mpr
    refine ⟨hne,Finset.mem_biUnion.mpr ⟨DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.faceCode P L.innerLabel f,?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩,?_⟩
      exact Finset.mem_image.mpr ⟨L.circle.vertex i,hmembers.1,L.circle_label_value P i⟩
    · exact Finset.mem_image.mpr ⟨a,hmembers.2,rfl⟩
  · intro hw
    obtain ⟨hwne,hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨s,hs,hw⟩ := Finset.mem_biUnion.mp hw
    have hs' := Finset.mem_filter.mp hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs'.1
    have hIII : III P f := (Finset.mem_filter.mp hf).2
    obtain ⟨a,haf,haCode⟩ := Finset.mem_image.mp hw
    have hai := III_vertex_inner P f hIII a haf
    have hif : L.circle.vertex i∈f.val := by
      have hm := (DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.mem_faceCode P L.innerLabel f hIII
        ⟨i.val,by omega⟩).1 hs'.2
      rwa [L.circle_label i] at hm
    have hne : L.circle.vertex i≠a := by
      intro heq
      apply hwne
      rw [← haCode,← heq,L.circle_label_value P i]
    have hadj : (graph P).Adj (L.circle.vertex i) a :=
      (triangle P f).adj_of_mem_vertices (graph P) (triangle_valid P f) hne
        (by simpa only [vertices_eq] using hif) (by simpa only [vertices_eq] using haf)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
      ⟨((graph P).mem_neighborFinset _ _).2 hadj,hai⟩,haCode⟩

theorem coreDegree_actual (i : Fin L.branch.k) :
    DiskCovering.N18.Lower.Classification.Census.coreDegree (L.core P) i.val=(L.circleInnerNeighbors P i).card := by
  rw [DiskCovering.N18.Lower.Classification.Census.coreDegree_eq_vertexNeighbors,RawInnerLabeling.core,
    DiskCovering.N18.Lower.Classification.Census.tableSets_finiteFaceTable,← L.innerNeighborCodes P i]
  apply Finset.card_image_of_injOn
  intro u hu v hv heq
  exact DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_injective P L.innerLabel
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 heq

theorem actual_fan_core_degree (i : Fin L.branch.k) :
    (graph P).degree (L.circle.vertex i)=
      DiskCovering.N18.Lower.Classification.Census.coreDegree (L.core P) i.val+((actualMixedFan P L i).bbi P).length+1 := by
  rw [L.coreDegree_actual P i]
  exact (actualMixedFan P L i).actual_degree_eq_inner_add_fan P

theorem fan_degree_check (fans : DiskCovering.N18.Lower.Classification.Census.Fans)
    (hlength : ∀ i : Fin L.branch.k,
      (fans.getD i.val []).length=((actualMixedFan P L i).bbi P).length) :
    DiskCovering.N18.Lower.Classification.Census.degreeCheck ⟨L.branch,L.core P⟩ fans=true := by
  apply List.all_eq_true.mpr
  intro v hv
  let i : Fin L.branch.k := ⟨v,List.mem_range.mp hv⟩
  apply decide_eq_true_eq.mpr
  change 4≤DiskCovering.N18.Lower.Classification.Census.coreDegree (L.core P) i.val+(fans.getD i.val []).length+1
  rw [hlength i,L.coreDegree_actual P i]
  exact (actualMixedFan P L i).actual_fan_degree_bound P

end RawInnerLabeling

end
end DiskCovering.N18.Lower.Classification.ActualDisk
