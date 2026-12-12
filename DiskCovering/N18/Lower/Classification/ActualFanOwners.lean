module

public import DiskCovering.N18.Lower.Classification.ActualMixedFans

@[expose] public section

/-!
The owner word of an actual fan.  Every letter is the outer endpoint of
the genuine BI edge between two consecutive actual mixed faces.  Hence
the first and last letters are the guards of the two actual BII endpoint
faces, and each BBI row retains exactly two consecutive owner letters.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

private theorem list_get_pair_mem {α : Type*} (xs : List α) (j : Nat)
    (hj : j+1<xs.length) :
    (xs.get ⟨j,by omega⟩,xs.get ⟨j+1,hj⟩)∈xs.zip xs.tail := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
      cases xs with
      | nil => simp at hj
      | cons b ys =>
          cases j with
          | zero => simp
          | succ j =>
              have ht : j+1<(b::ys).length := by
                simp only [List.length_cons] at hj ⊢
                omega
              simpa using List.mem_cons_of_mem (a,b) (ih j ht)

private theorem list_get_append_left {α : Type*} (xs ys : List α) (j : Fin xs.length) :
    (xs++ys).get ⟨j.val,by simp only [List.length_append]; omega⟩=xs.get j := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons a xs ih =>
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · exact ih j

private theorem list_get_append_last {α : Type*} (xs : List α) (b : α) :
    (xs++[b]).get ⟨xs.length,by simp⟩=b := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

structure FanJoinOwner (L : RawInnerLabeling P) (i : Fin L.branch.k)
    (f g : L.FanFace P i) where
  owner : Fin P.boundary.count
  first_mem : P.boundary.owner owner∈f.val.val.val
  second_mem : P.boundary.owner owner∈g.val.val.val

theorem fanJoinOwner_exists (L : RawInnerLabeling P) (i : Fin L.branch.k)
    (f g : L.FanFace P i) (hfg : (L.fanGraph P i).Adj f g) :
    Nonempty (FanJoinOwner P L i f g) := by
  obtain ⟨hne,e,hBI,hfe,hge⟩ := hfg
  have hve : L.circle.vertex i∈e := common_vertex_on_shared_edge P f.val.val g.val.val
    (fun h => hne (Subtype.ext h)) hfe hge f.property g.property
  obtain ⟨v,hvi,b,hbo,he⟩ := hBI
  have hbf : b∈f.val.val.val := incident_endpoint P f.val.val hfe (by rw [he]; simp)
  have hbg : b∈g.val.val.val := incident_endpoint P g.val.val hge (by rw [he]; simp)
  obtain ⟨q,hq⟩ := (P.boundary.owner_range b).1 hbo
  exact ⟨⟨q,by simpa only [hq] using hbf,by simpa only [hq] using hbg⟩⟩

namespace ActualMixedFan

variable {L : RawInnerLabeling P} {i : Fin L.branch.k} (A : ActualMixedFan P L i)

theorem path_length : A.path.length=(A.bbi P).length+2 := by
  rw [A.path_decomposition P]
  simp [bbi]

def pathFace (j : Fin ((A.bbi P).length+2)) : L.FanFace P i :=
  A.path.get ⟨j.val,by rw [A.path_length P]; exact j.isLt⟩

def bbiFace (j : Fin (A.bbi P).length) : MixedFace P :=
  (A.bbiPath P).get ⟨j.val,by simpa only [bbi,List.length_map] using j.isLt⟩ |>.val

theorem bbiFace_eq_get (j : Fin (A.bbi P).length) :
    A.bbiFace P j=(A.bbi P).get j := by
  have hj : j.val < (A.bbiPath P).length := by simpa only [bbi,List.length_map] using j.isLt
  have hm : j.val < ((A.bbiPath P).map Subtype.val).length := by
    simpa only [bbi] using j.isLt
  change ((A.bbiPath P)[j.val]'hj).val = ((A.bbiPath P).map Subtype.val)[j.val]'hm
  simp only [List.getElem_map]

theorem bbiFace_BBI (j : Fin (A.bbi P).length) : ¬IsBII P (A.bbiFace P j).val := by
  have hmem := List.get_mem (A.bbiPath P)
    ⟨j.val,by simpa only [bbi,List.length_map] using j.isLt⟩
  exact (A.bbiPath_mem_iff P _).1 hmem

theorem pathFace_injective : Function.Injective (A.pathFace P) := by
  intro j k h
  have hindex := List.nodup_iff_injective_get.mp A.nodup h
  exact Fin.ext (congrArg (fun t : Fin A.path.length => t.val) hindex)

theorem pathFace_actual_injective :
    Function.Injective (fun j => (A.pathFace P j).val.val) := by
  intro j k h
  exact A.pathFace_injective P (Subtype.ext (Subtype.ext h))

theorem pathFace_first : A.pathFace P ⟨0,by omega⟩=L.fanStart P i := by
  have h := A.first
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by have := A.length_ge_two; omega)] at h
  exact Option.some.inj h

theorem pathFace_last :
    A.pathFace P (Fin.last ((A.bbi P).length+1))=L.fanEnd P i := by
  have h := A.last
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by have := A.length_ge_two; omega)] at h
  have hi : A.path.length - 1 = (A.bbi P).length + 1 := by rw [A.path_length P]; omega
  change A.path[(A.bbi P).length+1] = L.fanEnd P i
  simpa only [hi] using Option.some.inj h

theorem pathFace_middle (j : Fin (A.bbi P).length) :
    (A.pathFace P j.castSucc.succ).val=A.bbiFace P j := by
  simp [pathFace,A.path_decomposition P,bbiFace,bbi,List.get_eq_getElem]
  have hj : j.castSucc.val < (A.bbiPath P).length := by
    change j.val < (A.bbiPath P).length
    simpa only [bbi,List.length_map] using j.isLt
  have hl := list_get_append_left (A.bbiPath P) [L.fanEnd P i] ⟨j.val,hj⟩
  exact congrArg (fun f : L.FanFace P i => f.val) hl

theorem pathFace_adjacent (j : Fin ((A.bbi P).length+1)) :
    (L.fanGraph P i).Adj (A.pathFace P j.castSucc) (A.pathFace P j.succ) := by
  apply (A.adjacent _ _).2
  apply List.mem_map.mpr
  refine ⟨(A.pathFace P j.castSucc,A.pathFace P j.succ),?_,rfl⟩
  exact list_get_pair_mem A.path j.val (by rw [A.path_length P]; omega)

def joinOwner (j : Fin ((A.bbi P).length+1)) :
    FanJoinOwner P L i (A.pathFace P j.castSucc) (A.pathFace P j.succ) :=
  Classical.choice (fanJoinOwner_exists P L i _ _ (A.pathFace_adjacent P j))

/-- The requested literal actual-owner word, with one more letter than
the BBI run. -/
def ownerPath : Fin ((A.bbi P).length+1) → Fin P.boundary.count :=
  fun j => (A.joinOwner P j).owner

theorem ownerPath_first_mem (j : Fin ((A.bbi P).length+1)) :
    P.boundary.owner (A.ownerPath P j)∈(A.pathFace P j.castSucc).val.val.val :=
  (A.joinOwner P j).first_mem

theorem ownerPath_second_mem (j : Fin ((A.bbi P).length+1)) :
    P.boundary.owner (A.ownerPath P j)∈(A.pathFace P j.succ).val.val.val :=
  (A.joinOwner P j).second_mem

theorem ownerPath_first_incident (j : Fin ((A.bbi P).length+1)) :
    incident P (A.pathFace P j.castSucc).val.val
      s(L.circle.vertex i,P.boundary.owner (A.ownerPath P j)) :=
  (pair_incident_iff P _ _ _).2
    ⟨inner_outer_ne P (L.circle_vertex_inner P i)
      ((P.boundary.owner_range _).2 ⟨_,rfl⟩),
      (A.pathFace P j.castSucc).property,A.ownerPath_first_mem P j⟩

theorem ownerPath_second_incident (j : Fin ((A.bbi P).length+1)) :
    incident P (A.pathFace P j.succ).val.val
      s(L.circle.vertex i,P.boundary.owner (A.ownerPath P j)) :=
  (pair_incident_iff P _ _ _).2
    ⟨inner_outer_ne P (L.circle_vertex_inner P i)
      ((P.boundary.owner_range _).2 ⟨_,rfl⟩),
      (A.pathFace P j.succ).property,A.ownerPath_second_mem P j⟩

theorem ownerPath_first : A.ownerPath P ⟨0,by omega⟩=
    (L.circleSupportDatum P ((finRotate L.branch.k).symm i)).guard := by
  have hm := A.ownerPath_first_mem P ⟨0,by omega⟩
  have hi : (⟨0,by omega⟩ : Fin ((A.bbi P).length+1)).castSucc =
      (⟨0,by omega⟩ : Fin ((A.bbi P).length+2)) := Fin.ext rfl
  rw [hi,A.pathFace_first P] at hm
  obtain ⟨b,hb,hu⟩ := mixed_BII_outer_unique P
    (L.circleSupport P ((finRotate L.branch.k).symm i))
    (L.circleSupport_BII P _)
  apply P.boundary.owner_injective
  exact (hu _ ⟨hm,(P.boundary.owner_range _).2 ⟨_,rfl⟩⟩).trans
    (hu _ ⟨(L.circleSupportDatum P _).owner_mem,
      (P.boundary.owner_range _).2 ⟨_,rfl⟩⟩).symm

theorem ownerPath_last : A.ownerPath P (Fin.last (A.bbi P).length)=
    (L.circleSupportDatum P i).guard := by
  have hm := A.ownerPath_second_mem P (Fin.last (A.bbi P).length)
  have hindex : (Fin.last (A.bbi P).length).succ=Fin.last ((A.bbi P).length+1) := Fin.ext rfl
  rw [hindex,A.pathFace_last P] at hm
  obtain ⟨b,hb,hu⟩ := mixed_BII_outer_unique P (L.circleSupport P i) (L.circleSupport_BII P i)
  apply P.boundary.owner_injective
  exact (hu _ ⟨hm,(P.boundary.owner_range _).2 ⟨_,rfl⟩⟩).trans
    (hu _ ⟨(L.circleSupportDatum P i).owner_mem,
      (P.boundary.owner_range _).2 ⟨_,rfl⟩⟩).symm

/-- A BI edge cannot occur twice in a simple actual face path.  The two
actual incident faces identify its two positions, and the path's direction
precludes interchanging their consecutive indices. -/
theorem ownerPath_injective : Function.Injective (A.ownerPath P) := by
  intro j k hjk
  let edge := s(L.circle.vertex i,P.boundary.owner (A.ownerPath P j))
  have hj0 := A.ownerPath_first_incident P j
  have hj1 := A.ownerPath_second_incident P j
  have hk0 : incident P (A.pathFace P k.castSucc).val.val edge := by
    dsimp [edge]
    rw [hjk]
    exact A.ownerPath_first_incident P k
  have hk1 : incident P (A.pathFace P k.succ).val.val edge := by
    dsimp [edge]
    rw [hjk]
    exact A.ownerPath_second_incident P k
  have hjne : (A.pathFace P j.castSucc).val.val≠(A.pathFace P j.succ).val.val := by
    intro h
    have hh := congrArg Fin.val (A.pathFace_actual_injective P h)
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega
  have hpair := incidentFaces_eq_pair (incident P) hjne hj0 hj1 (incident_card_le_two P edge)
  have hk0mem : (A.pathFace P k.castSucc).val.val∈
      incidentFaces (incident P) edge := by simp [incidentFaces,hk0]
  have hk1mem : (A.pathFace P k.succ).val.val∈
      incidentFaces (incident P) edge := by simp [incidentFaces,hk1]
  rw [hpair] at hk0mem hk1mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk0mem hk1mem
  rcases hk0mem with h0 | h0
  · have h := congrArg Fin.val (A.pathFace_actual_injective P h0)
    exact Fin.ext h.symm
  · have h0' := congrArg Fin.val (A.pathFace_actual_injective P h0)
    rcases hk1mem with h1 | h1
    · have h1' := congrArg Fin.val (A.pathFace_actual_injective P h1)
      simp only [Fin.val_castSucc,Fin.val_succ] at h0' h1'
      omega
    · have h1' := congrArg Fin.val (A.pathFace_actual_injective P h1)
      simp only [Fin.val_castSucc,Fin.val_succ] at h0' h1'
      omega

theorem ownerPath_step_ne (j : Fin (A.bbi P).length) :
    A.ownerPath P j.castSucc≠A.ownerPath P j.succ := by
  intro h
  have hh := congrArg Fin.val (A.ownerPath_injective P h)
  simp only [Fin.val_castSucc,Fin.val_succ] at hh
  omega

theorem bbiFace_vertices (j : Fin (A.bbi P).length) :
    (A.bbiFace P j).val.val=
      {L.circle.vertex i,P.boundary.owner (A.ownerPath P j.castSucc),
        P.boundary.owner (A.ownerPath P j.succ)} := by
  have hleft := A.ownerPath_second_mem P j.castSucc
  rw [A.pathFace_middle P j] at hleft
  have hright := A.ownerPath_first_mem P j.succ
  have hindex : j.succ.castSucc=j.castSucc.succ := Fin.ext rfl
  rw [hindex,A.pathFace_middle P j] at hright
  have hinner : L.circle.vertex i∈(A.bbiFace P j).val.val := by
    rw [← A.pathFace_middle P j]
    exact (A.pathFace P j.castSucc.succ).property
  exact Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members (A.bbiFace P j).val
    (inner_outer_ne P (L.circle_vertex_inner P i) ((P.boundary.owner_range _).2 ⟨_,rfl⟩))
    (inner_outer_ne P (L.circle_vertex_inner P i) ((P.boundary.owner_range _).2 ⟨_,rfl⟩))
    (P.boundary.owner_injective.ne (A.ownerPath_step_ne P j)) hinner hleft hright

theorem ownerPath_neighbor (j : Fin ((A.bbi P).length+1)) :
    (graph P).Adj (L.circle.vertex i) (P.boundary.owner (A.ownerPath P j)) := by
  simpa only [SimpleGraph.mem_edgeSet] using incident_edge P _ _ (A.ownerPath_first_incident P j)

theorem empty_iff_equal_guards : A.bbi P=[] ↔
    (L.circleSupportDatum P ((finRotate L.branch.k).symm i)).guard=
      (L.circleSupportDatum P i).guard := by
  constructor
  · intro h
    have hidx : (⟨0,by omega⟩ : Fin ((A.bbi P).length+1))=
        Fin.last (A.bbi P).length := Fin.ext (by simp [h])
    rw [← A.ownerPath_first P,← A.ownerPath_last P,hidx]
  · intro h
    have heq : A.ownerPath P ⟨0,by omega⟩=A.ownerPath P (Fin.last (A.bbi P).length) := by
      rw [A.ownerPath_first P,A.ownerPath_last P]
      exact h
    have hlen := congrArg Fin.val (A.ownerPath_injective P heq)
    apply List.eq_nil_of_length_eq_zero
    simpa only [Fin.val_zero,Fin.val_last] using hlen.symm

end ActualMixedFan

end
end DiskCovering.N18.Lower.Classification.ActualDisk
