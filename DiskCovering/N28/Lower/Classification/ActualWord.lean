module

public import DiskCovering.N28.Lower.Classification.ActualAnnulus
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

abbrev Steps := Σ i : Fin A.rim.size, Fin (A.advance i)

include A in
theorem exists_outer_face (a : Fin C.count) :
    ∃ f : VoronoiFace d, (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ f.val := by
  apply (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.edge_has_face C) A.diagram.normalized A.diagram.radius_lt_half
  exact (pair_mem_voronoiEdges_iff d _ _).mpr
    ((Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) a)

def ordinary (a : Fin C.count) := (exists_outer_face A a).choose

theorem ordinary_pair (a : Fin C.count) : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ (ordinary A a).val :=
  (exists_outer_face A a).choose_spec

include A in
theorem face_owner_pair (ho : IsEmpty (OwnerFace d)) {a : Fin C.count}
    {f : VoronoiFace d} (h : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ f.val) :
    f.val ∩ unitBoundaryCells d = (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a := by
  have h2 : ((Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a).card=2 := Finset.card_pair (C.neighbor_labels_ne
    (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) a)
  have hcard : (f.val ∩ unitBoundaryCells d).card < 3 := by
    rw [← f.card]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left,?_⟩
    intro he
    exact ho.false ⟨f,Finset.inter_eq_left.mp he⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    refine Finset.mem_inter.mpr ⟨h hv,?_⟩
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact C.owner_boundary a
    · simpa only [Finset.mem_singleton.mp hv] using C.owner_boundary (C.next a)
  · omega

theorem ordinary_inj (ho : IsEmpty (OwnerFace d)) : Function.Injective (ordinary A) := by
  intro a b he
  apply (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_injective C) (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega)
  rw [←face_owner_pair A ho (ordinary_pair A a),he,face_owner_pair A ho (ordinary_pair A b)]

theorem rim_has_one_owner (i : Fin A.rim.size) :
    (A.rim.outsideFace i).val ∩ unitBoundaryCells d = {A.rim.support i} := by
  have hs (j : Fin A.rim.size) : A.rim.vertex j ∉ unitBoundaryCells d :=
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem j)).1)
  rw [A.rim.outside_vertices]
  ext x
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h|h|h,hx⟩
    · exact (hs i (h ▸ hx)).elim
    · exact (hs _ (h ▸ hx)).elim
    · exact h
  · rintro rfl; exact ⟨Or.inr (Or.inr rfl),A.rim.support_outer i⟩

private theorem ordinary_middle (hQ : originalBlock A.root = interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (a : Fin C.count) :
    ∃ p : Steps A, A.middleFace p.1 p.2 = ordinary A a := by
  have h := ordinary_pair A a
  have howner : C.owner a ∈ (ordinary A a).val := h (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have houtside : ¬ (ordinary A a).val ⊆ originalBlock A.root := fun hsub =>
    (mem_interiorSites.mp (originalBlock_subset A.root (hsub howner))) (C.owner_boundary a)
  rcases A.exterior_cases hQ _ houtside with hall|⟨i,hi⟩|⟨i,j,hj⟩
  · exact (ho.false ⟨_,hall⟩).elim
  · have h2 := face_owner_pair A ho h
    rw [←hi,rim_has_one_owner] at h2
    have hcard := congrArg Finset.card h2
    have hne := C.neighbor_labels_ne
      (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) a
    simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,hne] at hcard
  · exact ⟨⟨i,j⟩,hj⟩

/-- Every original outer boundary edge is bought by one advancing shell
slot. Euler shows that every such slot occurs, including at a cyclic seam. -/
theorem Frame.step_bijection (hQ : originalBlock A.root = interiorSites d)
    (ho : IsEmpty (OwnerFace d)) :
    ∃ e : Fin C.count ≃ Steps A, ∀ a, (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ (A.middleFace (e a).1 (e a).2).val := by
  let select := fun a => (ordinary_middle A hQ ho a).choose
  have hs (a) : A.middleFace (select a).1 (select a).2 = ordinary A a :=
    (ordinary_middle A hQ ho a).choose_spec
  have hinj : Function.Injective select := by
    intro a b hab
    apply ordinary_inj A ho
    rw [←hs,←hs,hab]
  have hb : Fintype.card (Fin C.count) = Fintype.card (Steps A) := by
    have hsum := A.advance_sum hQ
    have hz := Fintype.card_eq_zero_iff.mpr ho
    simp only [Steps,Fintype.card_fin,Fintype.card_sigma]
    omega
  refine ⟨Equiv.ofBijective select ((Fintype.bijective_iff_injective_and_card select).mpr ⟨hinj,hb⟩),?_⟩
  intro a
  change (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ (A.middleFace (select a).1 (select a).2).val
  rw [hs]
  exact ordinary_pair A a

/-- The first division of the 18-owner layer keeps the actual OOO face or actual
three-face fan. If neither exists, all nine genuine shell fans have length two. -/
theorem Frame.eighteen_routes (h18 : C.count=18) (hn : n=28) :
    Nonempty (OwnerFace d) ∨ (∃ i, 3 ≤ A.advance i) ∨
    (A.rim.size=9 ∧ (deepSites d).card=1 ∧ ∀ i, A.advance i=2) := by
  obtain ⟨hQ,hkd⟩ := A.saturated (by omega)
  by_cases ho : Nonempty (OwnerFace d)
  · exact Or.inl ho
  by_cases h3 : ∃ i, 3 ≤ A.advance i
  · exact Or.inr (Or.inl h3)
  have hle (i : Fin A.rim.size) : A.advance i ≤ 2 := by
    by_contra! hi
    exact h3 ⟨i,by omega⟩
  have hs := A.advance_sum hQ
  have h0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp ho)
  rw [h0,Nat.add_zero,h18] at hs
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hle i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  obtain ⟨hk,hd⟩ : A.rim.size=9 ∧ (deepSites d).card=1 := by
    rcases hkd with ⟨h8,_⟩ | h9
    · rw [hs, h8] at hu
      norm_num at hu
    · exact h9
  refine Or.inr (Or.inr ⟨hk,hd,?_⟩)
  intro j
  by_contra hne
  have hj := hle j
  have hlt := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => hle i)
    ⟨j,Finset.mem_univ _,show A.advance j < 2 by omega⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hk,hs] at hlt
  norm_num at hlt

def Frame.supportOwner (i : Fin A.rim.size) : Fin C.count :=
  ((C.owner_range _).mp (A.rim.support_outer i)).choose

theorem Frame.supportOwner_eq (i : Fin A.rim.size) : C.owner (A.supportOwner i)=A.rim.support i :=
  ((C.owner_range _).mp (A.rim.support_outer i)).choose_spec

def Frame.slot (i : Fin A.rim.size) (j : Fin (A.advance i+1)) : Fin (A.star i).length :=
  ⟨j.val+1,by have := j.isLt; have := A.star_three i; unfold Frame.advance at *; omega⟩

def Frame.ownerAt (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size)
    (j : Fin (A.advance i+1)) : Fin C.count :=
  (A.middle_owner hQ i (A.slot i j) (by change 0<j.val+1; omega)
    (by change j.val+1+1<(A.star i).length; have := j.isLt; have := A.star_three i;
        unfold Frame.advance at *; omega)).choose

theorem Frame.ownerAt_eq (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size)
    (j : Fin (A.advance i+1)) : C.owner (A.ownerAt hQ i j)=(A.star i).vertex (A.slot i j) :=
  (A.middle_owner hQ i (A.slot i j) (by change 0<j.val+1; omega)
    (by change j.val+1+1<(A.star i).length; have := j.isLt; have := A.star_three i;
        unfold Frame.advance at *; omega)).choose_spec.1

private theorem rim_not_owner (i : Fin A.rim.size) (a : Fin C.count) :
    C.owner a ≠ A.rim.vertex i := by
  intro he
  exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1))
    (he ▸ C.owner_boundary a)

private theorem support_of_mem (i : Fin A.rim.size) (a : Fin C.count)
    (h : C.owner a∈(A.rim.outsideFace i).val) : a=A.supportOwner i := by
  rw [A.rim.outside_vertices] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  exact C.owner_injective (((h.resolve_left (rim_not_owner A i a)).resolve_left
    (rim_not_owner A _ a)).trans (A.supportOwner_eq i).symm)

theorem Frame.ownerAt_first (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) :
    A.ownerAt hQ i 0=A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) := by
  let P := A.star i
  let k : Fin (P.length-1) := ⟨0,by have := A.star_three i; change 0<(A.star i).length-1; omega⟩
  apply support_of_mem
  rw [←firstFace A i k rfl,A.ownerAt_eq,P.face_vertices]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem Frame.ownerAt_last (hQ : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) :
    A.ownerAt hQ i (Fin.last (A.advance i))=A.supportOwner i := by
  let P := A.star i
  let k : Fin (P.length-1) := ⟨P.length-2,by have := A.star_three i; change (A.star i).length-2<(A.star i).length-1; omega⟩
  have hk : k.val+2=P.length := by have := A.star_three i; dsimp [k,P]; omega
  apply support_of_mem
  rw [←lastFace A i k hk,A.ownerAt_eq,P.face_vertices]
  have he : A.slot i (Fin.last (A.advance i))=(⟨k.val,by have := k.isLt; omega⟩ : Fin P.length) := by
    apply Fin.ext
    change ((A.star i).length-3)+1=(A.star i).length-2
    have := A.star_three i
    omega
  rw [he]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/- The real outer edge and the positive exterior path give the same order
of the two owners in an advancing face. -/
theorem Frame.ownerAt_next_of_edge (hQ : originalBlock A.root = interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.advance i)) (a : Fin C.count)
    (he : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ (A.middleFace i j).val) :
    A.ownerAt hQ i j.succ = C.next (A.ownerAt hQ i j.castSucc) := by
  let P := A.star i
  let k : Fin (P.length - 1) := ⟨j.val + 1, by
    have hj := j.isLt
    change j.val < (A.star i).length - 3 at hj
    change j.val + 1 < (A.star i).length - 1
    omega⟩
  let l := A.slot i j.castSucc
  let r := A.slot i j.succ
  have htri : (A.middleFace i j).val = {A.rim.vertex i,P.vertex l,P.vertex r} :=
    P.face_vertices k
  have hright : P.vertex r ∈ (positiveTriangle (A.middleFace i j)).vertices := by
    rw [positiveTriangle_vertices, htri]
    simp
  have hrl : P.vertex r ≠ P.vertex l := by
    intro heq
    have hval := congrArg Fin.val (P.vertex.injective heq)
    change j.val + 1 + 1 = j.val + 1 at hval
    omega
  have hpositive : (P.vertex l,P.vertex r) ∈
      directedEdges (positiveTriangle (A.middleFace i j)) :=
    (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid A.diagram.normalized _) (P.face_direction k) hright
      (P.vertex_ne r) hrl).1
  have ha : C.owner a ∈ (A.middleFace i j).val := he (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have hb : C.owner (C.next a) ∈ (A.middleFace i j).val := he (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have hboundary := Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed C A.diagram.normalized
    A.diagram.radius_lt_half a (A.middleFace i j) ha hb
  rw [htri] at ha hb
  have hOwner (b : Fin C.count) (hm : C.owner b ∈
      ({A.rim.vertex i,P.vertex l,P.vertex r} : Finset (Fin n))) :
      C.owner b = P.vertex l ∨ C.owner b = P.vertex r := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, rim_not_owner A i b, false_or] using hm
  have hne := C.neighbor_labels_ne
    (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) a
  rcases hOwner a ha with hal | har <;> rcases hOwner (C.next a) hb with hbl | hbr
  · exact (hne (hal.trans hbl.symm)).elim
  · have left : a = A.ownerAt hQ i j.castSucc :=
      C.owner_injective (hal.trans (A.ownerAt_eq hQ i j.castSucc).symm)
    have right : C.next a = A.ownerAt hQ i j.succ :=
      C.owner_injective (hbr.trans (A.ownerAt_eq hQ i j.succ).symm)
    simpa [left] using right.symm
  · rw [har,hbl] at hboundary
    exact (Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse A.diagram.normalized _ hpositive hboundary).elim
  · exact (hne (har.trans hbr.symm)).elim

theorem Frame.ownerAt_next (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    A.ownerAt hQ i j.succ=C.next (A.ownerAt hQ i j.castSucc) := by
  obtain ⟨e,he⟩ := A.step_bijection hQ ho
  obtain ⟨a,ha⟩ := e.surjective ⟨i,j⟩
  exact A.ownerAt_next_of_edge hQ i j a
    ((congrArg (fun p : Steps A => (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ (A.middleFace p.1 p.2).val) ha).mp (he a))

theorem Frame.ownerAt_iterate (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    A.ownerAt hQ i j=C.next^[j.val] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  induction j using Fin.induction with
  | zero => exact A.ownerAt_first hQ i
  | succ j ih => rw [A.ownerAt_next hQ ho i j,ih]; exact (Function.iterate_succ_apply' _ _ _).symm

theorem Frame.support_advance (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (i : Fin A.rim.size) :
    A.supportOwner i=C.next^[A.advance i] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  rw [←A.ownerAt_last hQ i]
  exact A.ownerAt_iterate hQ ho i (Fin.last (A.advance i))


end
end DiskCovering.N28.Lower.Classification.ActualCentral
