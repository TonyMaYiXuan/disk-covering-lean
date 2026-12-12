module

public import DiskCovering.N27.Lower.B15.Elimination.AdditionalPath.TwoEars
meta import DiskCovering.N27.Lower.B15.Elimination.AdditionalPath.TwoEars
public import DiskCovering.N27.Lower.Classification.Bundle02
meta import DiskCovering.N27.Lower.Classification.Bundle02

@[expose] public section


/-! Global B15 owner ears, with no shell/deep/auxiliary hypothesis.
Every noncyclic owner edge skips exactly one owner. Adjacent ears violate
the unique actual face at a boundary edge; every other pair is excluded by
one of twelve literal physical-path negative cycles. -/
namespace DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.N27.Lower.Residual Residual.CompetitorGeometry DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N27.Lower.Classification.BoundarySourceRealization
open Elimination.AdditionalPath.Residual.FifteenTwoEars
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=15)

abbrev site (i : Fin 15) : Fin C.siteCount := Residual.CompetitorGeometry.owner C hc i

theorem site_injective : Function.Injective (site C hc) := by
  intro a b h
  have eqIndex : cycleIndex C hc a = cycleIndex C hc b := C.ownerCycle.owner_injective h
  exact Fin.ext (congrArg (fun i : Fin C.ownerCycle.count => i.val) eqIndex)

theorem site_mem (i : Fin 15) : site C hc i∈C.owners :=
  (C.ownerCycle_exact _).mpr ⟨cycleIndex C hc i,rfl⟩

theorem site_surjective {v : Fin C.siteCount} (hv : v∈C.owners) :
    ∃ i : Fin 15,site C hc i=v := by
  obtain ⟨j,hj⟩ := (C.ownerCycle_exact v).mp hv
  refine ⟨Fin.cast hc j,?_⟩
  simpa only [site,Residual.CompetitorGeometry.owner,cycleIndex,Fin.cast_cast,Fin.cast_refl,id_eq] using hj

theorem next_prev (i : Fin 15) : next (prev i)=i :=
  (finRotate 15).apply_symm_apply i
theorem prev_next (i : Fin 15) : prev (next i)=i :=
  (finRotate 15).symm_apply_apply i
theorem next_ne (i : Fin 15) : i≠next i := by
  have h : ∀ i : Fin 15,i≠next i := by native_decide
  exact h i

theorem step_cells (i : Fin 15) : ∃ p,sqNorm p=1 ∧
    VoronoiCell C.centers (site C hc i) p ∧
    VoronoiCell C.centers (site C hc (next i)) p := by
  refine ⟨C.ownerCycle.switch (cycleIndex C hc i),C.ownerCycle.switch_unit _,?_⟩
  have h := C.ownerCycle.switch_cells (cycleIndex C hc i)
  rw [cycleIndex_next] at h
  simpa only [site,Residual.CompetitorGeometry.owner,next,Residual.BoundaryGraphRealization.next_eq] using h

theorem step_adjacent (i : Fin 15) :
    VoronoiAdjacent C.centers (site C hc i) (site C hc (next i)) := by
  obtain ⟨p,_,ha,hb⟩ := step_cells C hc i
  exact ⟨fun h => next_ne i (site_injective C hc h),p,ha,hb⟩

theorem step_face_unique (i : Fin 15) (f g : C.Face)
    (hf : site C hc i∈f.val ∧ site C hc (next i)∈f.val)
    (hg : site C hc i∈g.val ∧ site C hc (next i)∈g.val) : f=g := by
  obtain ⟨p,hp,ha,hb⟩ := step_cells C hc i
  exact DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique C.prepared.normalizedCover
    (step_adjacent C hc i).1 hp ha hb f g hf.1 hf.2 hg.1 hg.2

def Ear (i : Fin 15) : Prop :=
  VoronoiAdjacent C.centers (site C hc (prev i)) (site C hc (next i))

theorem ear_face (i : Fin 15) (hi : Ear C hc i) : ∃ f : C.Face,
    f.val={site C hc (prev i),site C hc i,site C hc (next i)} := by
  have hl : VoronoiAdjacent C.centers (site C hc (prev i)) (site C hc i) := by
    simpa only [next_prev] using step_adjacent C hc (prev i)
  exact C.clique_has_actual_face hl (step_adjacent C hc i)
    (voronoiDualGraph_symmetric C.centers hi)

theorem adjacent_ears_excluded (i : Fin 15)
    (hi : Ear C hc i) (hj : Ear C hc (next i)) : False := by
  obtain ⟨f,hf⟩ := ear_face C hc i hi
  obtain ⟨g,hg⟩ := ear_face C hc (next i) hj
  have hfg : f=g := step_face_unique C hc i f g
    (by rw [hf];simp) (by rw [hg,prev_next];simp)
  have hm : site C hc (prev i)∈g.val := by rw [← hfg,hf];simp
  rw [hg,prev_next] at hm
  have hn : prev i≠i ∧ prev i≠next i ∧ prev i≠next (next i) := by
    have h : ∀ i : Fin 15,prev i≠i ∧ prev i≠next i ∧ prev i≠next (next i) := by native_decide
    exact h i
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact hn.1 (site_injective C hc h)
  · exact hn.2.1 (site_injective C hc h)
  · exact hn.2.2 (site_injective C hc h)

def vertex (base : Fin 15) (v : Fin 27) : Fin C.siteCount :=
  if hv : v.val<15 then site C hc (rotation base ⟨v.val,hv⟩) else site C hc base

theorem vertex_owner (base j : Fin 15) :
    vertex C hc base (ownerLabel j)=site C hc (rotation base j) := by
  have hj : j.val<27 := by have := j.isLt;omega
  simp [vertex,ownerLabel,label,Nat.mod_eq_of_lt hj,j.isLt]

theorem ownerLabel_val (j : Fin 15) : (ownerLabel j).val=j.val := by
  exact Nat.mod_eq_of_lt (by have := j.isLt;omega)

theorem separated_ears_excluded (base : Fin 15) (p : Fin 12)
    (hbase : Ear C hc base) (hp : Ear C hc (rotation base (offset p))) : False := by
  apply (certificates p).faces_excluded (checked p) C hc (rotation base)
    (frame base) (frame_valid base) (faces p) (mapping (certificates p).data)
    (map_checked base p) (vertex C hc base) (fun j => vertex_owner C hc base j)
  intro f hf
  simp only [faces,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · have hr : Residual.SourceIncidence.Related C
        (vertex C hc base (ownerLabel (prev (0 : Fin 15))))
        (vertex C hc base (ownerLabel (next (0 : Fin 15)))) := by
      apply Or.inr
      simpa only [vertex_owner,rotation_prev,rotation_next,rotation_zero,Ear] using hbase
    have h := face_of_pair C (vertex C hc base)
      (ownerLabel (prev (0 : Fin 15))) (ownerLabel (next (0 : Fin 15))) hr
    rw [ownerLabel_val, ownerLabel_val, show prev (0 : Fin 15) = 14 by decide,
      show next (0 : Fin 15) = 1 by decide] at h
    exact h
  · have hr : Residual.SourceIncidence.Related C
        (vertex C hc base (ownerLabel (prev (offset p))))
        (vertex C hc base (ownerLabel (next (offset p)))) := by
      apply Or.inr
      simpa only [vertex_owner,rotation_prev,rotation_next,Ear] using hp
    simpa only [ownerLabel_val] using face_of_pair C (vertex C hc base)
      (ownerLabel (prev (offset p))) (ownerLabel (next (offset p))) hr

/-- At most one actual B15 owner ear, independent of all inner counts. -/
theorem ear_unique {i j : Fin 15} (hi : Ear C hc i) (hj : Ear C hc j) : i=j := by
  by_contra hij
  rcases distinct_positions i j hij with h | h | ⟨p,hp⟩
  · subst j
    exact adjacent_ears_excluded C hc i hi hj
  · subst i
    exact adjacent_ears_excluded C hc j hj hi
  · rw [← hp] at hj
    exact separated_ears_excluded C hc i p hi hj

theorem ears_card_le_one : (Finset.univ.filter (Ear C hc)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact ear_unique C hc (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- Every other actual OO edge is one of these same ears. -/
theorem owner_edge_cases {a b : Fin 15}
    (hab : VoronoiAdjacent C.centers (site C hc a) (site C hc b)) :
    next a=b ∨ next b=a ∨ ∃ i : Fin 15,Ear C hc i ∧
      ((a=prev i ∧ b=next i) ∨ (b=prev i ∧ a=next i)) := by
  have hne : a≠b := fun h => hab.1 (congrArg (site C hc) h)
  have hB : C.owners.card=15 := C.ownerCycle_count.symm.trans hc
  let walk : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk
      (C.ownerCycle.owner (cycleIndex C hc a)) (C.ownerCycle.owner (cycleIndex C hc b)) :=
    SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
  have hspan := C.owner_one_edge_span walk (Nat.le_refl 1)
  have hs : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b≤2 := by
    simpa only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,site,Residual.CompetitorGeometry.owner,cycleIndex,Fin.val_cast,hc,hB]
      using hspan
  have finite : ∀ a b : Fin 15,a≠b → DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b≤2 →
      next a=b ∨ next b=a ∨ ∃ i : Fin 15,
        (a=prev i ∧ b=next i) ∨ (b=prev i ∧ a=next i) := by native_decide
  rcases finite a b hne hs with h | h | ⟨i,hi⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right;right
    refine ⟨i,?_,hi⟩
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hab
    · exact voronoiDualGraph_symmetric C.centers hab

theorem owner_span_one {a b : Fin 15}
    (hab : VoronoiAdjacent C.centers (site C hc a) (site C hc b)) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b≤2 := by
  have hB : C.owners.card=15 := C.ownerCycle_count.symm.trans hc
  let walk : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk
      (C.ownerCycle.owner (cycleIndex C hc a)) (C.ownerCycle.owner (cycleIndex C hc b)) :=
    SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
  have h := C.owner_one_edge_span walk (Nat.le_refl 1)
  simpa only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,site,Residual.CompetitorGeometry.owner,cycleIndex,Fin.val_cast,hc,hB] using h

/-- The middle owner of an ear has no actual nonowner neighbour.  The
complete actual link, not an assumed cyclic drawing, supplies this fact. -/
theorem ear_middle_unused (i : Fin 15) (hi : Ear C hc i)
    (v : Fin C.siteCount) (hv : v∉C.owners) :
    ¬VoronoiAdjacent C.centers (site C hc i) v := by
  obtain ⟨f,hf⟩ := ear_face C hc i hi
  let ends : Finset (Fin C.siteCount) := {site C hc (prev i),site C hc (next i)}
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun g : C.Face => g.linkTriangle) (site C hc i)).Adj a b)
      (ha : a∈ends) : b∈ends := by
    obtain ⟨_,_,hbo,g,hog,hag,hbg⟩ := hab
    simp only [DiskCovering.N27.Lower.Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hog hag hbg
    have hgf : g=f := by
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · apply step_face_unique C hc (prev i) g f
        · simpa only [next_prev] using And.intro hag hog
        · rw [next_prev,hf];simp
      · apply step_face_unique C hc i g f
        · exact ⟨hog,hag⟩
        · rw [hf];simp
    rw [hgf,hf] at hbg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hbg
    rcases hbg with h | h | h
    · simp [ends,h]
    · exact False.elim (hbo h)
    · simp [ends,h]
  have hwalk {a b : Fin C.siteCount}
      (p : (triangleLinkGraph (fun g : C.Face => g.linkTriangle) (site C hc i)).Walk a b) :
      a∈ends → b∈ends := by
    induction p with
    | nil => exact id
    | cons h p ih => exact fun ha => ih (hstep h ha)
  intro hadj
  have hleft : VoronoiAdjacent C.centers (site C hc i) (site C hc (prev i)) := by
    simpa only [next_prev] using (step_adjacent C hc (prev i)).symm
  obtain ⟨walk⟩ := C.actualLink_connected (site C hc i) _ _ hleft hadj
  have hm := hwalk walk (by simp [ends])
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact hv (h.symm ▸ site_mem C hc (prev i))
  · exact hv (h.symm ▸ site_mem C hc (next i))

def Inactive (i : Fin 15) : Prop :=
  ∀ v : Fin C.siteCount,v∉C.owners → ¬VoronoiAdjacent C.centers (site C hc i) v

/-- If either end of a boundary edge has no nonowner neighbour, its
actual incident face is one of the two literal adjacent owner ears. -/
theorem edge_face_ears (i : Fin 15)
    (hinactive : Inactive C hc i ∨ Inactive C hc (next i)) :
    Ear C hc i ∨ Ear C hc (next i) := by
  obtain ⟨f,hfi,hfn⟩ := C.actualLink_edge_has_face _ _ (step_adjacent C hc i)
  simp only [DiskCovering.N27.Lower.Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hfi hfn
  obtain ⟨v,hv,hvi,hvn⟩ := face_exists_third_label f (site C hc i) (site C hc (next i))
  have hiv := C.face_adjacency f hfi hv hvi.symm
  have hnv := C.face_adjacency f hfn hv hvn.symm
  have howner : v∈C.owners := by
    by_contra hvout
    rcases hinactive with hi | hn
    · exact hi v hvout hiv
    · exact hn v hvout hnv
  obtain ⟨j,rfl⟩ := site_surjective C hc howner
  have hji : j≠i := fun h => hvi (congrArg (site C hc) h)
  have hjn : j≠next i := fun h => hvn (congrArg (site C hc) h)
  have hij := owner_span_one C hc hiv
  have hnj := owner_span_one C hc hnv
  have finite : ∀ i j : Fin 15,j≠i → j≠next i →
      DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j≤2 → DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (next i) j≤2 →
      j=prev i ∨ j=next (next i) := by native_decide
  rcases finite i j hji hjn hij hnj with rfl | rfl
  · left
    exact C.face_adjacency f hv hfn hvn
  · right
    simpa only [Ear,prev_next] using hiv

/-- The complete active-owner subset has no unrecorded missing owner. -/
theorem inactive_iff_ear (i : Fin 15) : Inactive C hc i ↔ Ear C hc i := by
  constructor
  · intro hi
    have hl : Ear C hc (prev i) ∨ Ear C hc i := by
      simpa only [next_prev] using edge_face_ears C hc (prev i)
        (Or.inr (by simpa only [next_prev] using hi))
    have hr := edge_face_ears C hc i (Or.inl hi)
    rcases hl with hp | hi
    · rcases hr with hi | hn
      · exact hi
      · have he := ear_unique C hc hp hn
        have hne : prev i≠next i := by
          have h : ∀ i : Fin 15,prev i≠next i := by native_decide
          exact h i
        exact False.elim (hne he)
    · exact hi
  · intro hi
    exact ear_middle_unused C hc i hi

theorem has_nonowner_neighbor_iff (i : Fin 15) :
    (∃ v : Fin C.siteCount,v∉C.owners ∧ VoronoiAdjacent C.centers (site C hc i) v) ↔
      ¬Ear C hc i := by
  constructor
  · rintro ⟨v,hv,hiv⟩ hi
    exact ear_middle_unused C hc i hi v hv hiv
  · intro hi
    by_contra hnone
    apply hi
    apply (inactive_iff_ear C hc i).mp
    intro v hv hiv
    exact hnone ⟨v,hv,hiv⟩

theorem active_owner_set :
    (Finset.univ.filter (fun i : Fin 15 => ∃ v : Fin C.siteCount,
      v∉C.owners ∧ VoronoiAdjacent C.centers (site C hc i) v))=Finset.univ ∨
    ∃ e : Fin 15,Ear C hc e ∧
      (Finset.univ.filter (fun i : Fin 15 => ∃ v : Fin C.siteCount,
        v∉C.owners ∧ VoronoiAdjacent C.centers (site C hc i) v))=Finset.univ.erase e := by
  by_cases h : ∃ e : Fin 15,Ear C hc e
  · obtain ⟨e,he⟩ := h
    right
    refine ⟨e,he,?_⟩
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,
      and_true,has_nonowner_neighbor_iff]
    constructor
    · intro hi hie
      exact hi (hie.symm ▸ he)
    · intro hie hi
      exact hie (ear_unique C hc hi he)
  · left
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,has_nonowner_neighbor_iff]
    exact iff_true_intro (fun hi => h ⟨i,hi⟩)






end
end DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars
