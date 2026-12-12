module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

@[expose] public section

/-!
The actual original Voronoi edges and faces as finite F₂ chains.  Euler,
connectivity, and the free-edge theorem are supplied by the real cells and
their empty circumcircles.  The resulting filling statement has no
triangulation or linear-independence premise.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open DiskCovering.Geometry.Basic (unitDisk_iff)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

abbrev Edge {n : ℕ} (c : Fin n → Point) := ↥(voronoiEdges c)

namespace Edge

variable {n : ℕ} {c : Fin n → Point}

theorem card (e : Edge c) : e.val.card=2 :=
  ((mem_voronoiEdges_iff c e.val).mp e.prop).1

def labels (e : Edge c) : Fin 2 ↪o Fin n := e.val.orderEmbOfFin e.card

def src (e : Edge c) : Fin n := e.labels 0
def dst (e : Edge c) : Fin n := e.labels 1

theorem labels_mem (e : Edge c) (i : Fin 2) : e.labels i∈e.val :=
  e.val.orderEmbOfFin_mem e.card i

theorem src_ne_dst (e : Edge c) : e.src≠e.dst := e.labels.injective.ne (by decide)

theorem mem_iff (e : Edge c) (i : Fin n) : i∈e.val ↔ i=e.src ∨ i=e.dst := by
  constructor
  · intro hi
    have hmem : i∈Finset.univ.image e.labels := by
      unfold labels
      rw [Finset.image_orderEmbOfFin_univ]
      exact hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hmem
    fin_cases j <;> simp [src,dst]
  · rintro (rfl | rfl) <;> exact e.labels_mem _

theorem val_eq (e : Edge c) : e.val={e.src,e.dst} := by
  ext i
  simpa using e.mem_iff i

theorem adjacent (e : Edge c) : VoronoiAdjacent c e.src e.dst := by
  apply (pair_mem_voronoiEdges_iff c e.src e.dst).mp
  rw [←e.val_eq]
  exact e.prop

end Edge

def edgeOfAdjacent {n : ℕ} {c : Fin n → Point} {i j : Fin n}
    (hij : VoronoiAdjacent c i j) : Edge c :=
  ⟨{i,j},(pair_mem_voronoiEdges_iff c i j).mpr hij⟩

def touch {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) (e : Edge c) : Prop :=
  e.val⊆f.val

theorem touch_iff {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) (e : Edge c) :
    touch f e ↔ e.src∈f.val ∧ e.dst∈f.val := by
  rw [touch,e.val_eq]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem free_edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (S : Finset (VoronoiFace c)) (hS : S.Nonempty) :
    ∃ e : Edge c, (S.filter (fun f=>touch f e)).card=1 := by
  obtain ⟨⟨a,b⟩,he,hfree⟩ := exists_free_directed_edge h S hS
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  obtain ⟨_,_,haf,hbf,hab,_,_,_⟩ := directed_edge_owners h f hef
  have hadj : VoronoiAdjacent c a b := ⟨hab,f.witness,
    f.witness_mem h.no_three_collinear a haf,
    f.witness_mem h.no_three_collinear b hbf⟩
  let e : Edge c := edgeOfAdjacent hadj
  have heq : S.filter (fun f=>touch f e)=S.filter
      (fun f=>(a,b)∈directedEdges (positiveTriangle f) ∨
        (b,a)∈directedEdges (positiveTriangle f)) := by
    ext g
    simp only [Finset.mem_filter]
    rw [directed_or_swap_iff (siteGraph c) (positiveTriangle g)
      (positiveTriangle_valid h g),positiveTriangle_vertices]
    simp [touch,e,edgeOfAdjacent,hab,Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
  refine ⟨e,?_⟩
  rw [heq]
  exact hfree

def faceEdge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) : Fin 3 → Edge c := ![
  edgeOfAdjacent (f.edge_is_voronoi_adjacent h.no_three_collinear 0 1 (by decide)),
  edgeOfAdjacent (f.edge_is_voronoi_adjacent h.no_three_collinear 1 2 (by decide)),
  edgeOfAdjacent (f.edge_is_voronoi_adjacent h.no_three_collinear 2 0 (by decide))]

theorem faceEdge_injective {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) : Function.Injective (faceEdge h f) := by
  have h01 := f.labels.injective.ne (by decide : (0 : Fin 3)≠1)
  have h12 := f.labels.injective.ne (by decide : (1 : Fin 3)≠2)
  have h02 := f.labels.injective.ne (by decide : (0 : Fin 3)≠2)
  intro i j he
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    have h0 := congrArg (fun e : Edge c => f.labels 0∈e.val) he
    have h1 := congrArg (fun e : Edge c => f.labels 1∈e.val) he
    have h2 := congrArg (fun e : Edge c => f.labels 2∈e.val) he
    simp [faceEdge,edgeOfAdjacent,h01,h12,h02,Ne.symm h01]
      at h0 h1 h2

theorem faceEdge_touch {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) (i : Fin 3) :
    touch f (faceEdge h f i) := by
  fin_cases i <;> simp [touch,faceEdge,edgeOfAdjacent,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,f.labels_mem]

theorem touch_iff_faceEdge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) (e : Edge c) :
    touch f e ↔ ∃ i : Fin 3, faceEdge h f i=e := by
  constructor
  · intro he
    have he' := (touch_iff f e).mp he
    have hsrc := (f.mem_iff_labels e.src).mp he'.1
    have hdst := (f.mem_iff_labels e.dst).mp he'.2
    have hne := e.src_ne_dst
    rcases hsrc with hs | hs | hs <;> rcases hdst with ht | ht | ht
    · exact False.elim (hne (hs.trans ht.symm))
    · refine ⟨0,?_⟩
      apply Subtype.ext
      rw [e.val_eq,hs,ht]
      rfl
    · refine ⟨2,?_⟩
      apply Subtype.ext
      rw [e.val_eq,hs,ht]
      simp [faceEdge,edgeOfAdjacent,Finset.pair_comm]
    · refine ⟨0,?_⟩
      apply Subtype.ext
      rw [e.val_eq,hs,ht]
      simp [faceEdge,edgeOfAdjacent,Finset.pair_comm]
    · exact False.elim (hne (hs.trans ht.symm))
    · refine ⟨1,?_⟩
      apply Subtype.ext
      rw [e.val_eq,hs,ht]
      rfl
    · refine ⟨2,?_⟩
      apply Subtype.ext
      rw [e.val_eq,hs,ht]
      rfl
    · refine ⟨1,?_⟩
      apply Subtype.ext
      rw [e.val_eq,hs,ht]
      simp [faceEdge,edgeOfAdjacent,Finset.pair_comm]
    · exact False.elim (hne (hs.trans ht.symm))
  · rintro ⟨i,rfl⟩
    exact faceEdge_touch h f i

def faceBoundary {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) : Edge c → ZMod 2 :=
  fun e=>if touch f e then 1 else 0

theorem faceBoundary_sum {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) (e : Edge c) :
    faceBoundary f e=∑ i : Fin 3, if faceEdge h f i=e then (1 : ZMod 2) else 0 := by
  by_cases ht : touch f e
  · obtain ⟨i,hi⟩ := (touch_iff_faceEdge h f e).mp ht
    have hiff (j : Fin 3) : faceEdge h f j=e ↔ j=i := by
      rw [←hi]
      exact (faceEdge_injective h f).eq_iff
    simp_rw [hiff]
    simp [faceBoundary,ht]
  · have hnone (i : Fin 3) : faceEdge h f i≠e := by
      intro he
      exact ht ((touch_iff_faceEdge h f e).mpr ⟨i,he⟩)
    simp [faceBoundary,ht,hnone]

theorem incidence_entry {n : ℕ} {c : Fin n → Point} (v : Fin n) (e : Edge c) :
    FiniteComplex.FiniteCycleFilling.incidence Edge.src Edge.dst v e=
      if v∈e.val then (1 : ZMod 2) else 0 := by
  simp only [FiniteComplex.FiniteCycleFilling.incidence,e.mem_iff]

/-- The three original edges of one actual face have even incidence at
every original site, with no incidence data supplied separately. -/
theorem faceBoundary_closed {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    (FiniteComplex.FiniteCycleFilling.incidence Edge.src Edge.dst).mulVecLin (faceBoundary f)=0 := by
  classical
  funext v
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.zero_apply]
  simp_rw [faceBoundary_sum h f,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle (i : Fin 3) :
      (∑ e : Edge c, FiniteComplex.FiniteCycleFilling.incidence Edge.src Edge.dst v e*
        (if faceEdge h f i=e then (1 : ZMod 2) else 0))=
      FiniteComplex.FiniteCycleFilling.incidence Edge.src Edge.dst v (faceEdge h f i) := by
    simp
  simp_rw [hsingle,incidence_entry]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h01 := f.labels.injective.ne (by decide : (0 : Fin 3)≠1)
  have h12 := f.labels.injective.ne (by decide : (1 : Fin 3)≠2)
  have h02 := f.labels.injective.ne (by decide : (0 : Fin 3)≠2)
  by_cases h0 : v=f.labels 0
  · norm_num [Fin.sum_univ_succ,faceEdge,edgeOfAdjacent,Matrix.cons_val_two,h0,h01,h12,h02,
      Ne.symm h01,Ne.symm h12,Ne.symm h02]; decide +kernel
  by_cases h1 : v=f.labels 1
  · norm_num [Fin.sum_univ_succ,faceEdge,edgeOfAdjacent,Matrix.cons_val_two,h1,h01,h12,h02,
      Ne.symm h01,Ne.symm h12,Ne.symm h02]; decide +kernel
  by_cases h2 : v=f.labels 2
  · norm_num [Fin.sum_univ_succ,faceEdge,edgeOfAdjacent,Matrix.cons_val_two,h2,h01,h12,h02,
      Ne.symm h01,Ne.symm h12,Ne.symm h02]; decide +kernel
  · simp [faceEdge,edgeOfAdjacent,Matrix.cons_val_two,h0,h1,h2]

theorem faceBoundary_linearIndependent {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) : LinearIndependent (ZMod 2) (faceBoundary (c := c)) :=
  FiniteComplex.FiniteBoundaryIndependence.boundaries_linearIndependent touch (free_edge h)

theorem actual_label_connected {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) :
    FiniteComplex.FiniteCycleFilling.LabelConnected (Edge.src (c := c)) Edge.dst := by
  intro x hx u v
  have hcenters : ∀ i, inUnitDisk (c i) := by
    intro i
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall i,sq_nonneg r]
  have hstep {a b : Fin n} (hab : VoronoiAdjacent c a b) : x a=x b := by
    let e : Edge c := edgeOfAdjacent hab
    have ha : a∈e.val := by simp [e,edgeOfAdjacent]
    have hb : b∈e.val := by simp [e,edgeOfAdjacent]
    rcases (e.mem_iff a).mp ha with ha | ha <;>
      rcases (e.mem_iff b).mp hb with hb | hb
    · rw [ha,hb]
    · rw [ha,hb]
      exact hx e
    · rw [ha,hb]
      exact (hx e).symm
    · rw [ha,hb]
  have hp := voronoiDualGraph_reachable c hcenters u v
  induction hp with
  | refl => rfl
  | tail hp hab ih => exact ih.trans (hstep hab)

theorem actual_euler_card {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) :
    Fintype.card (VoronoiFace c)+Fintype.card (Fin n)=Fintype.card (Edge c)+1 := by
  have hcenters : ∀ i, inUnitDisk (c i) := by
    intro i
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall i,sq_nonneg r]
  have he := voronoi_dual_euler c hcenters h.no_four_cocircular
  have hF : Fintype.card (VoronoiFace c)=(voronoiFaces c).card := Fintype.card_coe _
  have hE : Fintype.card (Edge c)=(voronoiEdges c).card := Fintype.card_coe _
  rw [hF,hE,Fintype.card_fin]
  omega

/-- Every even original edge chain has one and only one filling by the
original actual faces.  All geometric prerequisites are proved above from
the normalized cover itself. -/
theorem existsUnique_actual_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (cycle : Edge c → ZMod 2)
    (hcycle : (FiniteComplex.FiniteCycleFilling.incidence Edge.src Edge.dst).mulVecLin cycle=0) :
    ∃! coeff : VoronoiFace c → ZMod 2,
      (∑ f, coeff f • faceBoundary f)=cycle := by
  obtain ⟨i,hi⟩ := h.covering.2 (0,0) (by norm_num [inUnitDisk,sqDist])
  let : NeZero n := ⟨by have hn:=i.isLt; omega⟩
  let : Nonempty (Fin n) := ⟨i⟩
  exact FiniteComplex.FiniteCycleFilling.existsUnique_cycle_filling Edge.src Edge.dst Edge.src_ne_dst
    (actual_label_connected h) faceBoundary (faceBoundary_linearIndependent h)
    (faceBoundary_closed h) (actual_euler_card h) cycle hcycle


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
