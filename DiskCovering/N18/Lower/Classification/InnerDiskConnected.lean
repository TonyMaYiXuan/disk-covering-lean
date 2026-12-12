module

public import DiskCovering.N18.Lower.Classification.InnerDisk

@[expose] public section

/-! Connectivity of a true finite filling, without Jordan separation.

A component of selected faces disjoint from the prescribed boundary has a
free edge.  Every selected face on that edge is in the same component, so
the edge has nonzero total filling boundary, contradicting its separation
from the boundary component.
-/

namespace DiskCovering.N18.Lower.Classification.InnerDiskChains

open scoped BigOperators Classical
open SimpleGraph
noncomputable section

variable {V E F : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
theorem filling_vertices_reachable
    (vertices : F → Finset V) (anchor : F → V)
    (hanchor : ∀ f, anchor f ∈ vertices f)
    (src : E → V) (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) (G : SimpleGraph V) (root : V)
    (hfree : ∀ s : Finset F, s.Nonempty →
      ∃ e, (s.filter (fun f => incident f e)).card=1)
    (hendpoint : ∀ f e, incident f e → src e ∈ vertices f)
    (hface : ∀ f, coeff f≠0 → ∀ u ∈ vertices f, ∀ v ∈ vertices f,
      G.Reachable u v)
    (hboundary : ∀ e, boundary incident coeff e≠0 → G.Reachable root (src e)) :
    ∀ f, coeff f≠0 → ∀ v ∈ vertices f, G.Reachable root v := by
  intro f hf v hv
  by_contra hnot
  let bad : Finset F := Finset.univ.filter
    (fun g => coeff g≠0 ∧ ¬G.Reachable root (anchor g))
  have hfbad : f ∈ bad := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hf,?_⟩
    intro hreach
    exact hnot (hreach.trans (hface f hf _ (hanchor f) v hv))
  obtain ⟨e,he⟩ := hfree bad ⟨f,hfbad⟩
  obtain ⟨g,hgunique⟩ := Finset.card_eq_one.mp he
  have hgmem : g ∈ bad.filter (fun g => incident g e) := by rw [hgunique]; simp
  have hgbad := (Finset.mem_filter.mp hgmem).1
  have hge := (Finset.mem_filter.mp hgmem).2
  have hgcoeff : coeff g≠0 := (Finset.mem_filter.mp hgbad).2.1
  have hgunreachable : ¬G.Reachable root (anchor g) := (Finset.mem_filter.mp hgbad).2.2
  have all_incident_bad (q : F) (hqcoeff : coeff q≠0) (hqe : incident q e) : q ∈ bad := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hqcoeff,?_⟩
    intro hqreach
    apply hgunreachable
    exact (hqreach.trans (hface q hqcoeff _ (hanchor q) _ (hendpoint q e hqe))).trans
      (hface g hgcoeff _ (hendpoint g e hge) _ (hanchor g))
  have hzero_other (q : F) (hqg : q≠g) :
      (if incident q e then coeff q else 0)=0 := by
    by_cases hqe : incident q e
    · by_cases hqcoeff : coeff q=0
      · simp [hqe,hqcoeff]
      · have hqmem : q ∈ bad.filter (fun q => incident q e) :=
          Finset.mem_filter.mpr ⟨all_incident_bad q hqcoeff hqe,hqe⟩
        rw [hgunique] at hqmem
        exact False.elim (hqg (Finset.mem_singleton.mp hqmem))
    · simp [hqe]
  have hvalue : boundary incident coeff e=coeff g := by
    unfold boundary
    rw [Finset.sum_eq_single g]
    · simp [hge]
    · intro q _ hqg
      exact hzero_other q hqg
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hnonzero : boundary incident coeff e≠0 := by rw [hvalue]; exact hgcoeff
  exact hgunreachable ((hboundary e hnonzero).trans
    (hface g hgcoeff _ (hendpoint g e hge) _ (hanchor g)))

end
end DiskCovering.N18.Lower.Classification.InnerDiskChains

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section

variable {R : ℝ} (P : StrictInput R)

def selectedGraph (coeff : Face P → ZMod 2) : SimpleGraph (Vertex P) where
  Adj u v := u≠v ∧ ∃ f, coeff f≠0 ∧ u∈f.val ∧ v∈f.val
  symm := ⟨by
    rintro u v ⟨hne,f,hf,hu,hv⟩
    exact ⟨hne.symm,f,hf,hv,hu⟩⟩
  loopless := ⟨by intro u hu; exact hu.1 rfl⟩

theorem selected_face_reachable (coeff : Face P → ZMod 2)
    (f : Face P) (hf : coeff f≠0) (u : Vertex P) (hu : u∈f.val)
    (v : Vertex P) (hv : v∈f.val) : (selectedGraph P coeff).Reachable u v := by
  by_cases huv : u=v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ⟨huv,f,hf,hu,hv⟩

theorem selectedGraph_le (coeff : Face P → ZMod 2) : selectedGraph P coeff ≤ graph P := by
  rintro u v ⟨hne,f,_,hu,hv⟩
  exact (triangle P f).adj_of_mem_vertices (graph P) (triangle_valid P f) hne
    (by simpa only [vertices_eq] using hu) (by simpa only [vertices_eq] using hv)

theorem edge_incident_source (f : Face P) (e : Edge P) (he : incident P f e.val) :
    src P e∈f.val := by
  rw [← edge_endpoints P e] at he
  exact ((pair_incident_iff P f _ _).1 he).2.1

theorem free_actual_edge (s : Finset (Face P)) (hs : s.Nonempty) :
    ∃ e : Edge P, (s.filter (fun f => incident P f e.val)).card=1 := by
  obtain ⟨e,he⟩ := free_edge P s hs
  have hp : (s.filter (fun f => incident P f e)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨f,hf⟩ := hp
  exact ⟨⟨e,incident_edge P f e (Finset.mem_filter.mp hf).2⟩,he⟩

/-- Stable actual-disk connectivity API.  It suffices that the nonzero
boundary edges are connected to `root` in the selected skeleton; for a
simple supported circle this is supplied by following that same circle.
-/
theorem filling_skeleton_reachable (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (root : Vertex P)
    (hboundary : ∀ e, c e≠0 → (selectedGraph P coeff).Reachable root (src P e)) :
    ∀ v ∈ fillingVertices (fun f : Face P => f.val) coeff,
      (selectedGraph P coeff).Reachable root v := by
  have hboundary' : ∀ e : Edge P,
      DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary (fun f e => incident P f e.val) coeff e≠0 →
      (selectedGraph P coeff).Reachable root (src P e) := by
    intro e he
    have hvalue : DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary (fun f e => incident P f e.val) coeff e=c e := by
      have h := congrFun hfill e
      simpa only [DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,faceBoundary,mul_ite,mul_one,mul_zero] using h
    exact hboundary e (hvalue ▸ he)
  have hall := filling_vertices_reachable
    (fun f : Face P => f.val) (fun f => f.labels 0) (fun f => f.labels_mem 0)
    (src P) (fun (f : Face P) (e : Edge P) => incident P f e.val)
    coeff (selectedGraph P coeff) root
    (free_actual_edge P) (edge_incident_source P) (selected_face_reachable P coeff) hboundary'
  intro v hv
  obtain ⟨f,hf,hvf⟩ := (mem_fillingVertices _ _ _).1 hv
  exact hall f hf v hvf

end
end DiskCovering.N18.Lower.Classification.ActualDisk
