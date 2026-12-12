module

public import DiskCovering.N19.Lower.Classification.InnerTopology
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling

@[expose] public section

/-! Euler and the exact number of original III faces.  The edge type is
the union of the three real edges of the actual III faces.  Every cycle on
that subcomplex fills there by the public Voronoi filling theorem; the
spanning extracted circle proves connectivity. -/

namespace DiskCovering.N19.Lower.Classification.InnerEuler
open Geometry.Basic (length)

open DiskCovering.N19.Lower.Classification.Model Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.CentralPatch.CentralPatchBoundary
open Geometry.CentralPatch.CentralPatchIncidence Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteCycleFilling
open scoped Classical BigOperators
noncomputable section

def faceSet {ρ : ℝ} (raw : RawCircle ρ) : Finset (VoronoiFace raw.sites) :=
  faces raw.sites (interiorSites raw.sites)

def edgeSet {ρ : ℝ} (raw : RawCircle ρ) : Finset (Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) :=
  Finset.univ.filter (fun e => ∃ f ∈ faceSet raw, touch f e)

def boundarySet {ρ : ℝ} (raw : RawCircle ρ) : Finset (Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) :=
  Finset.univ.image (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw))

theorem edge_vertices {ρ : ℝ} (raw : RawCircle ρ)
    {e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites} (he : e ∈ edgeSet raw) :
    e.val ⊆ interiorSites raw.sites := by
  obtain ⟨f, hf, hfe⟩ := (Finset.mem_filter.mp he).2
  exact hfe.trans (Finset.mem_filter.mp hf).2

theorem boundary_subset {ρ : ℝ} (raw : RawCircle ρ) : boundarySet raw ⊆ edgeSet raw := by
  intro e he
  obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨f, hf, hfe⟩ := rim_inside_face ((DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).edge_mem j)
  obtain ⟨_, _, hx, hy, _, _⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f hfe
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, ?_⟩
  simpa [touch, Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge, edgeOfAdjacent,
    Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx hy

theorem boundary_card {ρ : ℝ} (raw : RawCircle ρ) : (boundarySet raw).card = raw.k := by
  rw [boundarySet, Finset.card_image_of_injective _
    (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge_injective (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw))]
  change (Finset.univ : Finset (Fin raw.k)).card = raw.k
  simp only [Finset.card_univ, Fintype.card_fin]

private theorem boundary_edgeOfAdjacent {ρ : ℝ} (raw : RawCircle ρ)
    {a b : Fin (raw.B + raw.I)} (hab : VoronoiAdjacent raw.sites a b)
    (he : (a, b) ∈ (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).edges) :
    edgeOfAdjacent hab ∈ boundarySet raw := by
  obtain ⟨j, _hj, hj⟩ := Finset.mem_image.mp he
  have ha : (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).vertex j = a := congrArg Prod.fst hj
  have hb : (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).vertex
      (finRotate (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).length j) = b := congrArg Prod.snd hj
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  change ({(DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).vertex j,
    (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).vertex (finRotate (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).length j)} : Finset _) = {a, b}
  rw [ha, hb]

theorem boundary_iff {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) :
    e ∈ boundarySet raw ↔
      (e.src, e.dst) ∈ rim raw.sites (interiorSites raw.sites) ∨
      (e.dst, e.src) ∈ rim raw.sites (interiorSites raw.sites) := by
  have heid : edgeOfAdjacent e.adjacent = e := Subtype.ext e.val_eq.symm
  constructor
  · intro he
    obtain ⟨j, _hj, hj⟩ := Finset.mem_image.mp he
    have hj' : Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw) j =
        edgeOfAdjacent e.adjacent := hj.trans heid.symm
    rcases edge_eq_or_swap
      (rim_endpoints (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) ((DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).edge_mem j)).2.2
      e.adjacent hj' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl (by simpa only [ha, hb] using (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).edge_mem j)
    · exact Or.inr (by simpa only [ha, hb] using (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).edge_mem j)
  · intro he
    rw [DiskCovering.N19.Lower.Classification.InnerTopology.rim_complete raw hall] at he
    rcases he with he | he
    · exact heid ▸ boundary_edgeOfAdjacent raw e.adjacent he
    · have hadj : VoronoiAdjacent raw.sites e.dst e.src :=
        SimpleGraph.Adj.symm (G := Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph raw.sites) e.adjacent
      have hs : edgeOfAdjacent hadj = e := by
        apply Subtype.ext
        change ({e.dst, e.src} : Finset _) = e.val
        rw [e.val_eq, Finset.pair_comm]
      exact hs ▸ boundary_edgeOfAdjacent raw hadj he

private theorem label_eq_of_edge {ρ : ℝ} (raw : RawCircle ρ)
    (x : {i : Fin (raw.B + raw.I) // i ∈ interiorSites raw.sites} → ZMod 2)
    (hends : ∀ e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites, e ∈ edgeSet raw →
      e.src ∈ interiorSites raw.sites ∧ e.dst ∈ interiorSites raw.sites)
    (hx : ∀ e : {e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites // e ∈ edgeSet raw},
      x (restrictedSrc Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
        (fun i => i ∈ interiorSites raw.sites) (fun e => e ∈ edgeSet raw) hends e) =
      x (restrictedDst Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
        (fun i => i ∈ interiorSites raw.sites) (fun e => e ∈ edgeSet raw) hends e))
    (e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) (he : e ∈ edgeSet raw)
    (a b : Fin (raw.B + raw.I)) (ha : a ∈ e.val) (hb : b ∈ e.val) :
    x ⟨a, edge_vertices raw he ha⟩ = x ⟨b, edge_vertices raw he hb⟩ := by
  have hh := hx ⟨e, he⟩
  change x ⟨e.src, _⟩ = x ⟨e.dst, _⟩ at hh
  rcases (e.mem_iff a).mp ha with rfl | rfl <;>
    rcases (e.mem_iff b).mp hb with rfl | rfl
  · rfl
  · exact hh
  · exact hh.symm
  · rfl

theorem euler {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    (faceSet raw).card + raw.k = (edgeSet raw).card + 1 := by
  let pv := fun i : Fin (raw.B + raw.I) => i ∈ interiorSites raw.sites
  let pe := fun e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites => e ∈ edgeSet raw
  let pf := fun f : VoronoiFace raw.sites => f.val ⊆ interiorSites raw.sites
  let hends : ∀ e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites, pe e → pv e.src ∧ pv e.dst :=
    fun e he => ⟨edge_vertices raw he (e.labels_mem 0), edge_vertices raw he (e.labels_mem 1)⟩
  let j0 : Fin raw.k := ⟨0, by have := raw.cycle_min; omega⟩
  let : Nonempty {i : Fin (raw.B + raw.I) // pv i} :=
    ⟨⟨raw.cycleSiteIndex j0, DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw j0⟩⟩
  have hconn : LabelConnected
      (restrictedSrc Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst pv pe hends)
      (restrictedDst Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst pv pe hends) := by
    intro x hx u v
    let y : Fin raw.k → ZMod 2 := fun j =>
      x ⟨raw.cycleSiteIndex j, DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw j⟩
    have hstep (j : Fin raw.k) : y j = y (finRotate raw.k j) := by
      let e := Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw) j
      have he : e ∈ edgeSet raw := boundary_subset raw
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      exact label_eq_of_edge raw x hends hx e he
        (raw.cycleSiteIndex j) (raw.cycleSiteIndex (finRotate raw.k j))
        (by
          change raw.cycleSiteIndex j ∈
            ({raw.cycleSiteIndex j, raw.cycleSiteIndex (finRotate raw.k j)} : Finset _)
          exact Finset.mem_insert_self _ _)
        (by
          change raw.cycleSiteIndex (finRotate raw.k j) ∈
            ({raw.cycleSiteIndex j, raw.cycleSiteIndex (finRotate raw.k j)} : Finset _)
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hconst : ∀ t (ht : t < raw.k), y ⟨t, ht⟩ = y j0 := by
      intro t
      induction t with
      | zero => intro ht; rfl
      | succ t ih =>
        intro ht
        have ht' : t < raw.k := by omega
        have hrot : finRotate raw.k (⟨t, ht'⟩ : Fin raw.k) = ⟨t + 1, ht⟩ := by
          apply Fin.ext
          rw [finRotate_val, Nat.mod_eq_of_lt ht]
        have hh : y ⟨t, ht'⟩ = y ⟨t + 1, ht⟩ := by
          simpa only [hrot] using hstep ⟨t, ht'⟩
        exact hh.symm.trans (ih ht')
    obtain ⟨iu, hiu⟩ := DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_surjective raw hall u.val u.property
    obtain ⟨iv, hiv⟩ := DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_surjective raw hall v.val v.property
    have hu : y iu = x u := congrArg x (Subtype.ext hiu)
    have hv : y iv = x v := congrArg x (Subtype.ext hiv)
    exact hu.symm.trans ((hconst iu.val iu.isLt).trans ((hconst iv.val iv.isLt).symm.trans hv))
  have hface : ∀ f : VoronoiFace raw.sites, pf f →
      ∀ e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites, ¬ pe e → faceBoundary f e = 0 := by
    intro f hf e he
    have ht : ¬ touch f e := by
      intro hfe
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hfe⟩)
    simp only [faceBoundary, ite_eq_right ht]
  have hfill : ∀ z : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites → ZMod 2,
      (incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin z = 0 →
      (∀ e, ¬ pe e → z e = 0) →
      ∃ a : VoronoiFace raw.sites → ZMod 2,
        (∑ f, a f • faceBoundary f) = z ∧ ∀ f, ¬ pf f → a f = 0 := by
    intro z hz hs
    apply exists_patch_filling (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) (interiorSites raw.sites)
      Finset.Subset.rfl Finset.sdiff_subset z hz
    intro e he
    exact hs e (fun hep => he (edge_vertices raw hep))
  have hEuler := restricted_euler
    Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
    Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src_ne_dst faceBoundary
    (faceBoundary_linearIndependent (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw))
    (faceBoundary_closed (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw)) pv pe pf hends hface hconn hfill
  have hV : Fintype.card {i : Fin (raw.B + raw.I) // pv i} = raw.k := by
    let f : Fin raw.k → {i : Fin (raw.B + raw.I) // pv i} := fun j =>
      ⟨raw.cycleSiteIndex j, DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw j⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro i j hij
        exact DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_injective raw (congrArg Subtype.val hij)
      · intro i
        obtain ⟨j, hj⟩ := DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_surjective raw hall i.val i.property
        exact ⟨j, Subtype.ext hj⟩
    simpa only [Fintype.card_fin] using (Fintype.card_of_bijective hbij).symm
  have hEuler' : (faceSet raw).card + (interiorSites raw.sites).card =
      (edgeSet raw).card + 1 := by
    simpa [pv, pe, pf, faceSet, faces, edgeSet, Fintype.card_subtype] using hEuler
  have hV' : (interiorSites raw.sites).card = raw.k := by
    simpa [pv, Fintype.card_subtype] using hV
  rw [hV'] at hEuler'
  exact hEuler'

def incidenceCount {ρ : ℝ} (raw : RawCircle ρ)
    (e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) : ℕ :=
  ((faceSet raw).filter (fun f => touch f e)).card

theorem incidence_pair {ρ : ℝ} (raw : RawCircle ρ)
    (e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) :
    incidenceCount raw e =
      (pairFaces raw.sites (interiorSites raw.sites) e.src e.dst).card := by
  unfold incidenceCount faceSet pairFaces
  congr 1
  ext f
  simp only [Finset.mem_filter, touch_iff]

theorem incidence_balance {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge raw.sites) (he : e ∈ edgeSet raw) :
    incidenceCount raw e + (if e ∈ boundarySet raw then 1 else 0) = 2 := by
  have hpos : 0 < incidenceCount raw e := by
    obtain ⟨f, hf, hft⟩ := (Finset.mem_filter.mp he).2
    exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hft⟩⟩
  have hmax : incidenceCount raw e ≤ 2 := by
    rw [incidence_pair]
    exact pair_card_le_two (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) (interiorSites raw.sites) e.src_ne_dst
  by_cases hb : e ∈ boundarySet raw
  · have hone : incidenceCount raw e = 1 := by
      rw [incidence_pair]
      exact (pair_card_one_iff_rim (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) e.src_ne_dst).mpr
        ((boundary_iff raw hall e).mp hb)
    simp only [hone, ite_eq_left hb]
  · have hne : incidenceCount raw e ≠ 1 := by
      intro hone
      apply hb
      apply (boundary_iff raw hall e).mpr
      exact (pair_card_one_iff_rim (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) e.src_ne_dst).mp
        (by simpa only [incidence_pair] using hone)
    rw [ite_eq_right hb]
    omega

theorem incidence_sum {ρ : ℝ} (raw : RawCircle ρ) :
    (∑ e ∈ edgeSet raw, incidenceCount raw e) = 3 * (faceSet raw).card := by
  have hface (f : VoronoiFace raw.sites) (hf : f ∈ faceSet raw) :
      ((edgeSet raw).filter (fun e => touch f e)).card = 3 := by
    have heq : (edgeSet raw).filter (fun e => touch f e) =
        Finset.univ.image (faceEdge (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro he
        exact (touch_iff_faceEdge (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f e).mp he.2
      · intro he
        have ht := (touch_iff_faceEdge (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f e).mpr he
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, ht⟩, ht⟩
    rw [heq, Finset.card_image_of_injective _
      (faceEdge_injective (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f)]
    simp only [Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ e ∈ edgeSet raw, ∑ f ∈ faceSet raw, (if touch f e then 1 else 0 : ℕ) := by
      simp [Finset.sum_boole, incidenceCount]
    _ = ∑ f ∈ faceSet raw, ∑ e ∈ edgeSet raw, (if touch f e then 1 else 0 : ℕ) := by
      rw [Finset.sum_comm]
    _ = ∑ f ∈ faceSet raw, 3 := by
      apply Finset.sum_congr rfl
      intro f hf
      simpa [Finset.sum_boole] using hface f hf
    _ = _ := by simp only [Finset.sum_const, smul_eq_mul]; omega

theorem incidence_euler_balance {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    3 * (faceSet raw).card + raw.k = 2 * (edgeSet raw).card := by
  have hsum := Finset.sum_congr rfl (fun e (he : e ∈ edgeSet raw) =>
    incidence_balance raw hall e he)
  rw [Finset.sum_add_distrib, incidence_sum] at hsum
  have hb : (∑ e ∈ edgeSet raw, if e ∈ boundarySet raw then 1 else 0 : ℕ) = raw.k := by
    rw [Finset.sum_boole]
    have hf : (edgeSet raw).filter (fun e => e ∈ boundarySet raw) = boundarySet raw := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun he => ⟨boundary_subset raw he, he⟩⟩
    rw [hf, boundary_card]
    simp
  rw [hb] at hsum
  simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hsum

theorem inner_face_count {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    (innerFaces raw.faces).card = raw.k - 2 := by
  have hEuler := euler raw hall
  have hInc := incidence_euler_balance raw hall
  have hc : (faceSet raw).card = raw.k - 2 := by omega
  rw [DiskCovering.N19.Lower.Classification.RawGeometry.faces_eq raw,
    DiskCovering.N19.Lower.Classification.FaceTable.innerFaces_image (DiskCovering.N19.Lower.Classification.RawGeometry.interior_iff raw),
    Finset.card_image_of_injective _ DiskCovering.N19.Lower.Classification.FaceTable.triple_injective]
  exact hc

end
end DiskCovering.N19.Lower.Classification.InnerEuler
