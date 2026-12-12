module

public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Classification.ShellArcData
public import DiskCovering.Exact.Certificate.TwoDeepGraph

@[expose] public section

/-! Fill one original shell arc closed by one original chord with F₂
coefficients of the same original block faces. Restricted actual links
propagate its coefficients. No Jordan region, noncrossing shell grammar,
annular order, or absence of attachments is supplied as a hypothesis. -/
namespace DiskCovering.N27.Lower.Classification.ShellChordFilling
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralPatchLink
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

abbrev Index {R₀ : ℝ} {C₀ : ActualCompetitor R₀}
    (D₀ : Data C₀.centers C₀.block) := Fin D₀.size

theorem shell_size_le_twelve : D.size ≤ 12 := by
  have hb := C.actual_four_part_budget
  have ho := C.owners_range.1
  have hd := C.blockDeep_pos
  have hs : D.size = C.interfaceShell.card := D.size_eq_shell_card
  omega

theorem shell_mem_block (i : Index D) : D.vertex i ∈ C.block :=
  (Finset.mem_inter.mp (D.vertex_mem i)).1

theorem boundary_adjacent (i : Index D) :
    VoronoiAdjacent C.centers (D.vertex i) (D.vertex (finRotate D.size i)) := by
  have h := DiskCovering.N27.Lower.Classification.CentralBlockLabels.shell_next_mem_neighbors C D i
  simpa only [DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell] using
    (DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors C D).mp h

theorem boundary_mem_rim (i : Index D) :
    (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim C.centers C.block := by
  rw [D.rim_complete]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def boundaryEdge (i : Index D) : Edge C.centers := edgeOfAdjacent (boundary_adjacent C D i)

def site {R₀ : ℝ} {C₀ : ActualCompetitor R₀}
    (D₀ : Data C₀.centers C₀.block) (start : Index D₀) (j : ℕ) : Fin C₀.siteCount :=
  D₀.vertex (DiskCovering.N27.Lower.Classification.ShellArcData.point start j)

theorem site_mem_block (start : Index D) (j : ℕ) : site D start j ∈ C.block :=
  shell_mem_block C D _

theorem step_adjacent (start : Index D) (j : ℕ) :
    VoronoiAdjacent C.centers (site D start j) (site D start (j+1)) := by
  simpa only [site, DiskCovering.N27.Lower.Classification.ShellArcData.point_succ] using
    boundary_adjacent C D (DiskCovering.N27.Lower.Classification.ShellArcData.point start j)

def stepEdge (start : Index D) (j : ℕ) : Edge C.centers :=
  edgeOfAdjacent (step_adjacent C D start j)

theorem stepEdge_eq (start : Index D) (j : ℕ) :
    stepEdge C D start j = boundaryEdge C D (DiskCovering.N27.Lower.Classification.ShellArcData.point start j) := by
  apply Subtype.ext
  simp only [stepEdge, boundaryEdge, edgeOfAdjacent, site, DiskCovering.N27.Lower.Classification.ShellArcData.point_succ]

/-- A real patch filling; its support condition is proved by the existing
no-leak theorem, not imposed as an unproved planar-region field. -/
structure Filling (chain : Edge C.centers → ZMod 2) where
  coeff : C.Face → ZMod 2
  boundary : (∑ f, coeff f • faceBoundary f) = chain
  outside_zero : ∀ f : C.Face, ¬f.val ⊆ C.block → coeff f = 0

def Filling.of_chain (hdeep : deepSites C.centers ⊆ C.block)
    (chain : Edge C.centers → ZMod 2)
    (hcycle : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin chain = 0)
    (hsupport : ∀ e : Edge C.centers, ¬e.val ⊆ C.block → chain e = 0) :
    Filling C chain := by
  let h := exists_patch_filling C.prepared.normalizedCover C.block
    C.block_subset_nonowners hdeep chain hcycle hsupport
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

namespace Filling
variable {chain : Edge C.centers → ZMod 2} (F : Filling C chain)

theorem edge_equation (e : Edge C.centers) : edgeCoefficient F.coeff e = chain e :=
  edgeCoefficient_of_filling F.coeff chain F.boundary e

theorem coeff_eq_of_shared_zero_edge (e : Edge C.centers) (he : chain e = 0)
    (f g : C.Face) (hf : touch f e) (hg : touch g e) : F.coeff f = F.coeff g := by
  by_cases hfg : f = g
  · exact congrArg F.coeff hfg
  let T : Finset C.Face := Finset.univ.filter (fun f => touch f e)
  have hsub : ({f,g} : Finset C.Face) ⊆ T := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    · have hkg := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
  have hT : T = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hc : T.card ≤ 2 := touching_faces_card_le_two C.prepared.normalizedCover e
    simpa only [Finset.card_pair hfg] using hc
  have hz := (F.edge_equation (C := C) e).trans he
  rw [edgeCoefficient_eq_filter, show Finset.univ.filter (fun f => touch f e) = T from rfl,
    hT, Finset.sum_pair hfg] at hz
  have hh : F.coeff f = -F.coeff g := eq_neg_of_add_eq_zero_left hz
  simpa only [ZMod.neg_eq_self_mod_two] using hh

theorem coeff_eq_block_shared_pair (v a : Fin C.siteCount) (hva : v ≠ a)
    (hz : ∀ h : VoronoiAdjacent C.centers v a,
      ¬((v,a) ∈ rim C.centers C.block ∨ (a,v) ∈ rim C.centers C.block) →
      chain (edgeOfAdjacent h) = 0)
    (f g : C.Face) (hfB : f.val ⊆ C.block) (hgB : g.val ⊆ C.block)
    (hvf : v ∈ f.val) (haf : a ∈ f.val) (hvg : v ∈ g.val) (hag : a ∈ g.val) :
    F.coeff f = F.coeff g := by
  by_cases hfg : f = g
  · exact congrArg F.coeff hfg
  have hnot : ¬((v,a) ∈ rim C.centers C.block ∨ (a,v) ∈ rim C.centers C.block) := by
    intro hr
    have hc : (pairFaces C.centers C.block v a).card = 1 :=
      (pair_card_one_iff_rim C.prepared.normalizedCover hva).mpr hr
    have hle : (pairFaces C.centers C.block v a).card ≤ 1 := hc.le
    exact hfg (Finset.card_le_one.mp hle f (mem_pairFaces.mpr ⟨hfB,hvf,haf⟩)
      g (mem_pairFaces.mpr ⟨hgB,hvg,hag⟩))
  let hadj : VoronoiAdjacent C.centers v a :=
    ⟨hva, f.witness, f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hvf,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ haf⟩
  apply F.coeff_eq_of_shared_zero_edge (C := C) (edgeOfAdjacent hadj) (hz hadj hnot) f g
  · simp [touch, edgeOfAdjacent, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, hvf, haf]
  · simp [touch, edgeOfAdjacent, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, hvg, hag]

/-- Zero on every non-rim edge at v makes the complete original block
face fan constant. Connectivity is supplied by the actual restricted link. -/
theorem coeff_constant_block_vertex (hdeep : deepSites C.centers ⊆ C.block)
    (v : Fin C.siteCount) (hv : v ∈ C.block)
    (hz : ∀ (a : Fin C.siteCount) (h : VoronoiAdjacent C.centers v a),
      ¬((v,a) ∈ rim C.centers C.block ∨ (a,v) ∈ rim C.centers C.block) →
      chain (edgeOfAdjacent h) = 0)
    (f g : C.Face) (hfB : f.val ⊆ C.block) (hgB : g.val ⊆ C.block)
    (hvf : v ∈ f.val) (hvg : v ∈ g.val) : F.coeff f = F.coeff g := by
  let value : Fin C.siteCount → ZMod 2 := fun a =>
    if h : ∃ q : C.Face, q.val ⊆ C.block ∧ v ∈ q.val ∧ a ∈ q.val then
      F.coeff h.choose else 0
  have hvalue (a : Fin C.siteCount) (q : C.Face) (hva : v ≠ a)
      (hqB : q.val ⊆ C.block) (hvq : v ∈ q.val) (haq : a ∈ q.val) :
      value a = F.coeff q := by
    have hex : ∃ q : C.Face, q.val ⊆ C.block ∧ v ∈ q.val ∧ a ∈ q.val :=
      ⟨q,hqB,hvq,haq⟩
    simp only [value, dite_eq_left hex]
    exact F.coeff_eq_block_shared_pair (C := C) v a hva (hz a) hex.choose q
      hex.choose_spec.1 hqB hex.choose_spec.2.1 hex.choose_spec.2.2 hvq haq
  have hstep {a b : Fin C.siteCount} (hab : (link C.centers C.block v).Adj a b) :
      value a = value b := by
    obtain ⟨_,hav,hbv,q,hvq,haq,hbq,hqB⟩ := hab
    exact (hvalue a q hav.symm hqB hvq haq).trans
      (hvalue b q hbv.symm hqB hvq hbq).symm
  have hconstant {a b : Fin C.siteCount} (hr : (link C.centers C.block v).Reachable a b) :
      value a = value b := by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | cons hedge p ih => exact (hstep hedge).trans ih
  obtain ⟨a,haf,hav,_⟩ := face_exists_third_label f v v
  obtain ⟨b,hbg,hbv,_⟩ := face_exists_third_label g v v
  have hva : VoronoiAdjacent C.centers v a :=
    ⟨hav.symm,f.witness,f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hvf,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ haf⟩
  have hvb : VoronoiAdjacent C.centers v b :=
    ⟨hbv.symm,g.witness,g.witness_mem C.prepared.normalizedCover.no_three_collinear _ hvg,
      g.witness_mem C.prepared.normalizedCover.no_three_collinear _ hbg⟩
  have hr := original_link_reachable C.prepared.normalizedCover C.root
    (Finset.mem_sdiff.mp C.originLabel_deep).2 hdeep hv (hfB haf) (hgB hbg) hva hvb
  exact (hvalue a f hav.symm hfB hvf haf).symm.trans
    ((hconstant hr).trans (hvalue b g hbv.symm hgB hvg hbg))

theorem coeff_on_boundary_edge (i : Index D) :
    F.coeff (D.insideFace i) = chain (boundaryEdge C D i) := by
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (D.insideFace i) (D.inside_edge i)
  have he := rim_edge_coefficient C.prepared.normalizedCover C.block F.coeff F.outside_zero
    (boundary_adjacent C D i) (boundary_mem_rim C D i) (D.insideFace i)
    (mem_pairFaces.mpr ⟨D.inside_subset i,ha,hb⟩)
  exact he.symm.trans (F.edge_equation (C := C) (boundaryEdge C D i))

end Filling

def pathChain (start : Index D) : ℕ → Edge C.centers → ZMod 2
  | 0 => 0
  | length+1 => pathChain start length + atom (stepEdge C D start length)

theorem path_boundary (start : Index D) (length : ℕ) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (pathChain C D start length) =
      endpoint (site D start 0) + endpoint (site D start length) := by
  induction length with
  | zero =>
    funext v
    simp [pathChain]
  | succ length ih =>
    change (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
      (pathChain C D start length + atom (stepEdge C D start length)) = _
    rw [map_add, ih, show stepEdge C D start length =
      edgeOfAdjacent (step_adjacent C D start length) from rfl, incidence_atom]
    funext v
    change (endpoint (site D start 0) v + endpoint (site D start length) v) +
      (endpoint (site D start length) v + endpoint (site D start (length+1)) v) = _
    calc
      _ = endpoint (site D start 0) v +
          (endpoint (site D start length) v + endpoint (site D start length) v) +
          endpoint (site D start (length+1)) v := by ring
      _ = _ := by simp only [zmodTwo_add_self,add_zero,Pi.add_apply]

private theorem atom_zero_of_avoids (e d : Edge C.centers) (v : Fin C.siteCount)
    (hve : v ∉ e.val) (hvd : v ∈ d.val) : atom e d = 0 := by
  have hne : d ≠ e := by
    intro he
    exact hve (he ▸ hvd)
  simp [atom,hne]

theorem path_zero_of_avoids (start : Index D) (length : ℕ)
    (e : Edge C.centers) (v : Fin C.siteCount)
    (havoid : ∀ j ≤ length, v ≠ site D start j) (hve : v ∈ e.val) :
    pathChain C D start length e = 0 := by
  revert havoid
  induction length with
  | zero => intro havoid; rfl
  | succ length ih =>
    intro havoid
    have hz := ih (fun j hj => havoid j (by omega))
    have hvout : v ∉ (stepEdge C D start length).val := by
      change v ∉ ({site D start length,site D start (length+1)} : Finset _)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨havoid length (by omega),havoid (length+1) (by omega)⟩
    change pathChain C D start length e + atom (stepEdge C D start length) e = 0
    rw [hz,atom_zero_of_avoids C _ e v hvout hve,add_zero]

def closedChain (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length)) :
    Edge C.centers → ZMod 2 :=
  pathChain C D start length + atom (edgeOfAdjacent chord)

theorem closedChain_closed (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length)) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
      (closedChain C D start length chord) = 0 := by
  rw [closedChain,map_add,path_boundary,incidence_atom]
  funext v
  change (endpoint (site D start 0) v + endpoint (site D start length) v) +
    (endpoint (site D start 0) v + endpoint (site D start length) v) = 0
  exact zmodTwo_add_self _

theorem closedChain_zero_of_avoids (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length))
    (e : Edge C.centers) (v : Fin C.siteCount)
    (havoid : ∀ j ≤ length, v ≠ site D start j) (hve : v ∈ e.val) :
    closedChain C D start length chord e = 0 := by
  have hvout : v ∉ (edgeOfAdjacent chord).val := by
    simp only [edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨havoid 0 (by omega),havoid length le_rfl⟩
  change pathChain C D start length e + atom (edgeOfAdjacent chord) e = 0
  rw [path_zero_of_avoids C D start length e v havoid hve,
    atom_zero_of_avoids C _ e v hvout hve,add_zero]

theorem closedChain_support (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length))
    (e : Edge C.centers) (he : ¬e.val ⊆ C.block) :
    closedChain C D start length chord e = 0 := by
  obtain ⟨v,hve,hvB⟩ : ∃ v ∈ e.val, v ∉ C.block := by
    by_contra! hn
    exact he hn
  apply closedChain_zero_of_avoids C D start length chord e v _ hve
  intro j hj hv
  exact hvB (by simpa only [hv] using site_mem_block C D start j)

def filling (hdeep : deepSites C.centers ⊆ C.block) (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length)) :
    Filling C (closedChain C D start length chord) :=
  Filling.of_chain C hdeep (closedChain C D start length chord)
    (closedChain_closed C D start length chord) (closedChain_support C D start length chord)

theorem path_zero_nonboundary (start : Index D) (length : ℕ) (e : Edge C.centers)
    (hne : ∀ i : Index D, e ≠ boundaryEdge C D i) : pathChain C D start length e = 0 := by
  induction length with
  | zero => rfl
  | succ length ih =>
    have hstep : e ≠ stepEdge C D start length := by
      rw [stepEdge_eq]
      exact hne _
    change pathChain C D start length e + atom (stepEdge C D start length) e = 0
    rw [ih]
    simp only [atom,hstep,ite_false,add_zero]

theorem not_boundary_of_not_rim {v a : Fin C.siteCount}
    (hva : VoronoiAdjacent C.centers v a)
    (hn : ¬((v,a) ∈ rim C.centers C.block ∨ (a,v) ∈ rim C.centers C.block)) :
    ∀ i : Index D, edgeOfAdjacent hva ≠ boundaryEdge C D i := by
  intro i he
  rcases edge_eq_or_swap hva (boundary_adjacent C D i) he with ⟨hv,ha⟩ | ⟨hv,ha⟩
  · exact hn (Or.inl (by simpa only [hv,ha] using boundary_mem_rim C D i))
  · exact hn (Or.inr (by simpa only [hv,ha] using boundary_mem_rim C D i))

theorem closed_zero_at_nonendpoint (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length))
    (e : Edge C.centers) (v : Fin C.siteCount)
    (hv0 : v ≠ site D start 0) (hvl : v ≠ site D start length) (hve : v ∈ e.val)
    (hne : ∀ i : Index D, e ≠ boundaryEdge C D i) :
    closedChain C D start length chord e = 0 := by
  have hvout : v ∉ (edgeOfAdjacent chord).val := by
    simp only [edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hv0,hvl⟩
  change pathChain C D start length e + atom (edgeOfAdjacent chord) e = 0
  rw [path_zero_nonboundary C D start length e hne,
    atom_zero_of_avoids C _ e v hvout hve,add_zero]

theorem pair_indicator_eval (a b u v : Index D)
    (hadj : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b)) (e : Edge C.centers)
    (he : e.val = {D.vertex u,D.vertex v}) :
    atom (edgeOfAdjacent hadj) e = if DiskCovering.N27.Lower.Classification.ShellArcData.pairEq a b u v then 1 else 0 := by
  have hiff : e = edgeOfAdjacent hadj ↔ DiskCovering.N27.Lower.Classification.ShellArcData.pairEq a b u v := by
    constructor
    · intro hh
      have hp : ({D.vertex a,D.vertex b} : Finset _) = {D.vertex u,D.vertex v} := by
        change (edgeOfAdjacent hadj).val = _
        rw [←hh]
        exact he
      have ha : a=u ∨ a=v := by
        have hm : D.vertex a ∈ ({D.vertex u,D.vertex v} : Finset _) := by rw [←hp]; simp
        simpa only [Finset.mem_insert,Finset.mem_singleton,D.vertex.injective.eq_iff] using hm
      have hb : b=u ∨ b=v := by
        have hm : D.vertex b ∈ ({D.vertex u,D.vertex v} : Finset _) := by rw [←hp]; simp
        simpa only [Finset.mem_insert,Finset.mem_singleton,D.vertex.injective.eq_iff] using hm
      have hab : a ≠ b := fun h => hadj.1 (congrArg D.vertex h)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact False.elim (hab (ha.trans hb.symm))
      · exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ⟨ha,hb⟩
      · exact False.elim (hab (ha.trans hb.symm))
    · intro hh
      apply Subtype.ext
      change e.val = {D.vertex a,D.vertex b}
      rw [he]
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Finset.pair_comm]
  simp only [atom,hiff]

theorem path_eval (start u v : Index D) (length : ℕ) (e : Edge C.centers)
    (he : e.val = {D.vertex u,D.vertex v}) :
    pathChain C D start length e = DiskCovering.N27.Lower.Classification.ShellArcData.pathCoefficient start u v length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    change pathChain C D start length e + atom (stepEdge C D start length) e =
      DiskCovering.N27.Lower.Classification.ShellArcData.pathCoefficient start u v length +
        if DiskCovering.N27.Lower.Classification.ShellArcData.pairEq (DiskCovering.N27.Lower.Classification.ShellArcData.point start length)
          (DiskCovering.N27.Lower.Classification.ShellArcData.point start (length+1)) u v then 1 else 0
    rw [ih]
    congr 1
    exact pair_indicator_eval C D _ _ u v (step_adjacent C D start length) e he

theorem closed_eval (start : Index D) (length : ℕ)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length))
    (u v : Index D) (e : Edge C.centers) (he : e.val = {D.vertex u,D.vertex v}) :
    closedChain C D start length chord e = DiskCovering.N27.Lower.Classification.ShellArcData.coefficient start length u v := by
  change pathChain C D start length e + atom (edgeOfAdjacent chord) e = _
  rw [path_eval C D start u v length e he]
  unfold DiskCovering.N27.Lower.Classification.ShellArcData.coefficient
  congr 1
  exact pair_indicator_eval C D start (DiskCovering.N27.Lower.Classification.ShellArcData.point start length) u v chord e he

/-- Every original block face incident to a strict arc vertex has the
same coefficient: one on the chosen arc, zero on its complement. -/
theorem shell_face_coefficient (hdeep : deepSites C.centers ⊆ C.block)
    (start length v : Index D)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length.val))
    (hv0 : v ≠ start) (hvl : v ≠ DiskCovering.N27.Lower.Classification.ShellArcData.point start length.val)
    (f : C.Face) (hfB : f.val ⊆ C.block) (hvf : D.vertex v ∈ f.val) :
    (filling C D hdeep start length.val chord).coeff f =
      if DiskCovering.N27.Lower.Classification.ShellArcData.between start length.val v then 1 else 0 := by
  let F := filling C D hdeep start length.val chord
  obtain ⟨_,_,hvg,_,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (D.insideFace v) (D.inside_edge v)
  have hconstant := F.coeff_constant_block_vertex (C := C) hdeep (D.vertex v) (shell_mem_block C D v)
    (by
      intro a hadj hn
      apply closed_zero_at_nonendpoint C D start length.val chord _ (D.vertex v)
      · intro he
        exact hv0 (D.vertex.injective (by simpa only [site,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero] using he))
      · intro he
        exact hvl (D.vertex.injective he)
      · simp [edgeOfAdjacent]
      · exact not_boundary_of_not_rim C D hadj hn)
    f (D.insideFace v) hfB (D.inside_subset v) hvf hvg
  change F.coeff f = _
  rw [hconstant,F.coeff_on_boundary_edge (C := C) (D := D) v]
  rw [closed_eval C D start length.val chord v (finRotate D.size v) (boundaryEdge C D v) rfl]
  exact DiskCovering.N27.Lower.Classification.ShellArcData.boundary_coefficient (shell_size_le_twelve C D) D.size_ge_three
    start length v hv0 hvl

/-- Two actual shell edges cannot join the two strict sides of a chord. -/
theorem no_interleaving_chord (hdeep : deepSites C.centers ⊆ C.block)
    (start length v w : Index D)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length.val))
    (hv : DiskCovering.N27.Lower.Classification.ShellArcData.between start length.val v)
    (hw : ¬DiskCovering.N27.Lower.Classification.ShellArcData.between start length.val w)
    (hw0 : w ≠ start) (hwl : w ≠ DiskCovering.N27.Lower.Classification.ShellArcData.point start length.val) :
    ¬VoronoiAdjacent C.centers (D.vertex v) (D.vertex w) := by
  intro hadj
  obtain ⟨f,hvf,hwf,hfB⟩ := original_edge_has_face C.prepared.normalizedCover C.root
    (Finset.mem_sdiff.mp C.originLabel_deep).2 hdeep C.block_card_ge_three
    (shell_mem_block C D v) (shell_mem_block C D w) hadj
  have hvends := DiskCovering.N27.Lower.Classification.ShellArcData.between_ne_endpoints (shell_size_le_twelve C D)
    D.size_ge_three start length v hv
  have hone := shell_face_coefficient C D hdeep start length v chord hvends.1 hvends.2 f hfB hvf
  have hzero := shell_face_coefficient C D hdeep start length w chord hw0 hwl f hfB hwf
  rw [ite_eq_left hv] at hone
  rw [ite_eq_right hw] at hzero
  exact one_ne_zero (hone.symm.trans hzero)

/-- The same original deep label cannot have shell neighbors on both
strict sides of an original chord. No assumption on the number of deep sites. -/
theorem no_deep_neighbors_both_sides (hdeep : deepSites C.centers ⊆ C.block)
    (start length v w : Index D)
    (chord : VoronoiAdjacent C.centers (site D start 0) (site D start length.val))
    {x : Fin C.siteCount} (hx : x ∈ C.blockDeep)
    (hv : DiskCovering.N27.Lower.Classification.ShellArcData.between start length.val v)
    (hw : ¬DiskCovering.N27.Lower.Classification.ShellArcData.between start length.val w)
    (hw0 : w ≠ start) (hwl : w ≠ DiskCovering.N27.Lower.Classification.ShellArcData.point start length.val)
    (hxv : VoronoiAdjacent C.centers x (D.vertex v))
    (hxw : VoronoiAdjacent C.centers x (D.vertex w)) : False := by
  let F := filling C D hdeep start length.val chord
  have hxB := (Finset.mem_sdiff.mp hx).1
  have hxNotShell := (Finset.mem_sdiff.mp hx).2
  have havoid (j : ℕ) : x ≠ site D start j := by
    intro he
    apply hxNotShell
    simpa only [he,site] using
      (Finset.mem_inter.mp (D.vertex_mem (DiskCovering.N27.Lower.Classification.ShellArcData.point start j))).2
  obtain ⟨f,hxf,hvf,hfB⟩ := original_edge_has_face C.prepared.normalizedCover C.root
    (Finset.mem_sdiff.mp C.originLabel_deep).2 hdeep C.block_card_ge_three
    hxB (shell_mem_block C D v) hxv
  obtain ⟨g,hxg,hwg,hgB⟩ := original_edge_has_face C.prepared.normalizedCover C.root
    (Finset.mem_sdiff.mp C.originLabel_deep).2 hdeep C.block_card_ge_three
    hxB (shell_mem_block C D w) hxw
  have hconstant := F.coeff_constant_block_vertex (C := C) hdeep x hxB
    (by
      intro a hadj hn
      apply closedChain_zero_of_avoids C D start length.val chord (edgeOfAdjacent hadj) x
      · exact fun j hj => havoid j
      · simp [edgeOfAdjacent]) f g hfB hgB hxf hxg
  have hvends := DiskCovering.N27.Lower.Classification.ShellArcData.between_ne_endpoints (shell_size_le_twelve C D)
    D.size_ge_three start length v hv
  have hone := shell_face_coefficient C D hdeep start length v chord hvends.1 hvends.2 f hfB hvf
  have hzero := shell_face_coefficient C D hdeep start length w chord hw0 hwl g hgB hwg
  rw [ite_eq_left hv] at hone
  rw [ite_eq_right hw] at hzero
  exact one_ne_zero (hone.symm.trans (hconstant.trans hzero))

theorem no_chord_on_opposite_arcs (hdeep : deepSites C.centers ⊆ C.block)
    (a b v w : Index D) (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    (hv : DiskCovering.N27.Lower.Classification.ShellArcData.between a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) v)
    (hw : DiskCovering.N27.Lower.Classification.ShellArcData.between b (DiskCovering.N27.Lower.Classification.ShellArcData.position b a) w) :
    ¬VoronoiAdjacent C.centers (D.vertex v) (D.vertex w) := by
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point a length.val = b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (shell_size_le_twelve C D) D.size_ge_three a b
  have chord : VoronoiAdjacent C.centers (site D a 0) (site D a length.val) := by
    simpa only [site,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,hend] using hab
  have hw' := DiskCovering.N27.Lower.Classification.ShellArcData.between_reverse (shell_size_le_twelve C D) D.size_ge_three a b w hw
  exact no_interleaving_chord C D hdeep a length v w chord hv hw'.2.2 hw'.1
    (by simpa only [hend] using hw'.2.1)

theorem no_deep_neighbors_on_opposite_arcs (hdeep : deepSites C.centers ⊆ C.block)
    (a b v w : Index D) (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    {x : Fin C.siteCount} (hx : x ∈ C.blockDeep)
    (hv : DiskCovering.N27.Lower.Classification.ShellArcData.between a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) v)
    (hw : DiskCovering.N27.Lower.Classification.ShellArcData.between b (DiskCovering.N27.Lower.Classification.ShellArcData.position b a) w)
    (hxv : VoronoiAdjacent C.centers x (D.vertex v))
    (hxw : VoronoiAdjacent C.centers x (D.vertex w)) : False := by
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point a length.val = b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (shell_size_le_twelve C D) D.size_ge_three a b
  have chord : VoronoiAdjacent C.centers (site D a 0) (site D a length.val) := by
    simpa only [site,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,hend] using hab
  have hw' := DiskCovering.N27.Lower.Classification.ShellArcData.between_reverse (shell_size_le_twelve C D) D.size_ge_three a b w hw
  exact no_deep_neighbors_both_sides C D hdeep a length v w chord hx hv hw'.2.2 hw'.1
    (by simpa only [hend] using hw'.2.1) hxv hxw

theorem crossing_opposite_arcs (a b v w : Index D)
    (h : Exact.Certificate.TwoDeepGraph.Crossing a b v w) :
    (DiskCovering.N27.Lower.Classification.ShellArcData.between a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) v ∧
      DiskCovering.N27.Lower.Classification.ShellArcData.between b (DiskCovering.N27.Lower.Classification.ShellArcData.position b a) w) ∨
    (DiskCovering.N27.Lower.Classification.ShellArcData.between b (DiskCovering.N27.Lower.Classification.ShellArcData.position b a) v ∧
      DiskCovering.N27.Lower.Classification.ShellArcData.between a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) w) := by
  simp only [DiskCovering.N27.Lower.Classification.ShellArcData.between_pair_iff (shell_size_le_twelve C D) D.size_ge_three]
  unfold Exact.Certificate.TwoDeepGraph.Crossing at h
  rcases h with h | h | h | h <;> omega

theorem no_crossing_chord (hdeep : deepSites C.centers ⊆ C.block)
    (a b v w : Index D) (h : Exact.Certificate.TwoDeepGraph.Crossing a b v w)
    (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b)) :
    ¬VoronoiAdjacent C.centers (D.vertex v) (D.vertex w) := by
  rcases crossing_opposite_arcs C D a b v w h with ⟨hv,hw⟩ | ⟨hv,hw⟩
  · exact no_chord_on_opposite_arcs C D hdeep a b v w hab hv hw
  · intro hvw
    exact no_chord_on_opposite_arcs C D hdeep a b w v hab hw hv
      (SimpleGraph.Adj.symm (G := siteGraph C.centers) hvw)

theorem no_crossing_deep_neighbors (hdeep : deepSites C.centers ⊆ C.block)
    (a b v w : Index D) (h : Exact.Certificate.TwoDeepGraph.Crossing a b v w)
    (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    {x : Fin C.siteCount} (hx : x ∈ C.blockDeep)
    (hxv : VoronoiAdjacent C.centers x (D.vertex v))
    (hxw : VoronoiAdjacent C.centers x (D.vertex w)) : False := by
  rcases crossing_opposite_arcs C D a b v w h with ⟨hv,hw⟩ | ⟨hv,hw⟩
  · exact no_deep_neighbors_on_opposite_arcs C D hdeep a b v w hab hx hv hw hxv hxw
  · exact no_deep_neighbors_on_opposite_arcs C D hdeep a b w v hab hx hw hv hxw hxv

theorem no_linear_interleaving_chord (hdeep : deepSites C.centers ⊆ C.block)
    (a b v w : Index D) (hav : a.val < v.val) (hvb : v.val < b.val) (hbw : b.val < w.val)
    (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    (hvw : VoronoiAdjacent C.centers (D.vertex v) (D.vertex w)) : False :=
  no_crossing_chord C D hdeep a b v w (Or.inl ⟨hav,hvb,hbw⟩) hab hvw

theorem no_linear_deep_neighbors_both_sides (hdeep : deepSites C.centers ⊆ C.block)
    (a b v w : Index D) (hav : a.val < v.val) (hvb : v.val < b.val) (hbw : b.val < w.val)
    (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    {x : Fin C.siteCount} (hx : x ∈ C.blockDeep)
    (hxv : VoronoiAdjacent C.centers x (D.vertex v))
    (hxw : VoronoiAdjacent C.centers x (D.vertex w)) : False :=
  no_crossing_deep_neighbors C D hdeep a b v w (Or.inl ⟨hav,hvb,hbw⟩) hab hx hxv hxw






end
end DiskCovering.N27.Lower.Classification.ShellChordFilling
