module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Arc
public import DiskCovering.N25.Lower.Classification.BoundarySupport
public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open scoped BigOperators Classical

noncomputable section
variable {R : ℝ} (C : Prepared25 R)

structure FaceFilling (chain : Edge C.center → ZMod 2) where
  coeff : (VoronoiFace C.center) → ZMod 2
  boundary : (∑ f, coeff f • faceBoundary f) = chain

def FaceFilling.of_cycle (chain : Edge C.center → ZMod 2)
    (hcycle : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin chain = 0) :
    FaceFilling C chain := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  let h := existsUnique_actual_filling C.normalizedCover chain hcycle
  exact ⟨h.choose,h.choose_spec.1⟩

namespace FaceFilling
variable {chain : Edge C.center → ZMod 2} (F : FaceFilling C chain)

theorem edge_equation (e : Edge C.center) :
    edgeCoefficient F.coeff e = chain e :=
  edgeCoefficient_of_filling F.coeff chain F.boundary e

theorem two_face_equation (e : Edge C.center) (f g : (VoronoiFace C.center))
    (hfg : f ≠ g) (hf : touch f e) (hg : touch g e) :
    F.coeff f + F.coeff g = chain e := by
  let T : Finset (VoronoiFace C.center) := Finset.univ.filter (fun f => touch f e)
  have hsub : ({f,g} : Finset (VoronoiFace C.center)) ⊆ T := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    · have hkg := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  have hT : T = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hc : T.card ≤ 2 := touching_faces_card_le_two C.normalizedCover e
    simpa only [Finset.card_pair hfg] using hc
  have he := F.edge_equation (C := C) e
  rw [edgeCoefficient_eq_filter,
    show Finset.univ.filter (fun f => touch f e) = T from rfl,
    hT,Finset.sum_pair hfg] at he
  exact he

theorem equal_across_zero (e : Edge C.center) (hz : chain e = 0)
    (f g : (VoronoiFace C.center)) (hf : touch f e) (hg : touch g e) :
    F.coeff f = F.coeff g := by
  by_cases hfg : f = g
  · exact congrArg F.coeff hfg
  have he := (F.two_face_equation (C := C) e f g hfg hf hg).trans hz
  have hh : F.coeff f = -F.coeff g := eq_neg_of_add_eq_zero_left he
  simpa only [ZMod.neg_eq_self_mod_two] using hh

theorem zero_at_untouched_owner (o : Fin C.m) (ho : o ∈ (unitBoundaryCells C.center))
    (hz : ∀ e : Edge C.center, o ∈ e.val → chain e = 0)
    (f : (VoronoiFace C.center)) (hof : o ∈ f.val) : F.coeff f = 0 := by
  apply boundary_site_faces_zero C.normalizedCover F.coeff o ho _ f hof
  intro e hoe
  exact (F.edge_equation (C := C) e).trans (hz e hoe)

end FaceFilling

variable (D : Data C.center C.centralBlock)

abbrev Index {R₀ : ℝ} {C₀ : Prepared25 R₀}
    (D₀ : Data C₀.center C₀.centralBlock) := Fin D₀.size

theorem shell_mem_block (i : Index D) : D.vertex i ∈ C.centralBlock :=
  (Finset.mem_inter.mp (D.vertex_mem i)).1

theorem boundary_mem_rim (i : Index D) :
    (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim C.center C.centralBlock := by
  rw [D.rim_complete]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem boundary_adjacent (i : Index D) :
    VoronoiAdjacent C.center (D.vertex i) (D.vertex (finRotate D.size i)) :=
  (rim_endpoints C.normalizedCover (boundary_mem_rim C D i)).2.2

def boundaryEdge (i : Index D) : Edge C.center := edgeOfAdjacent (boundary_adjacent C D i)

def site {R₀ : ℝ} {C₀ : Prepared25 R₀}
    (D₀ : Data C₀.center C₀.centralBlock) (start : Index D₀) (j : ℕ) : Fin C₀.m :=
  D₀.vertex (Arc.point start j)

theorem site_mem_block (start : Index D) (j : ℕ) : site D start j ∈ C.centralBlock :=
  shell_mem_block C D _

theorem step_adjacent (start : Index D) (j : ℕ) :
    VoronoiAdjacent C.center (site D start j) (site D start (j+1)) := by
  simpa only [site, Arc.point_succ] using
    boundary_adjacent C D (Arc.point start j)

def stepEdge (start : Index D) (j : ℕ) : Edge C.center :=
  edgeOfAdjacent (step_adjacent C D start j)

theorem stepEdge_eq (start : Index D) (j : ℕ) :
    stepEdge C D start j = boundaryEdge C D (Arc.point start j) := by
  apply Subtype.ext
  simp only [stepEdge, boundaryEdge, edgeOfAdjacent, site, Arc.point_succ]

def pathChain (start : Index D) : ℕ → Edge C.center → ZMod 2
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

private theorem atom_zero_of_avoids (e d : Edge C.center) (v : Fin C.m)
    (hve : v ∉ e.val) (hvd : v ∈ d.val) : atom e d = 0 := by
  have hne : d ≠ e := by
    intro he
    exact hve (he ▸ hvd)
  simp [atom,hne]

theorem path_zero_of_avoids (start : Index D) (length : ℕ)
    (e : Edge C.center) (v : Fin C.m)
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

theorem path_zero_nonboundary (start : Index D) (length : ℕ) (e : Edge C.center)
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

theorem not_boundary_of_not_rim {v a : Fin C.m}
    (hva : VoronoiAdjacent C.center v a)
    (hn : ¬((v,a) ∈ rim C.center C.centralBlock ∨ (a,v) ∈ rim C.center C.centralBlock)) :
    ∀ i : Index D, edgeOfAdjacent hva ≠ boundaryEdge C D i := by
  intro i he
  rcases edge_eq_or_swap hva (boundary_adjacent C D i) he with ⟨hv,ha⟩ | ⟨hv,ha⟩
  · exact hn (Or.inl (by simpa only [hv,ha] using boundary_mem_rim C D i))
  · exact hn (Or.inr (by simpa only [hv,ha] using boundary_mem_rim C D i))

theorem pair_indicator_eval (a b u v : Index D)
    (hadj : VoronoiAdjacent C.center (D.vertex a) (D.vertex b)) (e : Edge C.center)
    (he : e.val = {D.vertex u,D.vertex v}) :
    atom (edgeOfAdjacent hadj) e = if Arc.pairEq a b u v then 1 else 0 := by
  have hiff : e = edgeOfAdjacent hadj ↔ Arc.pairEq a b u v := by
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

theorem path_eval (start u v : Index D) (length : ℕ) (e : Edge C.center)
    (he : e.val = {D.vertex u,D.vertex v}) :
    pathChain C D start length e = Arc.pathCoefficient start u v length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    change pathChain C D start length e + atom (stepEdge C D start length) e =
      Arc.pathCoefficient start u v length +
        if Arc.pairEq (Arc.point start length)
          (Arc.point start (length+1)) u v then 1 else 0
    rw [ih]
    congr 1
    exact pair_indicator_eval C D _ _ u v (step_adjacent C D start length) e he

end
end DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior
