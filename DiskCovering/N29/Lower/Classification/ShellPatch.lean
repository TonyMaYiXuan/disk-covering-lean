module

public import DiskCovering.N29.Lower.Classification.AutonomousBlock
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

def onBlock {n : ℕ} (F : FaceSet n) (Q : Finset (Fin n)) : FaceSet n :=
  F.filter (fun f => f ⊆ Q)

def cyclicEdges {n b : ℕ} (v : Fin b → Fin n) : FaceSet n :=
  Finset.univ.image (fun i => {v i, v (finRotate b i)})

/-- Simple shell in the original retained complex, with an actual owner as
outer third vertex, and the complete incidence count on every block edge. -/
structure ShellPatch {n : ℕ} (O Q : Finset (Fin n)) (F : FaceSet n) where
  size : ℕ
  size_ge : 8 ≤ size
  vertices : Fin size ↪ Fin n
  vertex_set : Finset.univ.image vertices = ownerShell Q O (diskEdges F)
  inside : Fin size → Finset (Fin n)
  inside_mem : ∀ i, inside i ∈ onBlock F Q
  inside_edge : ∀ i, vertices i ∈ inside i ∧ vertices (finRotate size i) ∈ inside i
  supporter : Fin size → Fin n
  genuine_owner : ∀ i, supporter i ∈ O
  outside : ∀ i, ({vertices i,vertices (finRotate size i),supporter i} : Finset (Fin n)) ∈ F
  incidence : ∀ e ∈ onBlock (diskEdges F) Q,
    ((onBlock F Q).filter (fun f => e ⊆ f)).card = if e ∈ cyclicEdges vertices then 1 else 2
  face_count : (onBlock F Q).card + size + 2 = 2*Q.card
  edge_count : (onBlock (diskEdges F) Q).card + size + 3 = 3*Q.card

theorem Approximation.deep_subset_originalBlock {n : ℕ} {d e : Fin n → Point} {mark : Fin n → Rim}
    {r ε : ℝ} (ha : Approximation d e mark r ε) (v : InteriorVertex e)
    (hattach : n < (positiveOwners d).card + (originalBlock v).card + 4) :
    deepSites e ⊆ originalBlock v := by
  have hpart : (interiorSites e).card + (positiveOwners d).card = n := by
    simpa [interiorSites,ha.boundary_labels] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells e))
  exact all_deep_in_originalBlock ha.normalized ha.privatePoints v (by omega)

def ShellPatch.of_sample {n : ℕ} {d e : Fin n → Point} {mark : Fin n → Rim}
    {r ε : ℝ} {K : DiagramLabels n} {v : InteriorVertex e}
    (P : Geometry.CentralPatch.CentralPatchBoundary.Data e (originalBlock v)) (ha : Approximation d e mark r ε)
    (C : BoundaryCycle e) (hρ : r + 2*ε < 2/9) (hF : voronoiFaces e = K.1)
    (hs : v.val ∉ shellSites e) (hdeep : deepSites e ⊆ originalBlock v)
    (hmin : 3 ≤ (originalBlock v).card)
    (hsize : 8 ≤ (ownerShell (originalBlock v) (positiveOwners d) (diskEdges K.1)).card) :
    ShellPatch (positiveOwners d) (originalBlock v) K.1 := by
  classical
  have hE : diskEdges K.1 = voronoiEdges e := by rw [← hF,normalized_edges C ha.normalized (by linarith)]
  have hS := block_shell_labels ha C (by linarith) hF v
  have hge := hsize
  rw [hS,← P.size_eq_shell_card] at hge
  refine ⟨P.size,hge,P.vertex,P.vertex_image.trans hS.symm,
    fun i => (P.insideFace i).val,?_,?_,P.support,?_,?_,?_,?_,?_⟩
  · intro i
    exact Finset.mem_filter.mpr ⟨hF ▸ (P.insideFace i).property,P.inside_subset i⟩
  · intro i
    obtain ⟨_,_,ha',hb',_⟩ := directed_edge_owners ha.normalized _ (P.inside_edge i)
    exact ⟨ha',hb'⟩
  · intro i
    exact ha.boundary_labels ▸ P.support_outer i
  · intro i
    rw [← P.outside_vertices i,← hF]
    exact (P.outsideFace i).property
  · intro edge he
    have he' : edge ∈ Geometry.CentralPatch.CentralPatchEuler.edges e (originalBlock v) := by
      simpa only [onBlock,hE,Geometry.CentralPatch.CentralPatchEuler.edges] using he
    have hc := Geometry.CentralPatch.CentralPatchEuler.original_edge_incidence ha.normalized v hs hdeep hmin edge he'
    have rim : Geometry.CentralPatch.CentralPatchEuler.boundaryPairs e (originalBlock v) = cyclicEdges P.vertex := by
      ext a
      simp only [Geometry.CentralPatch.CentralPatchEuler.boundaryPairs, P.rim_complete, Finset.image_image,
        cyclicEdges, Finset.mem_image, Function.comp_apply]
    simpa only [onBlock, Geometry.CentralPatch.CentralPatchEuler.faceSets, hF, rim] using hc
  · simpa only [onBlock,Geometry.CentralPatch.CentralPatchEuler.faceSets,hF] using
      Geometry.CentralPatch.CentralPatchEuler.face_count ha.normalized v hs hdeep hmin P
  · simpa only [onBlock,Geometry.CentralPatch.CentralPatchEuler.edges,hE] using
      Geometry.CentralPatch.CentralPatchEuler.edge_count ha.normalized v hs hdeep hmin P

theorem Autonomous.patch {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hattach : n < (positiveOwners d).card + Q.card + 4) :
    Nonempty (ShellPatch (positiveOwners d) Q K.1) := by
  obtain ⟨ε,_,_,hρ,e,C,v,ha,hF,_,hs,_,hQ⟩ := A.samples 1 zero_lt_one
  subst Q
  have hdeep := ha.deep_subset_originalBlock v hattach
  have ht := A.ten
  have hmin : 3 ≤ (originalBlock v).card := by omega
  obtain ⟨P⟩ := Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized v hs hdeep hmin
  exact ⟨ShellPatch.of_sample P ha C hρ hF hs hdeep hmin A.eight⟩

/-- Precisely the sole cardinal possibility outside the automatic patch
constructor. This statement makes no demand that nonowners form one component. -/
theorem Autonomous.patch_or_extremal {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hn : n ≤ 29) (hb : 15 ≤ (positiveOwners d).card) :
    Nonempty (ShellPatch (positiveOwners d) Q K.1) ∨
      (n = 29 ∧ (positiveOwners d).card = 15 ∧ Q.card = 10) := by
  by_cases h : n < (positiveOwners d).card + Q.card + 4
  · exact Or.inl (A.patch h)
  · have ht := A.ten
    right
    omega

theorem Autonomous.shell_lt {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q) :
    (ownerShell Q (positiveOwners d) (diskEdges K.1)).card < Q.card := by
  obtain ⟨_,_,_,hρ,e,C,v,ha,hF,_,hs,_,hQ⟩ := A.samples 1 zero_lt_one
  subst Q
  rw [block_shell_labels ha C (by linarith) hF v]
  apply Finset.card_lt_card
  refine ⟨Finset.inter_subset_left,?_⟩
  intro hsub
  exact hs (Finset.mem_inter.mp (hsub (origin_mem v))).2

theorem ShellPatch.size_eq {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) : P.size = (ownerShell Q O (diskEdges F)).card := by
  rw [← P.vertex_set,Finset.card_image_of_injective _ P.vertices.injective]
  simp

end
end DiskCovering.N29.Lower.Classification
