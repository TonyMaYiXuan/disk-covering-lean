module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
public import DiskCovering.Combinatorics.RootBlock
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink

@[expose] public section

/-!
Construct the central cut data on original labels.  The remaining local
input is the ordinary graph fact that each deep vertex can be bypassed in
the interior graph; an actual cyclic neighbor link supplies precisely it.
The block, its separators, and branch replacement are not input fields.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.StarBoundaryCover
open DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
open scoped Classical
noncomputable section

abbrev InteriorVertex {n : ℕ} (c : Fin n → Point) := {i // i∈interiorSites c}

def adj {n : ℕ} (c : Fin n → Point) (a b : InteriorVertex c) : Prop :=
  VoronoiAdjacent c a.val b.val

theorem adj_symm {n : ℕ} (c : Fin n → Point) (a b : InteriorVertex c)
    (h : adj c a b) : adj c b a := by
  obtain ⟨hne,p,ha,hb⟩ := h
  exact ⟨hne.symm,p,hb,ha⟩

def originalBlock {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) : Finset (Fin n) :=
  (Combinatorics.RootBlock.block (adj c) root).image Subtype.val

theorem mem_originalBlock {n : ℕ} {c : Fin n → Point}
    (root v : InteriorVertex c) :
    v.val∈originalBlock root ↔ v∈Combinatorics.RootBlock.block (adj c) root := by
  simp only [originalBlock,Finset.mem_image]
  constructor
  · rintro ⟨w,hw,hwe⟩
    have he : w=v := Subtype.ext hwe
    exact he ▸ hw
  · intro h
    exact ⟨v,h,rfl⟩

theorem originalBlock_subset {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) :
    originalBlock root⊆interiorSites c := by
  rintro i hi
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
  exact v.property

theorem origin_mem {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) :
    root.val∈originalBlock root :=
  (mem_originalBlock root root).mpr (Combinatorics.RootBlock.root_mem (adj c) root)

theorem deep_neighbor_interior {n : ℕ} {c : Fin n → Point}
    {i j : Fin n} (hi : i∈interiorSites c) (hdeep : i∉shellSites c)
    (hij : VoronoiAdjacent c i j) : j∈interiorSites c := by
  apply mem_interiorSites.mpr
  intro hj
  exact hdeep (Finset.mem_filter.mpr ⟨hi,j,hj,hij⟩)

def DeepBypass {n : ℕ} (c : Fin n → Point) : Prop :=
  ∀ s : InteriorVertex c, s.val∉shellSites c → Combinatorics.RootBlock.NonCut (adj c) s

/-- Actual neighbor links supply all the local bypasses.  The property is
therefore proved for the normalized covering, rather than carried as an
unproved field of its central block. -/
theorem deep_bypass {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : Radial.RadialNormalization.NormalizedCover c r) : DeepBypass c := by
  intro s hs
  apply Combinatorics.RootBlock.noncut_of_neighbor_paths (adj c)
    (fun v hv => hv.1 rfl) (adj_symm c) s
  intro a b hsa hsb
  let f : UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c s.val → InteriorVertex c := fun v =>
    ⟨v.val,deep_neighbor_interior s.property hs v.property⟩
  have hpath := UnitDiskVoronoi.VoronoiInteriorLink.actual_neighbor_link_reachable_map h
    (mem_interiorSites.mp s.property) (Combinatorics.RootBlock.edgeWithout (adj c) s) f
    (fun x y hxy => show Combinatorics.RootBlock.edgeWithout (adj c) s (f x) (f y) from by
      obtain ⟨hxs,hys,hxy'⟩ := UnitDiskVoronoi.VoronoiInteriorLink.activeLink_edge_sites h hxy
      exact ⟨fun he => hxs (congrArg Subtype.val he),
        fun he => hys (congrArg Subtype.val he),hxy'⟩)
    ⟨a.val,hsa⟩ ⟨b.val,hsb⟩
  refine ⟨fun he => hsa.1 (congrArg Subtype.val he).symm,
    fun he => hsb.1 (congrArg Subtype.val he).symm,?_⟩
  simpa only [f] using hpath

theorem block_deep_neighbors {n : ℕ} {c : Fin n → Point}
    (root : InteriorVertex c) (hbypass : DeepBypass c)
    {i j : Fin n} (hi : i∈originalBlock root) (hdeep : i∉shellSites c)
    (hij : VoronoiAdjacent c i j) : j∈originalBlock root := by
  let vi : InteriorVertex c := ⟨i,originalBlock_subset root hi⟩
  let vj : InteriorVertex c := ⟨j,deep_neighbor_interior vi.property hdeep hij⟩
  exact (mem_originalBlock root vj).mpr
    (Combinatorics.RootBlock.noncut_neighbor_mem (adj c)
      ((mem_originalBlock root vi).mp hi) (hbypass vi hdeep) hij)

theorem block_shell_nonempty {n : ℕ} {c : Fin n → Point}
    (root : InteriorVertex c) (hroot : VoronoiCell c root.val (0,0))
    (hbypass : DeepBypass c) : (originalBlock root∩shellSites c).Nonempty := by
  obtain ⟨x,hx⟩ := frontier_nonempty (cellUnion_isCompact c (originalBlock root))
    ⟨(0,0),root.val,origin_mem root,hroot⟩
  obtain ⟨i,hi,j,hj,hij,_⟩ := cellUnion_frontier_has_external_neighbor
    (originalBlock root)
    (fun k hk => mem_interiorSites.mp (originalBlock_subset root hk)) hx
  have hiS : i∈shellSites c := by
    by_contra hnot
    exact hj (block_deep_neighbors root hbypass hi hnot hij)
  exact ⟨i,Finset.mem_inter.mpr ⟨hi,hiS⟩⟩

private def liftLabel {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    (i : Fin n) : InteriorVertex c :=
  if h : i∈interiorSites c then ⟨i,h⟩ else root

private theorem liftLabel_of_interior {n : ℕ} {c : Fin n → Point}
    (root v : InteriorVertex c) : liftLabel root v.val=v := by
  simp [liftLabel,v.property]

theorem interior_path {n : ℕ} {c : Fin n → Point}
    (root s a b : InteriorVertex c)
    (h : Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout c s.val) a.val b.val) :
    Relation.ReflTransGen (adj c) a b := by
  have hm := Combinatorics.RootBlock.reachable_map (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout c s.val)
    (adj c) (liftLabel root)
    (fun x y hxy => show adj c (liftLabel root x) (liftLabel root y) from by
      simpa [liftLabel,hxy.1,hxy.2.1,adj] using hxy.2.2.2.2) h
  simpa only [liftLabel_of_interior] using hm

theorem interior_avoid {n : ℕ} {c : Fin n → Point}
    (root s a b : InteriorVertex c) (ha : a≠s) (hb : b≠s)
    (h : Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout c s.val) a.val b.val) :
    Combinatorics.RootBlock.Avoid (adj c) s a b := by
  refine ⟨ha,hb,?_⟩
  have hm := Combinatorics.RootBlock.reachable_map (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout c s.val)
    (Combinatorics.RootBlock.edgeWithout (adj c) s) (liftLabel root)
    (fun x y hxy => show Combinatorics.RootBlock.edgeWithout (adj c) s
        (liftLabel root x) (liftLabel root y) from by
      have hx : liftLabel root x=⟨x,hxy.1⟩ := by simp [liftLabel,hxy.1]
      have hy : liftLabel root y=⟨y,hxy.2.1⟩ := by simp [liftLabel,hxy.2.1]
      rw [hx,hy]
      exact ⟨fun he => hxy.2.2.1 (congrArg Subtype.val he),
        fun he => hxy.2.2.2.1 (congrArg Subtype.val he),hxy.2.2.2.2⟩) h
  simpa only [liftLabel_of_interior] using hm

/-- The nearest-to-root separator is a shell vertex, because deep vertices
are noncuts.  Vertices in other components use any existing block shell
vertex; deletion already leaves those components disconnected from root. -/
theorem block_separator {n : ℕ} {c : Fin n → Point}
    (root : InteriorVertex c) (hroot : VoronoiCell c root.val (0,0))
    (hbypass : DeepBypass c) {j : Fin n} (hj : j∈interiorSites c)
    (hjout : j∉originalBlock root) :
    ∃ s∈originalBlock root, s∈shellSites c ∧
      ¬Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout c s) j root.val := by
  let vj : InteriorVertex c := ⟨j,hj⟩
  by_cases hreach : Relation.ReflTransGen (adj c) root vj
  · obtain ⟨s,hs,hsroot,hsv,hsep,hnoncut⟩ := Combinatorics.RootBlock.separator_in_block
      (adj c) hreach (fun hv => hjout ((mem_originalBlock root vj).mpr hv))
    have hsS : s.val∈shellSites c := by
      by_contra hnot
      exact hnoncut (hbypass s hnot)
    refine ⟨s.val,(mem_originalBlock root s).mpr hs,hsS,?_⟩
    intro hp
    have hav := interior_avoid root s vj root hsv.symm hsroot.symm hp
    exact hsep (hav.symm (adj c) (adj_symm c))
  · obtain ⟨s,hs⟩ := block_shell_nonempty root hroot hbypass
    obtain ⟨hsQ,hsS⟩ := Finset.mem_inter.mp hs
    let vs : InteriorVertex c := ⟨s,originalBlock_subset root hsQ⟩
    refine ⟨s,hsQ,hsS,?_⟩
    intro hp
    exact hreach (Combinatorics.RootBlock.reachable_symm (adj c) (adj_symm c)
      (interior_path root vs vj root hp))

def cutData {n : ℕ} {c : Fin n → Point}
    (root : InteriorVertex c) (hroot : VoronoiCell c root.val (0,0))
    (hbypass : DeepBypass c) : CutData c where
  block := originalBlock root
  origin := root.val
  origin_mem := origin_mem root
  origin_cell := hroot
  interior := originalBlock_subset root
  deep_neighbors := fun _ hi hdeep _ hij =>
    block_deep_neighbors root hbypass hi hdeep hij
  separators := fun _ hj hjout => block_separator root hroot hbypass hj hjout


end
end DiskCovering.Geometry.CentralPatch.CentralRootBlock
