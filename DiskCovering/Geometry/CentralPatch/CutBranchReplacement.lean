module

public import DiskCovering.Geometry.CentralPatch.DiskBypass
public import DiskCovering.Geometry.CentralPatch.CentralBarrier
public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover

@[expose] public section

/-!
Cut-branch replacement in the ORIGINAL Voronoi graph.
The proof uses the connected complement of the cut disk and the finite
closed cover by the original cells.  Thus no generic path perturbation,
new Voronoi diagram, or transfer of adjacency after deleting disks is used.
-/

namespace DiskCovering.Geometry.CentralPatch.CutBranchReplacement
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.StarBoundaryCover
open scoped Classical
noncomputable section

/-- Every central point of a branch separated from the origin by the sole
interior cut label s lies in that original radius-r disk. -/
theorem region_replacement {n : ℕ} [NeZero n] {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL0 : 0<L) (hL1 : L≤1) (hmargin : L+2*r<1)
    (s : Fin n) (hs : r<length (c s))
    (T : Finset (Fin n)) (_hT : T⊆interiorSites c)
    (hcut : ∀ i∈T, ∀ j∈interiorSites c, j∉T → VoronoiAdjacent c i j → j=s)
    (z₀ : Fin n) (hz₀ : z₀∈interiorSites c) (hzT : z₀∉T)
    (hzCell : VoronoiCell c z₀ (0,0))
    {x : Point} (hxT : x∈cellUnion c T) (hxL : length x≤L) :
    sqDist x (c s)≤r^2 := by
  by_contra! hfar
  let A := cellUnion c T
  let B := cellUnion c (interiorSites c \ T)
  let K := DiskCovering.Geometry.CentralPatch.DiskBypass.region L r (c s)
  have hA : IsClosed A := (cellUnion_isCompact c T).isClosed
  have hB : IsClosed B := (cellUnion_isCompact c (interiorSites c \ T)).isClosed
  have hK : IsPreconnected K := (DiskCovering.Geometry.CentralPatch.DiskBypass.path_connected hc.1 hs).isConnected.2
  have hxK : x∈K := by
    refine ⟨?_,hfar⟩
    nlinarith [length_sq x,length_nonneg x]
  have hzeroK : (0,0)∈K := by
    constructor
    · simpa [sqNorm] using sq_nonneg L
    · have hn := length_sq (c s)
      dsimp [sqNorm,sqDist] at *
      nlinarith [hc.1,length_nonneg (c s)]
  have hcover : K⊆A∪B := by
    intro y hy
    have hyL : length y≤L := length_le_of_sq_le hL0.le hy.1
    obtain ⟨i,hi,hiy⟩ := mem_interiorRegion.mp (central_disk_subset hc hL1 hmargin hyL)
    have hiI := mem_interiorSites.mpr hi
    by_cases hiT : i∈T
    · exact Or.inl ⟨i,hiT,hiy⟩
    · exact Or.inr ⟨i,Finset.mem_sdiff.mpr ⟨hiI,hiT⟩,hiy⟩
  obtain ⟨y,hyK,hyA,hyB⟩ := isPreconnected_closed_iff.mp hK A B hA hB hcover
    ⟨x,hxK,hxT⟩ ⟨(0,0),hzeroK,z₀,Finset.mem_sdiff.mpr ⟨hz₀,hzT⟩,hzCell⟩
  obtain ⟨i,hi,hyi⟩ := hyA
  obtain ⟨j,hj,hyj⟩ := hyB
  obtain ⟨hjI,hjT⟩ := Finset.mem_sdiff.mp hj
  have hij : i≠j := by intro he; exact hjT (he ▸ hi)
  have hjs : j=s := hcut i hi j hjI hjT ⟨hij,y,hyi,hyj⟩
  have hnear := cell_distance_le hc hyj
  rw [hjs] at hnear
  exact (not_le_of_gt hyK.2) hnear

def edgeWithout {n : ℕ} (c : Fin n → Point) (s : Fin n) (i j : Fin n) : Prop :=
  i∈interiorSites c ∧ j∈interiorSites c ∧ i≠s ∧ j≠s ∧ VoronoiAdjacent c i j

def branch {n : ℕ} (c : Fin n → Point) (s start : Fin n) : Finset (Fin n) :=
  (interiorSites c).filter fun i => i≠s ∧ Relation.ReflTransGen (edgeWithout c s) start i

theorem branch_subset {n : ℕ} (c : Fin n → Point) (s start : Fin n) :
    branch c s start⊆interiorSites c := Finset.filter_subset _ _

theorem branch_cut {n : ℕ} {c : Fin n → Point} {s start : Fin n}
    {i j : Fin n} (hi : i∈branch c s start) (hj : j∈interiorSites c)
    (hjn : j∉branch c s start) (hij : VoronoiAdjacent c i j) : j=s := by
  by_contra hjs
  obtain ⟨hiI,his,hireach⟩ := Finset.mem_filter.mp hi
  exact hjn (Finset.mem_filter.mpr ⟨hj,hjs,
    hireach.tail ⟨hiI,hj,his,hjs,hij⟩⟩)

/-- A concrete connected component after deletion of s is defined from
actual adjacency reachability.  The only choice is the branch start label. -/
theorem branch_replacement {n : ℕ} [NeZero n] {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL0 : 0<L) (hL1 : L≤1) (hmargin : L+2*r<1)
    (s start z₀ : Fin n) (hs : r<length (c s))
    (hz₀ : z₀∈interiorSites c) (hzCell : VoronoiCell c z₀ (0,0))
    (hseparate : ¬Relation.ReflTransGen (edgeWithout c s) start z₀)
    {x : Point} (hx : x∈cellUnion c (branch c s start)) (hxL : length x≤L) :
    sqDist x (c s)≤r^2 := by
  apply region_replacement hc hL0 hL1 hmargin s hs
    (branch c s start) (branch_subset c s start)
    (fun i hi j hj hjn hij => branch_cut hi hj hjn hij) z₀ hz₀
    (fun hz => hseparate (Finset.mem_filter.mp hz).2.2) hzCell hx hxL


end
end DiskCovering.Geometry.CentralPatch.CutBranchReplacement
