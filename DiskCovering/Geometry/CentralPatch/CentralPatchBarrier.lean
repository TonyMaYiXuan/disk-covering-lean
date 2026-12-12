module

public import DiskCovering.Geometry.CentralPatch.CutBranchReplacement

@[expose] public section

/-!
The central-circle barrier for one specified block of ORIGINAL cells.
The input consists only of original vertex sets and actual graph cuts.
Cut-branch replacement is proved, rather than assumed, and the resulting
frontier is projected to give seven shell labels in that same block.
Constructing these graph cuts for the canonical central block is a separate
finite graph theorem; this file does not assert that construction implicitly.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
open DiskCovering.Geometry.Basic (length length_le_of_sq_le restrictCenters sqNorm sqNorm_scale vadd vsmul vsub)
open DiskCovering.Geometry.Radial (radialProjectionAt radialProjectionAt_nonexpansive radialProjectionAt_ray)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.StarBoundaryCover
open DiskCovering.Geometry.CentralPatch.CutBranchReplacement
open scoped Classical
noncomputable section

structure CutData {n : ℕ} (c : Fin n → Point) where
  block : Finset (Fin n)
  origin : Fin n
  origin_mem : origin∈block
  origin_cell : VoronoiCell c origin (0,0)
  interior : block⊆interiorSites c
  deep_neighbors : ∀ i∈block, i∉shellSites c →
    ∀ j, VoronoiAdjacent c i j → j∈block
  separators : ∀ j∈interiorSites c, j∉block →
    ∃ s∈block, s∈shellSites c ∧
      ¬Relation.ReflTransGen (edgeWithout c s) j origin

def CutData.blockShell {n : ℕ} {c : Fin n → Point} (D : CutData c) : Finset (Fin n) :=
  D.block ∩ shellSites c

def centralDisk (L : ℝ) : Set Point := {x | sqNorm x≤L^2}

def diskUnion {n : ℕ} (c : Fin n → Point) (r : ℝ) (S : Finset (Fin n)) : Set Point :=
  {x | ∃ i∈S, sqDist x (c i)≤r^2}

def CutData.region {n : ℕ} {c : Fin n → Point} (D : CutData c) (r L : ℝ) : Set Point :=
  cellUnion c D.block ∪ (centralDisk L ∩ diskUnion c r D.blockShell)

theorem centralDisk_compact {L : ℝ} (hL : 0≤L) : IsCompact (centralDisk L) := by
  have hclosed : IsClosed (centralDisk L) :=
    isClosed_le (by fun_prop [sqNorm]) continuous_const
  have hsub : centralDisk L ⊆ Set.Icc (-L) L ×ˢ Set.Icc (-L) L := by
    intro x hx
    change x.1∈Set.Icc (-L) L ∧ x.2∈Set.Icc (-L) L
    dsimp [centralDisk,sqNorm] at hx
    constructor <;> constructor <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

theorem diskUnion_closed {n : ℕ} (c : Fin n → Point) (r : ℝ) (S : Finset (Fin n)) :
    IsClosed (diskUnion c r S) := by
  have he : diskUnion c r S=⋃ i, if i∈S then {x | sqDist x (c i)≤r^2} else ∅ := by
    ext x
    simp [diskUnion]
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  by_cases hi : i∈S
  · simp only [ite_eq_left hi]
    exact isClosed_le (by fun_prop [sqDist]) continuous_const
  · simp [hi]

theorem region_compact {n : ℕ} {c : Fin n → Point} (D : CutData c)
    (r : ℝ) {L : ℝ} (hL : 0≤L) : IsCompact (D.region r L) :=
  (cellUnion_isCompact c D.block).union
    ((centralDisk_compact hL).inter_right (diskUnion_closed c r D.blockShell))

theorem centralDisk_subset_region {n : ℕ} [NeZero n] {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0<L) (hL1 : L≤1) (hmargin : L+2*r<1)
    (hshell : ∀ s∈shellSites c, r<length (c s)) :
    centralDisk L ⊆ D.region r L := by
  intro x hx
  have hxL : length x≤L := length_le_of_sq_le hL0.le hx
  obtain ⟨j,hj,hxj⟩ := mem_interiorRegion.mp (central_disk_subset hc hL1 hmargin hxL)
  have hjI : j∈interiorSites c := mem_interiorSites.mpr hj
  by_cases hjQ : j∈D.block
  · exact Or.inl ⟨j,hjQ,hxj⟩
  · obtain ⟨s,hsQ,hsS,hsep⟩ := D.separators j hjI hjQ
    have hjs : j≠s := by intro he; exact hjQ (he.symm ▸ hsQ)
    have hjBranch : j∈branch c s j :=
      Finset.mem_filter.mpr ⟨hjI,hjs,Relation.ReflTransGen.refl⟩
    have hreplace := branch_replacement hc hL0 hL1 hmargin s j D.origin
      (hshell s hsS) (D.interior D.origin_mem) D.origin_cell hsep
      (show x∈cellUnion c (branch c s j) from ⟨j,hjBranch,hxj⟩) hxL
    exact Or.inr ⟨hx,s,Finset.mem_inter.mpr ⟨hsQ,hsS⟩,hreplace⟩

theorem cell_frontier_covered {n : ℕ} {c : Fin n → Point}
    (D : CutData c) {r : ℝ} (hc : covers n c r)
    {x : Point} (hx : x∈frontier (cellUnion c D.block)) :
    x∈diskUnion c r D.blockShell := by
  have hxQ : x∈cellUnion c D.block := by
    have h := hx.1
    rwa [(cellUnion_isCompact c D.block).isClosed.closure_eq] at h
  obtain ⟨i,hi,hxi⟩ := hxQ
  obtain ⟨_,_,j,hj,_,hxj⟩ := cellUnion_frontier_has_external_neighbor D.block
    (fun k hk => mem_interiorSites.mp (D.interior hk)) hx
  have hij : i≠j := by intro he; exact hj (he ▸ hi)
  have hiS : i∈shellSites c := by
    by_contra hiN
    exact hj (D.deep_neighbors i hi hiN j ⟨hij,x,hxi,hxj⟩)
  exact ⟨i,Finset.mem_inter.mpr ⟨hi,hiS⟩,cell_distance_le hc hxi⟩

theorem frontier_covered {n : ℕ} {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r) (hL : 0≤L)
    {x : Point} (hx : x∈frontier (D.region r L)) :
    x∈diskUnion c r D.blockShell := by
  have hxR : x∈D.region r L := by
    have h := hx.1
    rwa [(region_compact D r hL).isClosed.closure_eq] at h
  rcases hxR with hxQ | hxExtra
  · by_cases hxCover : x∈diskUnion c r D.blockShell
    · exact hxCover
    · have hxFront : x∈frontier (cellUnion c D.block) := by
        refine ⟨?_,?_⟩
        · rw [(cellUnion_isCompact c D.block).isClosed.closure_eq]
          exact hxQ
        · intro hxInt
          apply hx.2
          exact interior_mono (fun _ hy => Or.inl hy) hxInt
      exact cell_frontier_covered D hc hxFront
  · exact hxExtra.2

/-- The added pieces only replace branches by ORIGINAL shell disks. The
resulting projected circle cover uses exactly labels in this block. -/
theorem projected_circle_cover {n : ℕ} [NeZero n] {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0<L) (hL1 : L≤1) (hmargin : L+2*r<1)
    (hshell : ∀ s∈shellSites c, r<length (c s)) :
    ∀ u : Point, sqNorm u=1 → ∃ i∈D.blockShell,
      sqDist u (vsmul (1/L) (radialProjectionAt L (c i)))≤(r/L)^2 := by
  intro u hu
  have hx : vsmul L u∈centralDisk L := by simp [centralDisk,sqNorm_scale,hu]
  have hxR := centralDisk_subset_region D hc hL0 hL1 hmargin hshell hx
  have hne : vsmul L u≠(0,0) := by
    intro he
    have hn := congrArg sqNorm he
    rw [sqNorm_scale,hu,mul_one] at hn
    norm_num [sqNorm] at hn
    nlinarith [sq_pos_of_pos hL0]
  obtain ⟨t,ht,hfront⟩ := DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray_frontier
    (region_compact D r hL0.le) (0,0) (vsmul L u) hxR hne
  have he : DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray (0,0) (vsmul L u) t=vsmul (t*L) u := by
    ext <;> dsimp [DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray,vsub,vadd,vsmul] <;> ring
  rw [he] at hfront
  obtain ⟨i,hi,hd⟩ := frontier_covered D hc hL0.le hfront
  have htL : L≤t*L := by nlinarith
  have hproj := radialProjectionAt_nonexpansive hL0 (vsmul (t*L) u) (c i)
  rw [radialProjectionAt_ray hL0 htL hu] at hproj
  have hd' : sqDist (vsmul L u) (radialProjectionAt L (c i))≤r^2 := hproj.trans hd
  refine ⟨i,hi,?_⟩
  have hscale : sqDist u (vsmul (1/L) (radialProjectionAt L (c i)))=
      sqDist (vsmul L u) (radialProjectionAt L (c i))/L^2 := by
    unfold sqDist vsmul
    field_simp [hL0.ne']
  rw [hscale,div_pow]
  exact div_le_div_of_nonneg_right hd' (sq_nonneg L)

theorem seven_block_shell {n : ℕ} [NeZero n] {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0<L) (hL1 : L≤1) (hmargin : L+2*r<1)
    (hshell : ∀ s∈shellSites c, r<length (c s))
    (hsmall : 4*(r/L)^2<431/500) : 7≤D.blockShell.card := by
  let centers : Fin D.blockShell.card → Point := fun j =>
    vsmul (1/L) (radialProjectionAt L (restrictCenters c D.blockShell j))
  apply Circle.CircleSampleCount.seven_le_of_circle_cover centers hsmall
  intro u hu
  obtain ⟨i,hi,hui⟩ := projected_circle_cover D hc hL0 hL1 hmargin hshell u hu
  let j : Fin D.blockShell.card := D.blockShell.equivFin ⟨i,hi⟩
  refine ⟨j,?_⟩
  simpa [centers,restrictCenters,j] using hui


end
end DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
