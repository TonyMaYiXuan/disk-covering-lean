module

public import DiskCovering.N30.Lower.B15.OneDeep.Data
public import DiskCovering.N30.Lower.Classification.ShortCapsFifteenBlock
public import DiskCovering.N30.Lower.Classification.OwnerRim

@[expose] public section

namespace DiskCovering.N30.Lower.B15.OneDeep
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (Rotation length length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

theorem adjacent_scaled (q : Rotation) {i o : Fin M.diagram.m}
    (adj : VoronoiAdjacent M.diagram.center i o) : sqDist (Classification.TwoFanAttached.centers M q i) (Classification.TwoFanAttached.centers M q o)≤19982^2 := by
  let D:=M.diagram
  obtain ⟨_,w,wi,wo⟩:=adj
  have source:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (cell_distance_le D.covering wi) (cell_distance_le D.covering wo)
  change length (vsub (D.center i) (D.center o))≤2*D.rho at source
  have src:=pow_le_pow_left₀ (length_nonneg _) source 2
  rw [length_sq] at src
  simp only [Classification.TwoFanAttached.centers,sqDist_scale,q.sqDist_apply]
  have hh:=mul_le_mul_of_nonneg_left src (sq_nonneg (45820:ℝ))
  calc _ ≤ 45820^2*(2*D.rho)^2 := hh
       _ = (2*(45820*D.rho))^2 := by ring
       _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num)
         (mul_nonneg (by norm_num) D.radius_nonneg)) (by linarith only [scaled_radius M]) 2

/-- A target outside every deep disk is within three original radii of one actual
boundary owner, via the common point of its shell site's and owner's Voronoi cells. -/
theorem triple_cover (q : Rotation) (p : Point) (hp : sqNorm p≤45820^2)
    (miss : ∀ i∈deepSites M.diagram.center,10000^2<sqDist p (Classification.TwoFanAttached.centers M q i)) :
    ∃ o∈unitBoundaryCells M.diagram.center,sqDist p (Classification.TwoFanAttached.centers M q o)≤30000^2 := by
  let D:=M.diagram
  obtain ⟨i,cover⟩:=field_cover M q p hp
  by_cases ho : i∈unitBoundaryCells D.center
  · exact ⟨i,ho,cover.trans (by norm_num)⟩
  have shell : i∈shellSites D.center := by
    by_contra h
    exact (miss i (Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,h⟩)).not_ge cover
  obtain ⟨_,o,owner,adj⟩:=Finset.mem_filter.mp shell
  have link:=adjacent_scaled M q adj
  have first:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤10000) cover
  have second:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤19982) link
  have last : length (vsub p (Classification.TwoFanAttached.centers M q o))≤30000 := by
    linarith only [length_vsub_triangle p (Classification.TwoFanAttached.centers M q i) (Classification.TwoFanAttached.centers M q o),first,second]
  exact ⟨o,owner,by
    change sqNorm (vsub p (Classification.TwoFanAttached.centers M q o))≤30000^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) last 2⟩

private theorem restore (p : Point) : vsmul 3 (vsmul (1/3) p)=p := by
  ext <;> dsimp [vsmul] <;> ring

/-- Both test-circle budgets belong to the same fifteen original outer sites. -/
theorem no_ring (hb : M.diagram.B=15) (q : Rotation) {u : ℝ} (hu : 0≤u ∧ u≤3400)
    (received : ∀ p : Point,sqNorm p≤45820^2 → 10000^2<sqDist p (3*u,0) →
      sqDist p (3*u,0)≤10017^2 →
      ∃ o∈unitBoundaryCells M.diagram.center,sqDist p (Classification.TwoFanAttached.centers M q o)≤30000^2) : False := by
  let D:=M.diagram
  obtain ⟨F,band⟩:=profiles hu
  let O:=unitBoundaryCells D.center
  let c (i : Fin D.m):=vsmul (1/3) (Classification.TwoFanAttached.centers M q i)
  have outer (i : Fin D.m) : vsmul 3 (c i)=Classification.TwoFanAttached.centers M q i := restore _
  have innerMass : mass F.inner.rows≤∑ i∈O,score u (c i) F.inner.rows := by
    apply mass_le_scores
    intro p hp
    obtain ⟨miss,target⟩:=mirror_target band ((List.all_eq_true.mp F.inner_valid) p hp)
    obtain ⟨o,ho,cap⟩:=received _ target miss (probe_ceiling u ((List.all_eq_true.mp F.inner_valid) p hp))
    refine ⟨o,ho,?_⟩
    rw [←outer,sqDist_scale] at cap
    linarith only [cap]
  have outerMass : mass F.outer.rows≤∑ i∈O,score u (vsmul 3 (c i)) F.outer.rows := by
    apply mass_le_scores
    intro p hp
    obtain ⟨lo,hi⟩:=Classification.TwoFanAttached.outerTarget_sound band ((List.all_eq_true.mp F.outer_valid) p hp)
    obtain ⟨o,owner,cap⟩:=Classification.TwoFanAttached.boundary_cover M q _ lo hi
    exact ⟨o,owner,(outer o).symm ▸ cap⟩
  have price (i : Fin D.m) (hi : i∈O) :
      score u (c i) F.inner.rows+score u (vsmul 3 (c i)) F.outer.rows≤F.cap := by
    have dom : sqNorm (vsmul 3 (c i))≤45820^2 := by
      rw [outer,center_norm]
      nlinarith only [sq_nonneg D.rho,D.radial_wall i]
    have far : 35820≤45820*length (D.center i) := by
      linarith only [boundary_center_far D.covering hi,scaled_radius M]
    have lower : 35820^2≤sqNorm (vsmul 3 (c i)) := by
      rw [outer,center_norm,←length_sq]
      simpa only [mul_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤35820) far 2
    exact paired_sound F.inner_sound F.outer_sound band lower 34 (world_mem dom) F.priced
  have paid:=Finset.sum_le_sum (s:=O) price
  have card : O.card=15:=D.boundary.count_eq_boundary_card.symm.trans hb
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,card] at paid
  exact F.total.not_ge ((Nat.add_le_add innerMass outerMass).trans paid)

theorem singleton_excluded (hb : M.diagram.B=15) {z : Fin M.diagram.m}
    (single : deepSites M.diagram.center={z}) : False := by
  let D:=M.diagram
  obtain ⟨q,t,ht,axis⟩:=Classification.TenDisk.alignment (D.center z)
  have len : length (D.center z)=t := by
    unfold length
    rw [←q.sqNorm_apply (D.center z),axis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  have ecc:=Classification.ProtectedCore.eccentricity D (D.rho_lt.trans radius_lt_upperRadius) single
  rw [len] at ecc
  let u:ℝ:=45820*t/3
  have hu : 0≤u ∧ u≤3400 := by
    dsimp [u]
    norm_num [upperRadius,upperRadiusQ] at ecc
    constructor <;> linarith only [ht,ecc]
  have axis' : Classification.TwoFanAttached.centers M q z=(3*u,0) := by
    dsimp only [D] at axis
    simp only [Classification.TwoFanAttached.centers,axis,u,vsmul]
    ext <;> ring
  apply no_ring M hb q hu
  intro p target miss _
  exact triple_cover M q p target (by
    intro i hi
    rw [single,Finset.mem_singleton] at hi
    simpa only [hi,axis'] using miss)

theorem fourteen_excluded (hn : M.count≤30) (hb : M.diagram.B=15)
    (P : Data M.diagram.center (originalBlock M.root)) : P.size≠14 := by
  intro size
  let D:=M.diagram
  have small : D.m≤30 := M.same_count.symm ▸ hn
  have whole:=Classification.ShortCaps.fifteen_block M hb small
  have cover : deepSites D.center⊆originalBlock M.root := by
    rw [whole]
    exact Finset.sdiff_subset
  have ledger:=Classification.TwoFanAttachments.internal_deep_count D M.root cover P
  have count:=owner_partition D
  change originalBlock M.root=interiorSites D.center at whole
  rw [←whole] at count
  have z:=Finset.card_pos.mpr (show ∃ i,i∈deepSites D.center from
    ⟨M.root.val,Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩⟩)
  obtain ⟨v,single⟩:=Finset.card_eq_one.mp (show (deepSites D.center).card=1 by
    dsimp only [D] at small ledger count z ⊢
    omega)
  exact singleton_excluded M hb single

end
end DiskCovering.N30.Lower.B15.OneDeep
