module

public import DiskCovering.N30.Lower.Classification.OwnerOpening.Preparation
public import DiskCovering.N30.Lower.B15.PositiveCells.Consequences

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerOpening
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.FiniteComplex (unit_disk_compact)
open Filter DiskCovering.N30.Lower.Classification.LimitDiagram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Topology Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Rebuild the complete fixed-label trace after opening the minimizer's
strict boundary sectors. The approximating centers retain their labels. -/
theorem retrace (hn : M.count≤30) : ∃ (N : StrictModel radius) (h : N.count=M.count),
    (∀ i,N.minimizer i=M.minimizer (Fin.cast h i)) ∧ N.diagram.B=(strictOwners M.minimizer).card := by
  let e (k : ℕ):=1/((k:ℝ)+1)
  have ep (k) : 0<e k:=by dsimp [e];positivity
  let A (k : ℕ) : Approx M (e k):=Classical.choice (approximate M (e k) (ep k))
  let d (k : ℕ):=Approx.diagram M (A k)
  let a:=optimalRadius M.count
  have low (k) : a<(d k).val.rho:=(A k).low
  have high (k) : (d k).val.rho<a+e k:=(A k).radius_close
  have limit : Tendsto (fun k=>(d k).val.rho) atTop (𝓝 a):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _=>a) (h:=fun k=>a+e k) tendsto_const_nhds
    · simpa only [e,add_zero] using
        (tendsto_const_nhds (x:=a)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    · exact fun k=>(low k).le
    · exact fun k=>(high k).le
  have tags : ∃ᶠ k in atTop,∃ T : Shape M.count,shape (d k)=T:=
    (Eventually.of_forall fun k=>⟨shape (d k),rfl⟩).frequently
  obtain ⟨T,hT⟩:=Filter.frequently_exists.mp tags
  obtain ⟨s,hs,fixed⟩:=Filter.subseq_forall_of_frequently
    (x:=fun k : ℕ=>k) (p:=fun k=>shape (d k)=T) tendsto_id hT
  let K:={p : Slot M.count→Point | ∀ i,inUnitDisk (p i)}
  have compact : IsCompact K:=isCompact_pi_infinite
    (s:=fun _ : Slot M.count=>{z : Point | inUnitDisk z}) (fun _=>unit_disk_compact)
  obtain ⟨p,hp,φ,hφ,pointsLim⟩:=compact.tendsto_subseq (x:=fun k=>points (d (s k)))
    (fun k i=>points_unit _ i)
  let u:=fun k=>d (s (φ k))
  let D:=(u 0).val
  have uR : Tendsto (fun k=>(u k).val.rho) atTop (𝓝 a):=(limit.comp hs).comp hφ.tendsto_atTop
  have up : Tendsto (fun k=>points (u k)) atTop (𝓝 p):=pointsLim
  have sitesLim : Tendsto (fun k=>sites (points (u k))) atTop (𝓝 (sites p)):=
    tendsto_pi_nhds.mpr (fun j=>tendsto_pi_nhds.mp up (.inl j))
  have originalLim : Tendsto (fun k=>sites (points (d k))) atTop (𝓝 M.minimizer):=by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>0) (h:=e) tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (fun _=>dist_nonneg)
    intro k
    change dist ((A k).c i) (M.minimizer i)≤e k
    rw [dist_comm]
    exact (metric_bound _ _).trans ((A k).moves i).le
  have sameSites : sites p=M.minimizer:=tendsto_nhds_unique sitesLim ((originalLim.comp hs).comp hφ.tendsto_atTop)
  have cover : covers M.count (sites p) a:=(covering_sets_closed _).mem_of_tendsto
    (uR.prodMk_nhds sitesLim) (Eventually.of_forall fun k=>sites_cover (u k))
  have actual : D.B=(strictOwners M.minimizer).card:=D.boundary_count.trans (congrArg Finset.card (A (s (φ 0))).owners)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨v,center,deep,aut,_⟩:=exists_autonomous_block D hU
  let : NeZero D.m:=⟨ne_of_gt D.positive⟩
  let cut:=cutData v center (deep_bypass D.normalizedCover)
  have bound : 11≤(originalBlock v).card:=DiskCovering.N30.Lower.Classification.TenDisk.eleven_le_block D.covering hU cut
  have hint : 11≤D.interiorSites.card:=bound.trans (Finset.card_le_card (originalBlock_subset v))
  have htotal:=(Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have minlt : a<radius:=(low (s (φ 0))).trans D.rho_lt
  let N : StrictModel radius :=
    { count:=M.count,least:=M.least,minimizer:=sites p,normalized:=fun i=>hp (.inl i),
      attained:=cover,above_fifth:=M.above_fifth,diagram:=D,prepared_radius:=D.rho_lt,
      prepared_cover:=DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le,
      trace:=u,trace_initial:=rfl,frozen:=fun k=>(fixed (φ k)).trans (fixed (φ 0)).symm,
      positions:=p,trace_minimum:=uR,trace_points:=up,trace_sites:=rfl,
      private_minimum:=private_of_least M.least cover minlt,same_count:=(u 0).property,
      gap_cap:=DiskCovering.N30.Lower.Classification.OwnerWindows.actual_gap D hU,above_minimum:=minlt,root:=v,at_origin:=center,deep:=deep,
      autonomous:=aut,block_size:=bound,
      critical:=fun hN=>critical_two_deep D hU hN (by have hm : D.m = M.count := (u 0).property; omega) v center deep }
  exact ⟨N,rfl,congrFun sameSites,actual⟩

theorem sixteen_strict (hn : M.count≤30) : 16≤(strictOwners M.minimizer).card := by
  obtain ⟨N,num,_,boundary⟩:=retrace M hn
  have f:=(owner_budget N.diagram (N.diagram.rho_lt.trans radius_lt_upperRadius)).1
  by_contra! small
  exact B15.PositiveCells.excluded N (by omega) (by simpa only [num] using hn)

end
end DiskCovering.N30.Lower.Classification.OwnerOpening
