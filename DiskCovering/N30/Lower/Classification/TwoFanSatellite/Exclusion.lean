module

public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Boundary
public import DiskCovering.N30.Lower.Classification.TwoFanFifteen
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Obstruction

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- A private point for any site outside the autonomous block lies outside
its covered central disk. This applies even to an exterior deep site. -/
theorem outside_far {i : Fin M.diagram.m} (hi : i∉originalBlock M.root) :
    1-3*M.diagram.rho<length (M.diagram.center i) := by
  let D:=M.diagram
  obtain ⟨p,_,near,priv⟩:=D.prepared.private_points i
  have hout : p∉centralDisk (1-2*D.rho) := by
    intro hp
    obtain ⟨j,hj,covered⟩:=M.autonomous hp
    exact (priv j (fun e => hi (e ▸ hj))).not_ge covered
  have far : 1-2*D.rho<length p := by
    by_contra! hle
    apply hout
    change sqNorm p≤(1-2*D.rho)^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg p) hle 2
  have triangle:=length_vsub_triangle p (D.center i) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at triangle
  have leg:=length_le_radius_of_sqDist_le D.radius_nonneg near
  linarith only [far,triangle,leg]

theorem winding (P : Data M.diagram.center (originalBlock M.root)) :
    (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1 := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hsmall : D.rho<1/4 := hU.trans (by norm_num [upperRadius,upperRadiusQ])
  have outside {f : D.Face} (hf : f∈exteriorFaces D.center (originalBlock M.root))
      {i : Fin D.m} (hi : i∈f.val) : D.rho<length (D.center i) := by
    by_cases hQ : i∈originalBlock M.root
    · by_cases hS : i∈shellSites D.center
      · linarith only [shell_far D.covering hS,hsmall]
      · exact False.elim ((Finset.mem_filter.mp hf).2
          (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover M.root hQ hS f hi))
    · linarith only [outside_far M hQ,hsmall]
  let p:=fun i => D.center (P.vertex i)
  have hfar (i : Fin P.size) : D.rho<length (carrier P i) := by linarith [carrier_radius D P i]
  exact (DiskCovering.Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks (finRotate P.size) p (carrier P)
    (fun _=>D.rho) (fun _=>D.radius_nonneg) hfar (fun i=>(carrier_rods D P i).1)
    (fun i=>(carrier_rods D P i).2.1)).trans
    (central_boundary_turn_one D.normalizedCover D.rho_half D.boundary (originalBlock_subset M.root) P
      (fun _ hf _ hi => outside hf hi))

/-- The eleven-site block is excluded for B=15 even when it supports an
entire exterior satellite with its own deep centre. -/
theorem fifteen (hN : M.diagram.m≤30) (hB : M.diagram.B≤15)
    (hc : (originalBlock M.root).card=11) : False := by
  let D:=M.diagram
  let : NeZero D.m := ⟨D.positive.ne'⟩
  let Q:=originalBlock M.root
  let S:=shellSites D.center
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨P⟩:=exists_data_via_filling D.normalizedCover M.root M.deep (fills M) (by omega)
  have hw:=winding M P
  let A:=cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  have h8 : 8≤P.size := by rw [P.size_eq_shell_card]; exact DiskCovering.N30.Lower.Classification.ShellSamples.eight_le A D.covering hU
  have owner_bound : D.B ≤ 19 := hB.trans (by decide)
  have n8 : P.size≠8 := fun e => DiskCovering.N30.Lower.Classification.EightRim.impossible D hU owner_bound P e hw
  have n9 : P.size≠9 := fun e => DiskCovering.N30.Lower.Classification.TwoFanFifteen.nine_impossible P e hU hB hw
  have hr : M.root.val∈Q\S := Finset.mem_sdiff.mpr ⟨origin_mem M.root,M.deep⟩
  have lo:=Finset.card_pos.mpr ⟨_,hr⟩
  have hsum:=Finset.card_inter_add_card_sdiff Q S
  change (Q∩S).card+(Q\S).card=Q.card at hsum
  have he : (Q∩S).card=P.size:=P.size_eq_shell_card.symm
  have hq : Q.card=11:=hc
  have one : (Q\S).card=1 := by omega
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp one
  have hm : z∈Q\S := by rw [hz]; simp
  apply DiskCovering.N30.Lower.Classification.TwoFanAttached.exclude M hN hc z (Finset.mem_sdiff.mp hm).1
  intro i hi hn
  by_contra missing
  have mem : i∈Q\S:=Finset.mem_sdiff.mpr ⟨hi,missing⟩
  rw [hz,Finset.mem_singleton] at mem
  exact hn mem

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
