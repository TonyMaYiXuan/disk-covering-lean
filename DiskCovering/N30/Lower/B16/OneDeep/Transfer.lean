module

public import DiskCovering.N30.Lower.Classification.TwoFanFootprints
public import DiskCovering.N30.Lower.Classification.OwnerRim

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints Classification.PhysicalRim
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def edges {Q : Finset (Fin D.m)} (P : Data D.center Q) (o : Fin D.B) : Finset (Fin P.size) :=
  Finset.univ.filter fun i => owner D P i=o

/-- Twice the transferred share of this physical boundary owner. -/
def share {Q : Finset (Fin D.m)} (P : Data D.center Q) (o : Fin D.B) : ℕ :=
  min 2 (edges D P o).card

theorem edge_count {Q : Finset (Fin D.m)} (P : Data D.center Q) :
    (∑ o,(edges D P o).card)=P.size := by
  simpa [edges] using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
    (f:=owner D P) (fun _ _=>Finset.mem_univ _)).symm

theorem shares_le {Q : Finset (Fin D.m)} (P : Data D.center Q) : (∑ o, share D P o)≤P.size := by
  rw [←edge_count D P]
  exact Finset.sum_le_sum fun _ _=>min_le_right _ _

theorem two_edges {Q : Finset (Fin D.m)} (P : Data D.center Q) {i j : Fin P.size}
    (ne : i≠j) (hit : Fin D.B → Prop) (hi : hit (owner D P i)) (hj : hit (owner D P j)) :
    2≤∑ o,if hit o then share D P o else 0 := by
  classical
  let pay (o : Fin D.B) := if hit o then share D P o else 0
  change 2≤∑ o,pay o
  have mem (v : Fin P.size) : v∈edges D P (owner D P v) := by simp [edges]
  by_cases same : owner D P i=owner D P j
  · have subset : {i,j}⊆edges D P (owner D P j) := by
      intro v hv
      rcases (by simpa using hv : v=i ∨ v=j) with hv | hv
      · rw [hv, ← same]
        exact mem i
      · exact hv.symm ▸ mem j
    have num := Finset.card_le_card subset
    have n₂ : 2≤(edges D P (owner D P j)).card := by simpa [ne] using num
    calc 2 = pay (owner D P j) := by simp [pay,hj,share,min_eq_left n₂]
         _ ≤ _ := Finset.single_le_sum (f:=pay) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
  · have one (v : Fin P.size) (h : hit (owner D P v)) : 1≤pay (owner D P v) := by
      have one := Finset.card_pos.mpr ⟨v,mem v⟩
      simp only [pay,ite_eq_left h,share]
      omega
    have paid : ∑ o∈{owner D P i,owner D P j},pay o≤∑ o,pay o :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
    simp [same] at paid
    exact (Nat.add_le_add (one i hi) (one j hj)).trans paid

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Both rim edges adjacent to the shell disk covering the probe have a
genuine three-radius rod to their own outside supporter. -/
theorem shell_transfer (P : Data M.diagram.center (originalBlock M.root)) {p : Point}
    (target : p∈centralDisk (1-2*M.diagram.rho))
    (miss : ∀ v∈deepSites M.diagram.center,M.diagram.rho^2<sqDist p (M.diagram.center v)) :
    2≤∑ o,if sqDist p (M.diagram.center (M.diagram.boundary.owner o))≤(3*M.diagram.rho)^2
      then share M.diagram P o else 0 := by
  let D:=M.diagram
  obtain ⟨v,hv,rod⟩:=M.autonomous target
  have shell : v∈shellSites D.center := by
    by_contra h
    exact (miss v (Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root hv,h⟩)).not_ge rod
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨hv,shell⟩ :
    v∈Finset.univ.image P.vertex)
  let i:Fin P.size:=(finRotate P.size).symm j
  have next : finRotate P.size i=j := (finRotate P.size).apply_symm_apply _
  have ne : i≠j:= fun he=>P.consecutive_ne D.normalizedCover i (congrArg P.vertex (he.trans next.symm))
  have hit (k : Fin P.size) (hr : sqDist (carrier P k) (D.center v)≤D.rho^2) :
      sqDist p (D.center (D.boundary.owner (owner D P k)))≤(3*D.rho)^2 := by
    rw [owner_id]
    have first:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le D.radius_nonneg rod
    have second:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le D.radius_nonneg hr
    rw [length_vsub_swap (carrier P k) (D.center v)] at second
    have last:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le D.radius_nonneg (carrier_rods D P k).2.2
    have chain:=length_vsub_triangle p (D.center v) (carrier P k)
    have full:=length_vsub_triangle p (carrier P k) (D.center (P.support k))
    have bound : length (vsub p (D.center (P.support k)))≤3*D.rho := by linarith only [first,second,last,chain,full]
    have hdist : length (vsub p (D.center (P.support k))) ^ 2 =
        sqDist p (D.center (P.support k)) := length_sq _
    rw [← hdist]
    exact pow_le_pow_left₀ (length_nonneg _) bound 2
  exact two_edges D P ne _ (hit i (by simpa only [next,hj] using (carrier_rods D P i).2.1))
    (hit j (by simpa only [hj] using (carrier_rods D P j).1))

end
end DiskCovering.N30.Lower.B16.OneDeep
