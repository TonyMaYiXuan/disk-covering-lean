module

public import DiskCovering.N23.Lower.Residual.R1.SharedCapEnd
public import DiskCovering.N23.Lower.Classification.R1CapCompression

@[expose] public section

/-! A repeated selected owner on a genuine cap endpoint produces a
zero fan next to its unit base. The seventeen original collar sources
therefore exclude this case for every selected normal/ear role. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedSharedEndpoint

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section
variable {D : StrictVoronoiCover} (E : D.B14Ear)

def unitFrame (hs : D.centralShell.card = 8)
    (hq : D.outsideCentral.card = 0)
    (hunit : D.fanLength (E.baseFan hq) = 1) : SharedCapEndFrame E where
  shell := hs
  outside := hq
  base := E.baseFan hq
  unit := hunit
  first := by
    have hk : (E.baseOffset hq).val = 0 := by
      have h := (E.baseOffset hq).isLt
      simp only [hunit] at h
      omega
    have he : (E.baseOffset hq).castSucc = (0 : Fin (D.fanLength (E.baseFan hq)+1)) :=
      Fin.ext hk
    have h := E.basePosition_spec hq
    rwa [he] at h

theorem unit_of_two_selected (S : OriginStar D) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card = 0)
    (hj : ((selectedUsedOwners D S hz) ∩ E.capIndices).card = 2) :
    D.fanLength (E.baseFan hq) = 1 := by
  have hb := E.baseFan_bounds hq
  by_contra hne
  have ht : 2 ≤ D.fanLength (E.baseFan hq) := by omega
  have h := b14_baseFan_cap_selected_le_one D S E hz hq ht
  rw [Finset.inter_comm,hj] at h
  omega

theorem selected_cap_endpoint (S : OriginStar D) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card = 0) (c : Charge D S)
    (hc : chargeOwner D S hz c ∈ E.capIndices) :
    chargeOwner D S hz c = E.index 0 ∨ chargeOwner D S hz c = E.index 2 := by
  rcases (show chargeOwner D S hz c = E.index 0 ∨
      chargeOwner D S hz c = E.index 1 ∨ chargeOwner D S hz c = E.index 2 by
    simpa only [Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton] using hc) with h | h | h
  · exact Or.inl h
  · exact (E.tip_ne_support hq (chargeEdge D S hz c) h.symm).elim
  · exact Or.inr h

theorem selected_collision_cap_excludes (S : OriginStar D) (hz : ShellNeighbors D S)
    (hs : D.centralShell.card = 8) (hq : D.outsideCentral.card = 0)
    (hj : ((selectedUsedOwners D S hz) ∩ E.capIndices).card = 2)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d)
    (hc : chargeOwner D S hz c ∈ E.capIndices) : False := by
  let F := unitFrame E hs hq (unit_of_two_selected E S hz hq hj)
  have hend := selected_cap_endpoint E S hz hq c hc
  rcases selected_collision_zero_b14 D S hz E.boundary hq hne he with h | h
  · have hz₀ : D.fanLength (chargeEdge D S hz d) = 0 := by
      rw [h.2]
      exact h.1
    apply DiskCovering.N23.Lower.Residual.R1.SharedCapEnd.excludes_shared_endpoint F (chargeEdge D S hz d) hz₀
    change chargeOwner D S hz d = E.index 0 ∨ chargeOwner D S hz d = E.index 2
    rw [←he]
    exact hend
  · have hz₀ : D.fanLength (chargeEdge D S hz c) = 0 := by
      rw [h.2]
      exact h.1
    exact DiskCovering.N23.Lower.Residual.R1.SharedCapEnd.excludes_shared_endpoint F (chargeEdge D S hz c) hz₀ hend

end
end DiskCovering.N23.Lower.Residual.R1.CappedSharedEndpoint
