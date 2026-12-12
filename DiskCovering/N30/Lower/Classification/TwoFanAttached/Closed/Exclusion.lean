module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Data
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Obstruction

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

def transfer (F : Priced 16 12 false) (h : F.otherPrice≤F.shellPrice) :
    Priced 17 11 false where
  span := F.span
  inner := F.inner
  annulus := F.annulus
  boundary := F.boundary
  inner_sound := F.inner_sound
  annulus_sound := F.annulus_sound
  boundary_sound := F.boundary_sound
  otherPrice := F.otherPrice
  shellPrice := F.shellPrice
  outer_checked := F.outer_checked
  shell_checked := F.shell_checked
  extra_checked := F.extra_checked
  inner_target := F.inner_target
  field_target := F.field_target
  boundary_target := F.boundary_target
  inner_misses := F.inner_misses
  field_misses := F.field_misses
  total := by have gap := F.total; omega

/-- In a physical 29-site diagram of either owner count, a root block
containing all twelve or thirteen interior sites has more than one deep site. -/
theorem singleton {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29)
    (hb : M.diagram.B=16 ∨ M.diagram.B=17)
    (hall : originalBlock M.root=interiorSites M.diagram.center)
    {z : Fin M.diagram.m} (hz : deepSites M.diagram.center={z}) : False := by
  let D:=M.diagram
  have ht:=boundary_card_add_interior_card D.center
  rw [←D.boundary.count_eq_boundary_card,←hall] at ht
  change M.diagram.B + (originalBlock M.root).card = M.diagram.m at ht
  have inh : z∈deepSites D.center := by rw [hz]; simp
  have inside : z∈originalBlock M.root := hall.symm ▸ (Finset.mem_sdiff.mp inh).1
  have shell (i : Fin D.m) (hi : i∈originalBlock M.root) (ne : i≠z) : i∈shellSites D.center := by
    by_contra hs
    have h : i∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root hi,hs⟩
    rw [hz,Finset.mem_singleton] at h
    exact ne h
  have full : false = false → interiorSites M.diagram.center ⊆ originalBlock M.root := by
    intro _ _ hi
    rw [hall]
    exact hi
  rcases hb with h | h
  · apply charged M (o:=16) (s:=12) (allow:=false) _ (by omega) (by omega) full z inside shell
    intro u hu
    obtain ⟨F,hF,_⟩:=exists_family hu
    exact ⟨F,hF⟩
  · apply charged M (o:=17) (s:=11) (allow:=false) _ (by omega) (by omega) full z inside shell
    intro u hu
    obtain ⟨F,hF,ordered⟩:=exists_family hu
    exact ⟨transfer F ordered,hF⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed
