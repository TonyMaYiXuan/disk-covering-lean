module

public import DiskCovering.N30.Lower.B18.OneDeep.Data
public import DiskCovering.N30.Lower.Classification.OriginalShape
public import DiskCovering.N30.Lower.Classification.B17Profile.InnerOverlap

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

theorem singleton_excluded {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (hall : originalBlock M.root=interiorSites M.diagram.center)
    {z : Fin M.diagram.m} (hz : deepSites M.diagram.center={z}) : False := by
  let D:=M.diagram
  have ht:=owner_partition D
  rw [←hall] at ht
  have hi : z∈deepSites D.center := by rw [hz]; simp
  have inside : z∈originalBlock M.root := hall.symm ▸ (Finset.mem_sdiff.mp hi).1
  have shell (i : Fin D.m) (h : i∈originalBlock M.root) (ne : i≠z) : i∈shellSites D.center := by
    by_contra bad
    have mem : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root h,bad⟩
    rw [hz,Finset.mem_singleton] at mem
    exact ne mem
  dsimp only [D] at ht
  apply Classification.TwoFanAttached.charged M (o:=18) (s:=11) (allow:=false) _ (by omega) (by omega)
    (fun _ => hall.ge) z inside shell
  intro u hu
  obtain ⟨F,hF,_⟩:=exists_family hu
  exact ⟨F,hF⟩

/-- These are the two actual K,d pairs on the original B18 rim of any remaining competitor. -/
theorem physical {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    ∃ P,Classification.OriginalShape.Shape M P ∧ originalBlock M.root=interiorSites M.diagram.center ∧
      ((P.size=9 ∧ (deepSites M.diagram.center).card=3) ∨
       (P.size=10 ∧ (deepSites M.diagram.center).card=2)) := by
  obtain ⟨P,S,hall,H⟩:=Classification.OriginalShape.eighteen_30 M hm hb
  rcases H with H|H|⟨_,single⟩
  · exact ⟨P,S,hall,Or.inl H⟩
  · exact ⟨P,S,hall,Or.inr H⟩
  · obtain ⟨z,hz⟩:=Finset.card_eq_one.mp single
    exact (singleton_excluded M hm hb hall hz).elim

/-- Both actual deep disks in a ten-shell B18 diagram intersect.
Their centers must separately lie below the shell-radius floor. -/
theorem two_physical {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    {x y : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y}) :
    length (M.diagram.center x)<1-3*M.diagram.rho ∧ length (M.diagram.center y)<1-3*M.diagram.rho ∧
    length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho := by
  obtain ⟨_,_,all,_⟩:=physical M hm hb
  have cc:=owner_partition M.diagram
  rw [←all] at cc
  have low:=Classification.B17Profile.SeventeenProfile.low_of_priced M (o:=18) (s:=11) (by
    intro u hu
    obtain ⟨F,hF,_⟩:=exists_family hu
    exact ⟨F,hF⟩) (by omega) (by omega) all deep
  exact ⟨low.1,low.2,Classification.B17Profile.SeventeenProfile.two_disks_meet_of_low M deep low⟩

end
end DiskCovering.N30.Lower.B18.OneDeep
