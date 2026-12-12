module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeElevenTaxes
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenTail
open Rings.RingMesh Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical Caps.MarkedCapMarket
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Fin.NatCast

def narrow (t : Leaves.K9.LeafNineTariff.Triangle) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout.Triangle:=(t.1,t.2.1,t.2.2)
def oriented (fs : Cells) (s : Motion 11) := (Caps.MarkedCapFrames.faces fs s (Caps.MarkedCapFrames.best fs s)).map narrow

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hm:M.diagram.m=30) (hb:M.diagram.B=17)
local notation "D" => M.diagram

include hm in
theorem excluded (one:ears D=1) (u q s : Motion 11) (sites:∀j,q.site j=u.site (s.site j))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk u fs inside)
    (w : Code 11) (mesh:Mesh M P hk hb q w) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid w (oriented fs s)=false:=by
  cases paid:DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search w (oriented fs s) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSharedQuotes.candidates w) with
  | none=>simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid,paid,Option.isSome_none]
  | some p=>
    exfalso
    let ds:=Caps.MarkedCapFrames.best fs s
    let inside':=Caps.MarkedCapFrames.numbered M s ds inside
    let ts:=((oriented fs s).map DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout.triangleSet).toFinset
    have core:∀t∈ts,∃f:M.diagram.Face,f.val=t.image inside' := by
      intro t tm
      obtain ⟨a,ma,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp tm)
      obtain ⟨v,vm,rfl⟩:=List.mem_map.mp ma
      obtain ⟨_,f,eq⟩:=Caps.MarkedCapFrames.matched M P hk u N s ds v vm
      exact ⟨f,by simpa only [inside',narrow,Unmarked.ZeroLocal.names,DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout.triangleSet,Finset.image_insert,Finset.image_singleton] using eq⟩
    have valid:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search_sound paid
    have shell:=Caps.MarkedCapFrames.shallow M P hk u q s sites N ds (by decide)
    exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod.physical_by M P hk hb q inside' hm one ts core shell w mesh
      (DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout.state w (oriented fs s) 1024 p.1 DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram.grid p.2) valid
      (DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout.atRow w (oriented fs s)) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout.always_good _ _ fun t h=>
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,h,rfl⟩)) (fun _ _=>rfl)

end
end DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenTail
