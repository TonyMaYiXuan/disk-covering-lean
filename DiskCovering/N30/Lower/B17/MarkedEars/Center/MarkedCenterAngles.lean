module

public import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles
open DiskCovering.Geometry.Basic (length)
open Caps.MarkedCapMarket Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical Rings.RingMesh Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical

def triangles (fs:Cells) (s:Motion 11):List Triangle:=Caps.MarkedCapFrames.faces fs s (Caps.MarkedCapFrames.best fs s)
def possible (fs:Cells) (s:Motion 11) (w:Code 11):Bool:=
  let b:=Bare.MarkedBareBox.blank (spelling w)
  let shape:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.shape 11 b (triangles fs s)
  if DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.genuine (k:=11) b ∧ shape.faces.length≤41 then Unmarked.ZeroAngles.possible shape.edges else true

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11)
variable (hb:M.diagram.B=17)
local notation "D" => M.diagram

/-- Every short path in the complete central triangulation and the marked outer ring has
its two physical switch endpoints on this one ordered 17-anchor circle. -/
theorem original (u q s:Motion 11) (sites:∀i,q.site i=u.site (s.site i))
    {fs:Cells} {inside:Fin 13→Fin M.diagram.m} (N:Network M P hk u fs inside)
    (w:Code 11) (H:Mesh M P hk hb q w) (tag:w.ear=some (0,0)):possible fs s w=true:=by
  unfold possible
  dsimp only
  split
  · rename_i ok
    let ds:=Caps.MarkedCapFrames.best fs s
    let b:=Bare.MarkedBareBox.blank (spelling w)
    have eq:b.word=w:=decode_spelling tag
    have shell:=Caps.MarkedCapFrames.shallow M P hk u q s sites N ds (by decide)
    have core:=Caps.MarkedCapFrames.matched M P hk u N s ds
    have tip:DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip M P hk hb q b:=by
      simp [b,Bare.MarkedBareBox.blank,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip,MarkedEarRows.Price.tipFaces]
    have C:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.chart M P hk hb q b (eq.symm ▸ H) ok.1 tip _ (by decide) shell _ core ok.2
    exact Unmarked.ZeroAngles.necessary D hb C (Leaves.K9.LeafNineArea.original_radius M)
  · rfl

end
end DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles
