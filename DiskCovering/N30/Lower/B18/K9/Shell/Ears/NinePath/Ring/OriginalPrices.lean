module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges.Catalog
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.CutPositions

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry
open scoped Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable (C : Slots M P whole A)

theorem common_radius (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) :
    outerRadius M.diagram C.owner≤3.805:=by
  obtain ⟨z,_,unique,rad⟩:=double_shared M hm hb two A
  have member : C.owner∈DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common M.diagram A.i A.j:=by
    have h:=C.touch
    rcases h with ⟨a,e⟩|⟨a,e⟩ <;> simp [DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ends,e,a]
  rw [unique,Finset.mem_singleton] at member
  have q : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ,upperRadius]
  change length (M.diagram.center (O M.diagram C.owner))/upperRadius≤3.805
  rw [member];rw [q] at rad
  linarith only [rad, show length (M.diagram.center (O M.diagram z)) / upperRadius =
    1 / upperRadius * length (M.diagram.center (O M.diagram z)) by ring]

/-- Both directions are paid on the same physical port. A common-radius
flag can be used only when this endpoint is the actual shared ear owner. -/
def Charges : Prop:=∀s j (r : Edges.Row),r∈Edges.bank.val →
    let D:=M.diagram
    let u:=Classification.EighteenFan.OuterPairs.left M P whole s j
    let v:=Classification.EighteenFan.OuterPairs.right M P whole s j
    let p:=r.p
    r.cut=decide (jump M P whole s j=2) →
    ((r.l=true → u=C.owner) → (r.r=true → v=C.owner) →
      (p.slope:ℝ)*turn D u v-DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D u v-(p.first:ℝ)*eta D u v-(p.last:ℝ)*eta D v u-
        (p.side:ℝ)*square D u v≤(p.cap:ℝ)) ∧
    ((r.l=true → v=C.owner) → (r.r=true → u=C.owner) →
      (p.slope:ℝ)*turn D u v-DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D u v-(p.last:ℝ)*eta D u v-(p.first:ℝ)*eta D v u-
        (p.side:ℝ)*square D u v≤(p.cap:ℝ))

theorem original_prices (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) : Charges C:=by
  let D:=M.diagram
  have rad:=common_radius C hm hb two
  dsimp only [Charges]
  intro s j r member cut
  have e:=ports M P whole span s j
  dsimp only at e
  rw [←cut] at e
  constructor
  · intro L R
    exact Edges.paid r member e (fun h=>(L h).symm ▸ rad) (fun h=>(R h).symm ▸ rad)
  · intro L R
    have pay:=Edges.paid r member e.mirror (fun h=>(L h).symm ▸ rad) (fun h=>(R h).symm ▸ rad)
    linarith only [pay]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
