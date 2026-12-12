module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.Tips.Ear10TipsBank
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBank
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.Tips.Ear10TipsBank
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Tips.Ear11TipsBank

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
set_option maxRecDepth 60000 in
theorem ten : Certificates.Ten.Tips.Ear10TipsBank.bank.val.length=453 ∧ Certificates.Ten.Tips.Ear10TipsBank.bank.val.all (geometry (k:=10))=true:=by native_decide
set_option maxRecDepth 60000 in
theorem eleven : Certificates.Eleven.Tips.Ear11TipsBank.bank.val.length=4087 ∧ Certificates.Eleven.Tips.Ear11TipsBank.bank.val.all (geometry (k:=11))=true:=by native_decide

variable {k : Nat} [NeZero k]
def relative (p q : Motion k) : Motion k :=
  ⟨if p.back then p.start-q.start else q.start-p.start,xor p.back q.back⟩
theorem relabel (p q : Motion k) (j : Fin k) : q.site j=p.site ((relative p q).site j):=by
  cases a:p.back <;> cases b:q.back <;> simp [relative,Rings.RingMesh.Motion.site,a,b] <;> abel

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm whole in
theorem necessary (sz : k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p : Motion k) {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
    (atlas : TrueAtlas k fs) (q : Motion k) (w : Code k) (mesh : Mesh M P hk hb q w) :
    (if k=10 then DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.accepted Certificates.Ten.Tips.Ear10TipsBank.bank.val fs (relative p q) w
      else DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.accepted Certificates.Eleven.Tips.Ear11TipsBank.bank.val fs (relative p q) w)=false := by
  rcases sz with rfl|rfl
  · simpa only [ite_true] using DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.forbidden M P hk hm hb whole (Or.inl rfl) S one low
      Certificates.Ten.Tips.Ear10TipsBank.bank ten.2 p (relative p q) q (relabel p q) N atlas w mesh
  · simpa only [show ¬(11:Nat)=10 by decide,ite_false] using DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.forbidden M P hk hm hb whole (Or.inr rfl) S one low
      Certificates.Eleven.Tips.Ear11TipsBank.bank eleven.2 p (relative p q) q (relabel p q) N atlas w mesh

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips
