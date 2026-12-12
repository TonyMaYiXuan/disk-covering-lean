module

public import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.BareShort.EarTenBareShort

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan
open Rings.RingMesh Caps.MarkedCapMarket Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows Leaves.K9.LeafNineTariff
open Unmarked.Model.ZeroBoxRows Unmarked.ZeroTaxPhysical DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree DiskCovering.N30.Lower.B17.BareCollar
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock

def fsAt (fs : Cells) (s : Motion 10) := Caps.MarkedCapFrames.faces fs s (Caps.MarkedCapFrames.best fs s)
def number (s : Motion 10) := 2*s.start.val+s.back.toNat
def locator (m : Fin 1976) (fs : Cells) (ts : List Triangle) :=
  let ms:=(Unmarked.ZeroMarket.rotations 10).filter (fun s=>fsAt fs s==ts)
  20*m.val+(ms.map number).foldl min 20

def geometry (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) := DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=10) r && decide (r.tip=0)
def short (b h : ℚ) (w : Code 10) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) := DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r &&
  decide ((r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h)

noncomputable section
open scoped Classical BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk:P.size=10)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm whole in
theorem spent (S : Classification.OriginalShape.Shape M P) (one:ears D=1) (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p q : Motion 10) {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p fs inside) (atlas : TrueAtlas 10 fs)
    (w : Code 10) (mesh : Mesh M P hk hb q w)
    (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (ok : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check 10 r=true) (g : geometry r=true)
    (h : short (debit (bare (find 10 fs)).val) (joint (find 10 fs)) w r=true) : False:=by
  obtain ⟨hit,prices⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨b,j⟩:=of_decide_eq_true prices
  obtain ⟨geometry,no⟩:=Bool.and_eq_true_iff.mp g
  obtain ⟨source,soft⟩:=of_decide_eq_true geometry
  have none:=of_decide_eq_true no
  have typ:DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip M P hk hb q r:=by simp [DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip,MarkedEarRows.Price.tipFaces,none]
  have costs:=Unmarked.ZeroTaxPhysical.pay M P hk p N atlas (by decide)
  have bt:((r.baseTax:ℝ)/r.taxUnit)≤(debit (bare (find 10 fs)).val:ℝ):=by simpa using (Rat.cast_le (K:=ℝ)).mpr b
  have jt:((r.collarTax:ℝ)/r.taxUnit)≤(joint (find 10 fs):ℝ):=by simpa using (Rat.cast_le (K:=ℝ)).mpr j
  exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit.excluded M P hk hb q r (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.same hit ▸ mesh) source typ
    (Or.inl rfl) hm whole S one low soft ok (bt.trans costs.1) (jt.trans costs.2)

end
end DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan
