module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullExit
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open Unmarked.ZeroTaxPhysical Energy.Schur.Exact.HermitianSchur B16.TwoFiveStars
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {k : Nat} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm whole in
theorem excluded (sz : k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) (q : Motion k) (w : Code k)
    (mesh : Mesh M P hk hb q w) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (sameWord : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r=true)
    (geom : genuine (k:=k) r) (soft : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch.labeled r k) (tip : trueTip M P hk hb q r)
    (b : ((r.baseTax:ℝ)/r.taxUnit)≤∑f∈paidBase M,tax M.diagram.rho f)
    (h : ((r.collarTax:ℝ)/r.taxUnit)≤∑f∈paidCollar M P,tax M.diagram.rho f)
    (inside : Fin 13→Fin M.diagram.m) (shell : ∀j : Fin k,inside (j.val:Fin 13)=P.vertex (receiver hk q j))
    (fs : List Triangle) (core : trueCore M inside fs) (live : valid k r fs=true) : False:=by
  obtain ⟨data,price⟩:=Bool.and_eq_true_iff.mp live
  obtain ⟨room,flat⟩:=of_decide_eq_true data
  have net:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.same sameWord ▸ mesh
  have size:k≤13:=by omega
  let narrow:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb q r net geom tip
  let full:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.chart M P hk hb q r net geom tip inside size shell fs core room
  let z:=point D hb full
  let t:=point D hb narrow
  have same : ∀i∈legs k,z i=t i:=common M P hk hb q r net geom tip inside size shell fs core room
  have floor:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea.price_floor M P hk hb q r net geom tip hm one
  have pinTerms : contained k Unmarked.ZeroCapRows.objective:=by rcases sz with rfl|rfl <;> decide
  obtain ⟨_,_,_,_,limit,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp price).1
  have actual:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit.charges M P hk hb q r net geom tip sz hm whole S one low soft limit b h
  apply DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.soundOn k (DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.shape k r fs) r price z
    (fun _ em=>rods D hb full (Leaves.K9.LeafNineArea.original_radius M) em) (pin_unit D hb full) _
    ((eval_on k z t same _ pinTerms).symm ▸ floor)
  intro row containedIn
  rw [eval_on k z t same _ (flat row containedIn)]
  exact actual row containedIn

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullExit
