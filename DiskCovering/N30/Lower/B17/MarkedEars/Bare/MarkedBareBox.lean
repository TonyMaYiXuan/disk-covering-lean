module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapExit
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox
open DiskCovering.Geometry.Basic (length sqNorm)
open Unmarked.Model.ZeroBoxRows Leaves.K9.LeafNineTariff Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical
open Leaves.K9.LeafNineMount Energy.Schur.Exact.HermitianSchur Classification.UnifiedKernels.HermitianBudget
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def blank (ws : List Nat) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price:=⟨ws,0,0,0,0,[],[],[],1⟩
def wires (ts : List Triangle) (b : Box) : List Segment:=
  anchors++(List.range 10).flatMap (rimLegs 10 b)++coreLegs 10 ts++
  [(57,17,1),(57,18,1),(57,19,1),(58,17,1),(58,19,1),(58,34,1)]++
  ((List.range 17).drop 2).flatMap (fanLegs 10 b)

def charge (ts : List Triangle) (b : Box) :=
  (((wires ts b).zip b.weights).map (fun (t,p)=>rodRow (node t.1) (node t.2.1) ((p:ℚ)/1024) ((t.2.2:ℚ)^2)))++
    b.pins.zipIdx.map (fun (v,i)=>pinRow (node i) ((v:ℚ)/2^44))

def check (fs : List Triangle) (b : Box) := decide (b.pins.length=17 ∧ b.weights.length=(wires fs b).length) &&
  Classification.UnifiedKernels.HermitianBudget.check U Ears.EarPartition.target (charge fs b) Unmarked.ZeroCapRows.objective

def mounts (ts : List Triangle) (ws : List Nat) (b : Box) : Bool :=
  let r:=blank ws
  let u:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.shape 10 r ts
  decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.genuine (k:=10) r ∧ u.faces.length≤41) &&
    (wires ts b).all (Unmarked.ZeroPaths.fits u.edges)

theorem priced (fs : List Triangle) (b : Box) (ok : check fs b=true)
    (z : Fin 88→Point) (pin : ∀j : Nat,j<17→sqNorm (z (node j))=1)
    (paths : ∀s∈wires fs b,sqDist (z (node s.1)) (z (node s.2.1))≤(s.2.2:ℝ)^2*(U:ℝ)^2)
    (bill : (Ears.EarPartition.target:ℝ)≤eval z Unmarked.ZeroCapRows.objective) : False:=by
  obtain ⟨data,use⟩:=Bool.and_eq_true_iff.mp ok
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ use z _ bill
  intro r rm
  rcases List.mem_append.mp rm with leg|p
  · obtain ⟨⟨s,w⟩,h,rfl⟩:=List.mem_map.mp leg
    have bound:=paths s (List.of_mem_zip h).1
    simpa [rodRow,Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using bound
  · obtain ⟨⟨w,i⟩,h,rfl⟩:=List.mem_map.mp p
    have cap:=List.mem_zipIdx' h
    have hi:i<17:=by rw [←(of_decide_eq_true data).1];exact cap.1
    exact pin_at_unit _ _ _ _ (pin i hi)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17)
local notation "D" => M.diagram

include hm in
theorem original (ear:ears D=1) (q : Motion 10) (ws : List Nat) (net : Mesh M P hk hb q (blank ws).word)
    (inside : Fin 13→Fin M.diagram.m) (shell : ∀j : Fin 10,inside (j.val:Fin 13)=P.vertex (receiver hk q j))
    (fs : List Triangle) (core : DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.trueCore M inside fs) (b : Box)
    (paid:check fs b=true) (mounted:mounts fs ws b=true) : False:=by
  let r:=blank ws
  obtain ⟨data,paths⟩:=Bool.and_eq_true_iff.mp mounted
  obtain ⟨geom,space⟩:=of_decide_eq_true data
  have tip:DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip M P hk hb q r:=by simp [r,blank,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip,MarkedEarRows.Price.tipFaces]
  let C:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.chart M P hk hb q r net geom tip inside (by decide) shell fs core space
  let short:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb q r net geom tip
  let z:=point D hb C
  have same:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.common M P hk hb q r net geom tip inside (by decide) shell fs core space
  have goal:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea.price_floor M P hk hb q r net geom tip hm ear
  have remit:DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.contained 10 Unmarked.ZeroCapRows.objective:=by decide
  apply priced fs b paid z (pin_unit D hb C) _ ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.eval_on 10 z (point D hb short) same _ remit).symm ▸ goal)
  intro s hs
  apply Unmarked.ZeroPaths.square _ z (fun e em=>rods D hb C (Leaves.K9.LeafNineArea.original_radius M) em)
  exact List.all_eq_true.mp paths s hs

end
end DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox
