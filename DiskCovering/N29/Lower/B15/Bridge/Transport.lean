module

public import DiskCovering.N29.Lower.B15.Bridge.Order
public import DiskCovering.N29.Lower.B15.SignedArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (cross)
open Geometry.Circle (mirror)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort (spin cost)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}
variable {v o : Fin P.size→Fin n}

def area10 (z : Shell→Point) := (∑ i,cross (z i) (z (i+1)))/2
def sign (b : Bool) : ℝ := if b then -1 else 1

theorem area_order (b : Bool) (s : Shell) (z : Shell→Point) :
    area10 (fun i => z (spin b s i))=sign b*area10 z := by
  let e := Equiv.ofBijective (slot b s) ((by decide : ∀ b s,Function.Bijective (slot b s)) b s)
  have ends : ∀ (b : Bool) (s i : Shell),
      (if b then (spin b s i,spin b s (i+1))=(slot b s i+1,slot b s i)
       else (spin b s i,spin b s (i+1))=(slot b s i,slot b s i+1)) := by decide +kernel
  have signed (i : Shell) : cross (z (spin b s i)) (z (spin b s (i+1)))=
      sign b*cross (z (e i)) (z (e i+1)) := by
    have steps := ends b s i
    change _=sign b*cross (z (slot b s i)) (z (slot b s i+1))
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at steps
    · rw [steps.1,steps.2];simp [sign]
    · rw [steps.1,steps.2];dsimp [sign,cross];ring
  have sum := e.sum_comp (fun i => cross (z i) (z (i+1)))
  simp only [area10,signed,←Finset.mul_sum,sum];ring

theorem support_range (ordered : Aligned P hk v o) : Finset.univ.image P.supporter=Finset.univ.image o := by
  obtain ⟨b,s,coords⟩ := ordered
  let e := finCongr hk.symm
  have bj := (by decide : ∀ b s,Function.Bijective (slot b s)) b s
  ext y;simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,found⟩ := bj.2 (e.symm i)
    exact ⟨e k,(coords k).2.trans (by rw [found];simp [support,e])⟩
  · rintro ⟨i,rfl⟩
    exact ⟨e (slot b s (e.symm i)),by simpa [support,e] using (coords (e.symm i)).2.symm⟩

def PaidCycle (_D : PhysicalDiagram d mark r) (hk : P.size=10) (v : Fin P.size→Fin n) :=
  ∀ h : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.H,∀ f : Bool,cost h (fun i : Shell => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (finCongr hk.symm i))))≤r^2

theorem measured_ports (ordered : Aligned P hk v o) (prices : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.Charges D P hk) : PaidCycle D hk v := by
  obtain ⟨b,s,matchEq⟩ := ordered
  intro h f
  let p := fun j => d (boundary P hk j)
  let g := if b then !f else f
  have equivalent (y : Point) : Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f y=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient g y) := by
    cases b <;> cases f <;> simp [g,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror]
  have eq : (fun i : Shell => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (finCongr hk.symm i))))=
      fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient g (p (spin b s i))) := by
    funext i;rw [(matchEq i).1];exact equivalent _
  rw [eq,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.change_cost h (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient g (p i)) b s]
  exact prices h g

theorem measured_area (ordered : Aligned P hk v o) :
    ∃ b : Bool, DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=sign b*area10 (fun i => d (boundary P hk i)) := by
  obtain ⟨b,s,coords⟩ := ordered
  have castArea {k : Nat} (e : k=10) (v : Fin k→Fin n) :
      DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=area10 (fun j : Shell => d (v (finCongr e.symm j))) := by
    subst k
    change (∑ i : Shell,cross (d (v i)) (d (v (finRotate 10 i))))/2=(∑ i : Shell,cross (d (v i)) (d (v (i+1))))/2
    apply congrArg (·/2)
    apply Finset.sum_congr rfl;intro i _
    rw [(by decide : ∀ i : Shell,finRotate 10 i=i+1) i]
  refine ⟨b,?_⟩
  rw [castArea hk v]
  have same : (fun j : Shell => d (v (finCongr hk.symm j)))=fun j => d (boundary P hk (spin b s j)) :=
    funext (fun j => congrArg d (coords j).1)
  rw [same];exact area_order b s (fun i => d (boundary P hk i))

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior
