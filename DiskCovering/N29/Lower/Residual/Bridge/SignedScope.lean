module

public import DiskCovering.N29.Lower.Residual.Bridge.SignedRods
public import DiskCovering.N29.Lower.Residual.Bridge.AreaAll
meta import DiskCovering.N29.Lower.Residual.Bridge.SignedRods
meta import DiskCovering.N29.Lower.Residual.Bridge.AreaAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow Twelve.Receiver.BridgeLeaf.EnergyRow
open scoped Classical
noncomputable section

def inBank (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) := 0≤address i ∧ (address i).toNat<1997
instance (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) : Decidable (inBank i) := by unfold inBank;infer_instance

def routed := (List.finRange 8204).all (fun i => if DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.signed i then
  decide (inBank i ∨ ∃ a : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.Id,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.src a=i) else true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem routes : routed=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
def Outstanding (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) :=
  ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id,∃ k : Key,∃ g : Run→ℕ,∃ f : Bool,address i=k.val ∧ test i k=false ∧
    sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i ∧ «matches» g f=true ∧ ∃ R : Physical D x g,∃ L : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Central R f Q,
    ((∃ p b u swap,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Fits L p b u swap) ∧ (∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2)) ∨
      ∀ p b u swap,∃ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.trueFace L p b u swap j∉onBlock D.labels.1 Q

theorem remaining {Q : Finset (Fin n)} {x : Fin n} (S : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.Unpaid D Q x)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : Outstanding D Q x := by
  obtain ⟨i,g,f,sg,noA,src,mirror,R,L,top⟩ := S
  have verdict := List.all_eq_true.mp routes i (List.mem_finRange _)
  rw [ite_eq_left sg] at verdict
  have b := (of_decide_eq_true verdict).resolve_right (by rintro ⟨a,eq⟩;exact noA a eq.symm)
  let k : Key := ⟨(address i).toNat,b.2⟩
  have id : address i=k.val := (Int.toNat_of_nonneg b.1).symm
  by_cases cheap : test i k=true
  · obtain ⟨z⟩ := charge_placement R f mirror
    rw [src] at z
    exact (exclude i k z cheap hr hu).elim
  · exact ⟨i,k,g,f,id,(by cases e : test i k <;> simp_all),src,mirror,R,L,top⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
