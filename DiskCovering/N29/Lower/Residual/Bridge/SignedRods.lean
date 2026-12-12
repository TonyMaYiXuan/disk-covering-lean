module

public import DiskCovering.N29.Lower.Residual.Bridge.SignedData
public import DiskCovering.N29.Lower.Residual.Bridge.RealBank
public import DiskCovering.N29.Lower.Residual.Twelve.AnglePrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph Twelve.Receiver.BridgeLeaf.Angles DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
open scoped BigOperators Classical
noncomputable section

abbrev Key := Fin 1997
def addresses := (Exact.Certificate.PackedData.decode addressRaw).getD #[]
def kinds := (Exact.Certificate.PackedData.decode typeRaw).getD #[]
def address (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) := addresses.getD i.val (-2)
def sourceKind (i : Key) := kinds.getD i.val 0
def family (i : Key) := if sourceKind i=2 ∨ sourceKind i=3 then Kind.cubic else Kind.quartic
def original (i : Key) (j : Fin 124) : ℤ :=
  let block := ((coinBlocks[i.val/16]?).bind Exact.Certificate.PackedData.decode).getD #[]
  block.getD (124*(i.val%16)+j.val) 0
def legs (i : Key) : Weights := Vector.ofFn fun e => (original i ⟨e.val,by omega⟩).toNat
def project (k : Kind) (t : Tuple k) : _root_.Sym Anchor (Twelve.Receiver.BridgeLeaf.Angles.degree k) := _root_.Sym.ofVector ⟨List.ofFn t,by simp⟩
def coefficient (k : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℤ) (t : _root_.Sym Anchor (Twelve.Receiver.BridgeLeaf.Angles.degree k)) := ∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,
  2*(w p:ℚ)*Twelve.Receiver.BridgeLeaf.Angles.price k (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p) ((t.val.map fun i => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p i).toNat).sum)
theorem project_eq (k : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℤ) (t : Tuple k) :
    coefficient k w (project k t)=Twelve.Receiver.BridgeLeaf.Angles.termQ k w t := by
  simp [coefficient,project,Twelve.Receiver.BridgeLeaf.Angles.termQ,Twelve.Receiver.BridgeLeaf.Angles.count,_root_.Sym.ofVector,Multiset.map_coe,List.map_ofFn,
    List.sum_ofFn,Function.comp_def]
def subtest (kind : Kind) (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : Key) :=
  let g := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i
  let t := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table g
  let w := legs k
  let a := terminal t w
  decide ((triples g).length=28 ∧ ∀ j,row (t.get j)∈centers g) &&
    (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 55 (cert t w a) &&
    decide ((∀ p,0≤keep a p) ∧ ∀ seq : _root_.Sym Anchor (Twelve.Receiver.BridgeLeaf.Angles.degree kind),
      limit w+1≤coefficient kind (keep a) seq))

def second (k : Key) := match family k with | .cubic => Kind.quartic | _ => Kind.cubic
def test (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : Key) := subtest (family k) i k || subtest (second k) i k

attribute [local irreducible] terminal

private theorem paid (kind : Kind) {r : ℝ} (id : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : Key) (B : ChargePlacement (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt id) r)
    (ok : subtest kind id k=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  let t := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt id)
  let w := legs k
  let a := terminal t w
  unfold subtest at ok
  obtain ⟨shape,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨net,price⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨non,cost⟩ := of_decide_eq_true price
  have bound := network_budget B t w a (of_decide_eq_true shape).2 net hr hu
  have floor := Twelve.Receiver.BridgeLeaf.Angles.total kind (keep a) (limit w) (fun _ => 0) non
    (fun p hp => by simp [keep,hp])
    (fun t => by simpa only [add_zero,project_eq] using cost (project kind t))
    (fun y _ sum => by simp [DiskCovering.Energy.Simplex.QuarticSimplex.average_const y sum]) _ B.order
  exact floor.not_ge bound

theorem exclude {r : ℝ} (id : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : Key) (B : ChargePlacement (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt id) r)
    (ok : test id k=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  rcases Bool.or_eq_true_iff.mp ok with first|other
  · exact paid _ id k B first hr hu
  · exact paid _ id k B other hr hu

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
