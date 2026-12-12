module

public import DiskCovering.N28.Lower.B16.LowDegree.NineCore.Incidences

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.NineCore
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading
abbrev Node := Fin 12

structure Entry where
  graph : Graph
  source : Nat
  blockIdx : Nat
  rowIdx : Nat
  permutation : Nat

def readEntry : Exact.Certificate.CompactData.Reader Entry := fun c => do
  let (e,c)←Exact.Certificate.CompactData.readNat c
  let (d,c)←Exact.Certificate.CompactData.readNat c
  let (m,c)←Exact.Certificate.CompactData.readNat c
  let (j,c)←Exact.Certificate.CompactData.readNat c
  let (b,c)←Exact.Certificate.CompactData.readNat c
  let (r,c)←Exact.Certificate.CompactData.readNat c
  let (p,c)←Exact.Certificate.CompactData.readNat c
  let g:Graph:=⟨Fin.ofNat 512 e,Fin.ofNat 8 d,List.ofFn (fun i:Shell=>Fin.ofNat 8 (m/8^i.val))⟩
  let ordinal := 192*b+r
  return (⟨g,j,ordinal/128,ordinal%128,p⟩,c)

def readEntries (payload : Exact.Certificate.CompactData.Payload) := (Exact.Certificate.CompactData.parse payload (Exact.Certificate.CompactData.readList readEntry)).getD []

def Entry.node (t : Entry) (v : Site) : Node := if v.val<41 then Fin.ofNat 12 (v.val-32)
  else ⟨9+(t.permutation/3^(v.val-41))%3,by omega⟩

def Graph.adj (g : Graph) (i j : Node) : Bool :=
  if hi : i.val<9 then
    if hj : j.val<9 then ss g.ear ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else bit (NineCore.masks g.masks ⟨i.val,hi⟩) ⟨j.val-9,by omega⟩
  else if hj : j.val<9 then bit (NineCore.masks g.masks ⟨j.val,hj⟩) ⟨i.val-9,by omega⟩
    else ds g.deep ⟨i.val-9,by omega⟩ ⟨j.val-9,by omega⟩

def inside (v : Site) : Prop := 32≤v.val ∧ v.val<44
instance (v : Site) : Decidable (inside v) := by unfold inside; infer_instance

def Entry.extra (t : Entry) : Charge→Bool
  | .face a b c _ _ _ _ => decide (inside a ∧ inside b ∧ inside c ∧
      t.graph.adj (t.node a) (t.node b)=true ∧ t.graph.adj (t.node b) (t.node c)=true ∧
      t.graph.adj (t.node c) (t.node a)=true)
  | _ => false

def fullKey (w : List Nat) (j : Nat) :=
  let digits:=w.foldl (fun a b => 256*a+48+b) (ascii "full:")
  (digits*256^2+ascii "ng")*256^(toString j).length+ascii (toString j)

def Entry.valid (w : List Nat) (e : Entry) : Bool := (DiskCovering.N28.Lower.B16.LowDegree.Marked9.blocks[e.blockIdx]?).any fun b =>
  (b.2.rows[e.rowIdx]?).any fun r => r.key==fullKey w e.source &&
    r.charges.all (fun q => DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w q || e.extra q)

structure Bank where
  spec : Spec
  entries : List Entry

def Bank.check (B : Bank) :=
  DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots B.spec.word &&
  decide (∀ i:Shell,i∉B.spec.free → (⟨i,0⟩:DiskCovering.N28.Lower.B16.LowDegree.LocalPort.Port 9)∈B.spec.bans) &&
  B.entries.all (Entry.valid B.spec.word) &&
  decide ((leaves B.spec).mergeSort (fun x y=>decide (x.number≤y.number))=
    (B.entries.map Entry.graph).mergeSort (fun x y=>decide (x.number≤y.number)))

theorem Bank.good {B : Bank} (h : B.check=true) : DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots B.spec.word=true ∧
    (∀ i:Shell,i∉B.spec.free → (⟨i,0⟩:DiskCovering.N28.Lower.B16.LowDegree.LocalPort.Port 9)∈B.spec.bans) ∧
    (∀ e∈B.entries,e.valid B.spec.word=true) ∧ ∀ g∈leaves B.spec,∃ e∈B.entries,e.graph=g := by
  simp only [Bank.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,fun g hg=>?_⟩
  have mt : g∈(B.entries.map Entry.graph).mergeSort (fun x y=>decide (x.number≤y.number)) := h.2 ▸ List.mem_mergeSort.mpr hg
  exact List.mem_map.mp (List.mem_mergeSort.mp mt)

end DiskCovering.N28.Lower.B16.LowDegree.NineCore
