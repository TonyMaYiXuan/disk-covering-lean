module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTailPhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTailTree
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTailRows Model.ZeroArcPrices DiskCovering.N30.Lower.B17.Unmarked.ZeroBareDecode Leaves.K9.LeafNineTariff Exact.Certificate.CompactStream
open Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart Rings.RingMesh DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Fin.NatCast

inductive Tree where
  | leaf (q : Quote)
  | split (c : Cut) (left right : Tree)

def readArc : Reader Model.ZeroArcPrices.Price:=fun c=>do
  let (i,c)←readNat c;let (j,c)←readNat c
  let (lo,c)←readNat c;let (hi,c)←readNat c
  let (x,c)←readInt c;let (y,c)←readInt c;let (z,c)←readInt c
  let (d,c)←readNat c;let (v,c)←readNat c;let (g,c)←readNat c
  return (⟨i,j,⟨((lo:ℚ)+hi)/2000000,((hi:ℚ)-lo)/2000000,(x:ℚ)/d,(y:ℚ)/d,(z:ℚ)/d,1/(d:ℚ)⟩,v,g==1⟩,c)

def readQuote : Reader Quote:=fun c=>do
  let (t,c)←readNat c
  let (r,c)←readRole c
  let (d,c)←readMany readInt 17 c
  let (b,c)←readMany readNat 17 c
  let (inner,c)←readList readNat c;let (outer,c)←readList readNat c
  let (arcs,c)←readList readArc c
  let mode:=if t=0 then Target.pure else if t=1 then Target.charged else Target.corrected
  return (⟨r,d,b,(inner.map fun i : ℕ=>(i:Fin 13)).toFinset,(outer.map fun i : ℕ=>(i:Fin 13)).toFinset,arcs,mode⟩,c)

def readTree : Reader Tree:=fun c=>do
  let (t,c)←readNat c
  if t=0 then
    let (p,c)←readQuote c
    return (.leaf p,c)
  guard (t=1)
  let (i,c)←readNat c;let (j,c)←readNat c;let (cut,c)←readInt c
  let (a,c)←readQuote c;let (b,c)←readQuote c
  return (.split ⟨i,j,cut⟩ (.leaf a) (.leaf b),c)

def decode (p : Payload):=parse p (readList readTree)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : Exact.Certificate.IndexedBlocks.DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩

def check (m : Fin 1976) (v : List Nat) (B : Table) : Tree→Bool
  | .leaf p=>checked m v B p
  | .split c a b=>check m v (refine B c true) a && check m v (refine B c false) b

def physicalCheck (m : Fin 1976) (v : List Nat) (t : Tree) :=
  decide (Fits 10 v (sourceFaces m) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.ten m)) &&
    check m v (DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.closed (source 10 v (sourceFaces m)).edges) t

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
variable {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {v : List Nat}
variable (K : Whole.Ten.TenLowMount.Installation M P hk three hb whole m f (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode v))

include hm K in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0) (t : Tree)
    (checked : physicalCheck m v t=true) : False:=by
  obtain ⟨geo,yes⟩:=Bool.and_eq_true_iff.mp checked
  have fit:=of_decide_eq_true geo
  let p:=Whole.Ten.TenLowMount.motion f
  let N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three K
  let C:=chart M P hk hb p N fit K.mesh (by decide)
  obtain ⟨x,pins,_,_,bounds⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.physical M.diagram hb C (Leaves.K9.LeafNineArea.original_radius M)
  let build (u : Tree) (b : Table) (onDisk : Bounds b x) (paid : check m v b u=true) : False:=by
    induction u generalizing b with
    | leaf q=>exact DiskCovering.N30.Lower.B17.Unmarked.ZeroTailPhysical.leaf M P hk three hm hb whole K fit S none x pins b onDisk q paid
    | split c a d left right=>
      obtain ⟨ua,ub⟩:=Bool.and_eq_true_iff.mp paid
      rcases either onDisk c with lo|hi
      · exact left _ lo ua
      · exact right _ hi ub
  exact build t _ bounds yes

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTailTree
