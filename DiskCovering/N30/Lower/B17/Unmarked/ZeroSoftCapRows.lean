module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroSoftCapRows
open DiskCovering.Geometry.Basic (length)
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
open Classification.UnifiedKernels Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

structure Price where
  rate : Rate
  /-- All switch multipliers use both actual equal owner legs. -/
  reflected : List Nat
def role (a : Price) : Role:=⟨a.rate.weights,[0,0]++a.reflected⟩

def rows (a : Price) :=
  let r:=a.rate
  (((shape 11 r).edges.drop 34).zip (r.weights.drop 34)).map (fun (e,p)=>rodRow (node e.1) (node e.2) (mass p) 1)++
  r.pins.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^44))++
  ((blocks 11 r).zip r.prices).map (fun (b,p)=>⟨b.1,mass p,0,b.2,false⟩)++
  (List.range 17).map (mixedRow 11 r.widths (role a))

def accepted (a : Price):=
  decide (chartOK 11 a.rate ∧ DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.switchChart 11 a.rate ∧ a.rate.pins.length=17) &&
    Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (rows a) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

def read : Reader Price:=fun c=>do
  let (r,c)←DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks.readAt 1 c
  let (x,c)←readMany readNat 17 c
  return (⟨r,x⟩,c)
def decode (p : Payload):=parse p (readList read)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hb hm in
theorem excludes (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    {p : Rings.RingMesh.Motion 11} {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) (atlas : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.TrueAtlas 11 fs)
    {w : Rings.RingMesh.Code 11} (sync : Rings.RingMesh.Synchronized M P hk p whole w) (s : Rings.RingMesh.Motion 11)
    (a : Price) (fit : fits fs w s a.rate) (ok : accepted a=true) : False:=by
  let r:=a.rate
  let m:=after p s
  have net:=reframe M P hk hb whole p s sync hm none r fit.1
  have caps:RawCaps M P hk m r:=by
    intro t mt
    obtain ⟨f,fm,eq⟩:=N.original (lift s t) (fit.2.1 t mt)
    refine ⟨f,fm,?_⟩
    rw [eq];simp only [lift,Finset.image_insert,Finset.image_singleton,N.shallow,capSites,Model.ZeroFaceSign.vertex,
      Rings.RingMesh.receiver,m,after_site]
  obtain ⟨sizes,paid⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,switches,pins⟩:=of_decide_eq_true sizes
  let C:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb m net valid caps
  let z:=point D hb C
  have q:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N atlas (by decide)
  have base:((r.baseTax:ℚ)/10000:ℝ)≤(DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.find 11 fs)).val:ℝ):=by
    exact_mod_cast fit.2.2.1
  have collar:((r.collarTax:ℚ)/10000:ℝ)≤(DiskCovering.N30.Lower.B17.BareCollar.joint (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.find 11 fs):ℝ):=by exact_mod_cast fit.2.2.2
  have areas:=DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit.areas M P hk hb m net valid caps (Or.inr rfl) hm whole S low
    (base.trans q.1) (collar.trans q.2)
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ paid z _ (Model.ZeroCapPhysical.price_floor M P hk hb m net valid caps hm none)
  intro row mem
  simp only [rows,List.mem_append,List.mem_map] at mem
  rcases mem with ((⟨⟨e,b⟩,em,rfl⟩|⟨⟨d,i⟩,im,rfl⟩)|⟨⟨b,x⟩,bm,rfl⟩)|⟨j,jm,rfl⟩
  · have h:=rods D hb C (Leaves.K9.LeafNineArea.original_radius M) (List.mem_of_mem_drop (List.of_mem_zip em).1)
    simpa [Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
  · exact pin_at_unit _ _ _ _ (pin_unit D hb C i (by have t:=(List.mem_zipIdx' im).1;omega))
  · simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using areas b (List.of_mem_zip bm).1
  · let i:Fin 17:=⟨j,List.mem_range.mp jm⟩
    obtain ⟨soft,equal,bound⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.switch M P hk hb m net valid caps switches i
    exact soft_bound 11 r.widths (role a) j soft equal bound

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroSoftCapRows
