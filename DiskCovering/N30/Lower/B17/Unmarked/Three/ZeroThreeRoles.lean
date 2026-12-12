module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroAngleSource
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeRoles
open DiskCovering.Geometry.Basic (length)
open Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount
open Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

structure Quote where
  base : Nat
  joint : Nat
  owner : Nat
  shell : Nat
  wires : List Nat
  diagonal : List Int
  deriving Inhabited

def read : Reader (Option Quote):=fun c=>do
  let (tag,c)←readNat c
  if tag=0 then return (none,c)
  guard (tag=1)
  let (q,c)←readNat c
  let (p,c)←readNat c
  let (a,c)←readNat c
  let (b,c)←readNat c
  let (w,c)←readMany readNat 118 c
  let (d,c)←readMany readInt 17 c
  return (some ⟨q,p,a,b,w,d⟩,c)
def decode (p : Payload) := parse p (readList read)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩

def saving (r : Quote) (b j : ℚ) := mass r.owner*(max (1/3) j-1/3) + mass r.shell*b
def threshold (r : Quote) := saving r ((r.base:ℚ)/10^10) ((r.joint:ℚ)/10^10)
def joint (r : Quote) : Row 88:=
  ⟨scale (mass r.owner) ownerPolygon ++ scale (mass r.shell) (shellPolygon 11),1,0,
    mass r.owner*(41*maximum-1/3)+mass r.shell*(13*maximum)-threshold r,false⟩
def rows (v : List Nat) (r : Quote):List (Row 88):=
  (((shape 11 (u 11 v)).edges.zip r.wires).map (fun (e,x)=>rodRow (node e.1) (node e.2) (mass x) 1)) ++
    r.diagonal.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^44)) ++ [joint r]
def checked (v : List Nat) (r : Quote):=
  decide ((shape 11 (u 11 v)).edges.length=r.wires.length ∧ r.diagonal.length=17 ∧ chartOK 11 (u 11 v)) &&
    Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (rows v r) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

noncomputable section
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

theorem physical {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0)
    (low : ∃v∈Q M.diagram,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    {w : Code 11} (m : Motion 11) (sync : Synchronized M P hk m whole w)
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk m fs inside)
    (atlas : TrueAtlas 11 fs) (s : Motion 11) (v : List Nat)
    (same : ∀i,advance (code (u 11 v)) i=advance w (s.site i)) (r : Quote) (ok : checked v r=true)
    (funds : threshold r≤saving r (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (find 11 fs)).val)
      (DiskCovering.N30.Lower.B17.BareCollar.joint (find 11 fs))) : False:=by
  let D:=M.diagram
  let rate:=u 11 v
  let p:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after m s
  obtain ⟨dims,yes⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,ld,flat⟩:=of_decide_eq_true dims
  have mesh:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.reframe M P hk hb whole m s sync hm no rate same
  have cap:RawCaps M P hk p rate:=by intro t mem;simp [rate,u] at mem
  let C:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb p mesh flat cap
  let z:=point D hb C
  have a:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk m N atlas (by decide)
  have tax:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.physical M P hm hb whole S low ∅ (by simp) (by simp) _ _ a.1 a.2
  let ix:=find 11 fs
  let b:=DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare ix).val
  let j:=DiskCovering.N30.Lower.B17.BareCollar.joint ix
  have outer : eval z ownerPolygon≤((41*maximum-max (1/3) j:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [show ownerPolygon=cycle 1 ((List.range 17).map (17+·)) by unfold ownerPolygon;congr 1,Leaves.K9.LeafNinePay.owner D hb C]
    push_cast;exact tax.owner
  have inner : eval z (shellPolygon 11)≤((13*maximum-b:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [Model.ZeroCapPhysical.frameArea M P hk hb p mesh flat cap (Or.inr rfl)]
    have g:=tax.shell
    rw [hk] at g
    norm_num only at g
    push_cast;exact g
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ yes z _ (Model.ZeroCapPhysical.price_floor M P hk hb p mesh flat cap hm no)
  intro atom mem
  simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at mem
  rcases mem with (⟨⟨e,a⟩,em,rfl⟩|⟨⟨d,i⟩,im,rfl⟩)|rfl
  · have bound:=rods D hb C (Leaves.K9.LeafNineArea.original_radius M) (List.of_mem_zip em).1
    simpa [rodRow,Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using bound
  · have le:= (List.mem_zipIdx' im).1
    rw [ld] at le
    exact pin_at_unit _ _ _ _ (pin_unit D hb C _ le)
  · have a0:(0:ℝ)≤mass r.owner:=by dsimp [mass];positivity
    have b0:(0:ℝ)≤mass r.shell:=by dsimp [mass];positivity
    have oa:=mul_le_mul_of_nonneg_left outer a0
    have ib:=mul_le_mul_of_nonneg_left inner b0
    have sr: ((threshold r:ℚ):ℝ)≤(saving r b j:ℝ):=by exact_mod_cast funds
    have relief:=mul_le_mul_of_nonneg_right sr (sq_nonneg (U:ℝ))
    constructor
    · rw [joint,eval_append,eval_scale,eval_scale]
      dsimp only [Classification.UnifiedKernels.HermitianBudget.Row.ceiling]
      dsimp only [saving] at relief
      push_cast at relief oa ib ⊢
      nlinarith only [oa,ib,relief]
    · intro h;cases h

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeRoles
