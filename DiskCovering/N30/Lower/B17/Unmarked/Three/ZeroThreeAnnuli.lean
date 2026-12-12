module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli
open DiskCovering.Geometry.Basic (length)
open Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks Model.ZeroBoxRows Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal Rings.RingMesh
open Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur

structure Price where
  box : Box
  owner : Nat
  shell : Nat
  deriving Inhabited

def readAt (rm psh fm : Nat) : Reader Price:=fun c=>do
  let (l,c)←readList readNat c
  let (h,c)←readList readNat c
  let (w,c)←readList readNat c
  let (d,c)←readMany readInt 17 c
  let (a,c)←readNat c
  let (b,c)←readNat c
  let ps := Int.ofNat (1 <<< psh)
  return (⟨⟨0,l,h,w.map (rm * ·),d.map (fun x => x * ps)⟩,fm * a,fm * b⟩,c)
def read : Reader Price := readAt 1 0 1
def decode (p : Payload):=parse p (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.readScaledList readAt)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩

def move (k i : Nat):=if i<47 then i else i-13+k
def paths (k : ℕ) (p : Price):=(wires k [] p.box).map fun s=>(move k s.1,move k s.2.1,s.2.2)
def atoms (k : ℕ) (p : Price) : List (Row 88):=
  ((paths k p).zip p.box.weights).map (fun (s,a)=>rodRow (node s.1) (node s.2.1) ((a:ℚ)/1024) ((s.2.2:ℚ)^2)) ++
  p.box.pins.zipIdx.map (fun (a,i)=>pinRow (node i) ((a:ℚ)/2^44)) ++
  [⟨ownerPolygon,(p.owner:ℚ)/1024,0,41*maximum-1/3,false⟩,
   ⟨shellPolygon k,(p.shell:ℚ)/1024,0,((24-k:Nat):ℚ)*maximum,false⟩]
def check (k : Nat) (p : Price):=
  decide ((paths k p).length=p.box.weights.length ∧ p.box.pins.length=17) &&
    Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (atoms k p) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

variable {k : ℕ} [NeZero k]
def fits (k : ℕ) [NeZero k] (v : List Nat) (p : Price) :=
  let r:=Model.ZeroBareRows.u k v
  let w:Code k:=code r
  DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.inBox p.box w && decide (chartOK k r) && (paths k p).all (DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.fits (shape k r).edges)

noncomputable section
open Leaves.K9.LeafNineMount DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

theorem physical {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=k) (sz : k=10 ∨ k=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
    (whole : originalBlock M.root=Q M.diagram) (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0)
    (low : ∃v∈Q M.diagram,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    {w : Code k} (m : Motion k) (sync : Synchronized M P hk m whole w)
    (s : Motion k) (v : List Nat) (same : ∀i,advance (code (Model.ZeroBareRows.u k v)) i=advance w (s.site i))
    (p : Price) (paid : check k p=true) (matchBox : fits k v p=true) : False:=by
  let D:=M.diagram
  let r:=Model.ZeroBareRows.u k v
  let sel:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after m s
  have mesh:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.reframe M P hk hb whole m s sync hm no r same
  obtain ⟨left,path⟩:=Bool.and_eq_true_iff.mp matchBox
  have geom:chartOK k r:=of_decide_eq_true (Bool.and_eq_true_iff.mp left).2
  have caps:RawCaps M P hk sel r:=by intro t h;simp [r,Model.ZeroBareRows.u] at h
  let C:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb sel mesh geom caps
  let z:=point D hb C
  have rad:=Leaves.K9.LeafNineArea.original_radius M
  have tax:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.physical M P hm hb whole S low ∅ (by simp) (by simp) 0 0
    (by norm_num;exact Finset.sum_nonneg (fun f _=>B16.TwoFiveStars.tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f))
    (by norm_num;exact Finset.sum_nonneg (fun f _=>B16.TwoFiveStars.tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f))
  have ow:=tax.owner;have sh:=tax.shell
  have outer : eval z ownerPolygon≤((41*maximum-1/3:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [show ownerPolygon=cycle 1 ((List.range 17).map (17+·)) by unfold ownerPolygon;congr 1,Leaves.K9.LeafNinePay.owner D hb C]
    norm_num only [Rat.cast_zero,max_eq_left (by norm_num : (0:ℝ)≤1/3)] at ow
    push_cast;exact ow
  have inner : eval z (shellPolygon k)≤((((24-k:Nat):ℚ)*maximum:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [Model.ZeroCapPhysical.frameArea M P hk hb sel mesh geom caps sz,←hk]
    push_cast;simpa using sh
  obtain ⟨len,positive⟩:=Bool.and_eq_true_iff.mp paid
  have info:=of_decide_eq_true len
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ positive z _ (Model.ZeroCapPhysical.price_floor M P hk hb sel mesh geom caps hm no)
  intro row seen
  simp only [atoms,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with (⟨⟨e,a⟩,em,rfl⟩|⟨⟨a,i⟩,mem,rfl⟩)|rfl|rfl
  · have pay:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.square (shape k r).edges z (fun _ h=>rods D hb C rad h) e
      (List.all_eq_true.mp path e (List.of_mem_zip em).1)
    simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,rodRow,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using pay
  · have lt:i<17:=by have range:=(List.mem_zipIdx' mem).1;rw [info.2] at range;exact range
    exact pin_at_unit _ _ _ _ (pin_unit D hb C _ lt)
  · simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using outer
  · simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using inner

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli
