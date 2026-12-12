module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullStarFaceBank
public import DiskCovering.N30.Lower.B17.FullStars.FullStarTransfers
public import DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarLookup
open DeepGeometry.Flux.DeepFlux DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical

abbrev Corners:=Site×Site×Site
abbrev Shape:=List ℤ

def three (w a b c d e f:ℤ):Shape:=[w,a,b,c,d,e,f]
def key (q:Faces.FullFaceGrid.Price):=three q.w (q.a 0) (q.b 0) (q.a 1) (q.b 1) (q.a 2) (q.b 2)
def catalog:=Exact.Certificate.IndexedBlocks.flattenCheckedLists Faces.FullFaceGrid.check [Faces.FullStarFaceBank.all,Curvature.Faces.CurvatureFaceBank.all]
def numbers:=catalog.val.toArray
def index:Std.HashMap Shape Nat:=catalog.val.zipIdx.foldl (fun m (q,i)=>m.insert (key q) i) {}
def query (r:Rate) (m:Fin 1038) (w:Code) (t:Tile) (i j k:Site):Shape:=
  three (weight r m w t) (angle r m w i) (edgeFee r m w t i) (angle r m w j) (edgeFee r m w t j)
    (angle r m w k) (edgeFee r m w t k)

def corners (t:Tile):List Corners:=
  let xs:=t.sort (·≤·)
  let x:=xs.getD 0 0;let y:=xs.getD 1 0;let z:=xs.getD 2 0
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]

def offer (r:Rate) (m:Fin 1038) (w:Code) (t:Tile) (v:Corners):Option ℤ:=do
  let (x,y,z):=v
  let i←index[query r m w t x y z]?
  let q←numbers[i]?
  if x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z} ∧ binds r m w x y z q then some q.fare else none

def first (f:Corners→Option ℤ) : List Corners→Option ℤ
  | []=>none
  | v::vs=>match f v with | some a=>some a | none=>first f vs

theorem first_mem (f:Corners→Option ℤ) (xs:List Corners) {a:ℤ} (h:first f xs=some a):∃v,f v=some a:=by
  induction xs with
  | nil=>simp [first] at h
  | cons v vs ih=>
    cases e:f v with
    | none=>exact ih (by simpa [first,e] using h)
    | some b=>exact ⟨v,e.trans (by simpa [first,e] using h)⟩

def price (r:Rate) (m:Fin 1038) (w:Code) (t:Tile):=first (offer r m w t) (corners t)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)

/-- The seven numerical coefficients index the common triangle book. Acceptance independently binds
all three named corners and their opposite sides before using the scalar price. -/
theorem paid (T:Chart M P hk two p) (r:Rate) (w:Code) (t:Tile) (member:t∈tiles p.model)
    (a:ℤ) (h:price r p.model w t=some a) : charge M P hk two p r w t≤(a:ℝ)/Faces.FullFaceGrid.den:=by
  obtain ⟨v,found⟩:=first_mem _ _ h
  obtain ⟨x,y,z⟩:=v
  cases id:index[query r p.model w t x y z]? with
  | none=>simp [offer,id] at found
  | some i=>
    cases eq:numbers[i]? with
    | none=>simp [offer,id,eq] at found
    | some q=>
      have use:=found
      dsimp only [offer,Bind.bind,Option.bind,Pure.pure] at use
      rw [id] at use
      dsimp only at use
      rw [eq] at use
      dsimp only at use
      split at use
      · rename_i yes
        obtain ⟨xy,xz,yz,tEq,same⟩:=yes
        subst t
        have mem:q∈catalog.val:=List.mem_of_getElem? (by simpa [numbers] using eq)
        exact (Option.some.inj use) ▸ DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle.paid M P hk two p T r w x y z xy xz yz member q
          (List.all_eq_true.mp catalog.property q mem) same
      · contradiction

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarLookup
