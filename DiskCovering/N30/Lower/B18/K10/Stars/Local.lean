module

public import DiskCovering.N30.Lower.B18.K10.Stars.Corners
public import DiskCovering.N30.Lower.B18.K10.Stars.FaceBank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarLocal
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Radial.RadialNormalization
open B17.FullStars.FullStarRates DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCorners
open scoped BigOperators Classical

def squareFee (r : Rate) (F : Finset Tile) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (t : Tile) (v : Site) : Int:=
  ((named v q).square:Int)+transfer r F t v
def key (r : B17.FullStars.Faces.FullFaceGrid.Price) := [r.w,r.a 0,r.b 0,r.a 1,r.b 1,r.a 2,r.b 2]
def numbers:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarFaceBank.all.val.toArray
def positions : Std.HashMap (List Int) Nat:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarFaceBank.all.val.zipIdx.foldl (fun h (q,i)=>h.insert (key q) i) {}
def request (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : Tile) (x y z : Site) :=
  [mass q t,angle x q r.flux,squareFee r F q t x,angle y q r.flux,squareFee r F q t y,
    angle z q r.flux,squareFee r F q t z]
abbrev Triple:=Site×Site×Site
def guess (t : Tile) : List Triple :=
  let sorted:=(Planar.Mesh.B18Actual.RawMesh.label t).map (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.decode Planar.Mesh.B18Actual.RawMesh.zero)
  let x:=sorted.getD 0 (own 0);let y:=sorted.getD 1 (own 0);let z:=sorted.getD 2 (own 0)
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]
def proposal (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : Tile) (tr : Triple) : Option Int:=do
  let (x,y,z):=tr
  let k:=request r q F t x y z
  let i←positions.get? k
  let p←numbers[i]?
  if x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z} ∧ key p=k then return p.fare else none

def scan (f : Triple→Option Int) : List Triple→Option Int
  | []=>none
  | p::ps=>match f p with | none=>scan f ps | some a=>some a
theorem read {f : Triple→Option Int} {a : Int} (l : List Triple) (h : scan f l=some a) : ∃v,f v=some a:=by
  induction l with
  | nil=>simp [scan] at h
  | cons x xs ih=>
    cases eq:f x with
    | none=>exact ih (by simpa [scan,eq] using h)
    | some b=>exact ⟨x,eq.trans (by simpa [scan,eq] using h)⟩
def price (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : Tile) :=
  scan (proposal r q F t) (guess t)
theorem lookup (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : Tile) (b : Int)
    (yes : price r q F t=some b) :
    ∃x y z : Site,x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z} ∧ ∃p : B17.FullStars.Faces.FullFaceGrid.Price,B17.FullStars.Faces.FullFaceGrid.check p=true ∧
      key p=request r q F t x y z ∧ p.fare=b:=by
  obtain ⟨⟨x,y,z⟩,v⟩:=read _ yes
  unfold proposal at v
  simp only [Bind.bind, Pure.pure, Std.HashMap.get?_eq_getElem?] at v
  cases ei:positions[request r q F t x y z]? with
  | none=>simp [ei] at v
  | some i=>
    cases en:numbers[i]? with
    | none=>simp [ei,en] at v
    | some p=>
      by_cases fit:x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z} ∧ key p=request r q F t x y z
      · have e : p.fare=b:=by
          rw [ei,Option.bind_some,en,Option.bind_some,ite_eq_left fit] at v
          exact Option.some.inj v
        have mem : p∈DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarFaceBank.all.val:=by
          exact List.mem_of_getElem? (by simpa [numbers] using en)
        exact ⟨x,y,z,fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,p,List.all_eq_true.mp DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarFaceBank.all.property p mem,fit.2.2.2.2,e⟩
      · simp [ei,en,fit] at v

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
variable {S : Finset Tile} (A : Chart M T hb S)
def bill (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : ↥S) :=
  ((mass q t.val:ℝ)/100000)*area (A.face t) upperRadius+
    ∑v∈t.val,(((angle v q r.flux:ℝ)/100000)*angleAt (I v) (A.face t)+
      ((squareFee r F q t.val v:ℝ)/100000)*bond M T hb (t.val.erase v))

theorem paid (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : ↥S) (b : Int)
    (yes : price r q F t.val=some b) : bill M T hb A r q F t≤(b:ℝ)/B17.FullStars.Faces.FullFaceGrid.den:=by
  obtain ⟨x,y,z,xy,xz,yz,row,p,check,matchFee,fare⟩:=lookup r q F t.val b yes
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have on (v : Site) (h : v∈({x,y,z}:Tile)) : I v∈(A.face t).val:=
    (membership M T hb A t v).mpr (row.symm ▸ h)
  have real:=B17.FullStars.Faces.FullFaceGrid.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) p check (A.face t)
    (on x (by simp)) (on y (by simp)) (on z (by simp)) (fun h=>xy (inj h)) (fun h=>xz (inj h)) (fun h=>yz (inj h))
  simp [key,request] at matchFee
  obtain ⟨w,ax,bx,ay,by',az,bz⟩:=matchFee
  rw [w,ax,ay,az,bx,by',bz,fare] at real
  have ex : t.val.erase x={y,z}:=by rw [row,Finset.erase_insert (by simp [xy,xz])]
  have ey : t.val.erase y={x,z}:=by rw [row,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez : t.val.erase z={x,y}:=by
    rw [row]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  have sum_expand (f : Site→ℝ) : (∑v∈t.val,f v)=f x+(f y+f z):=by
    rw [row,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
  rw [bill,sum_expand,ex,ey,ez,bond_pair M T hb _ _ yz,bond_pair M T hb _ _ xz,bond_pair M T hb _ _ xy,
    squared_symm M (I y) (I z),squared_symm M (I x) (I y)]
  linarith only [real]
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarLocal
