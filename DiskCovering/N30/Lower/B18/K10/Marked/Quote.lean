module

public import DiskCovering.N30.Lower.B18.K10.Marked.Mesh
public import DiskCovering.N30.Lower.B18.K10.Ears.Deep
public import DiskCovering.N30.Lower.B18.K10.Four.Geometry
public import DiskCovering.N30.Lower.B18.K10.FareCache

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade Ears.B18Actual.TenEarCenter Ears.B18Actual.TenEarDeep DiskCovering.N30.Lower.B17
open scoped BigOperators Classical

def axis (r : Tariff) (Z : Finset (Fin 10)) : Site→Int
  | .inl _=> -r.owner
  | .inr i=>(fee r Z i).angle
def weights (r : Tariff) (Z : Finset (Fin 10)) (k : Int) (F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  let v:=order t
  ⟨100000,fun i=>axis r Z (v i),fun i=>mark (field r Z) F t (v i)+extra k t (v i)⟩
def summed (r : Tariff) (Z : Finset (Fin 10)) (k : Int) (F : Finset Tile) :=
  ∑t∈F,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (weights r Z k F t)
def quote (C : Finset Tile) (Z : Finset (Fin 10)) (r : Tariff) (k : Int) (sq : ℚ) : Option ℚ:=
  let F:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.mesh C Z
  if decide ((Pairs.B18Actual.TenPairPlan.whole C).card=22 ∧ F.card=22 ∧ k≤0 ∧ (∑t∈F,incidence t)=2) && F.checkAll shaped then
    some (summed r Z k F-(2*k:ℚ)/100000*sq-credit (fee r Z))
  else none

/-- Lookup caches only the value of the native scalar checker on an identical recipe. -/
def evaluated (C : Finset Tile) (Z : Finset (Fin 10)) (r : Tariff) (k : Int) (sq : ℚ) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book {v : Option ℚ // v=quote C Z r k sq}:=do
  let F:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.mesh C Z
  let gate:=decide ((Pairs.B18Actual.TenPairPlan.whole C).card=22 ∧ F.card=22 ∧ k≤0 ∧ (∑t∈F,incidence t)=2) && F.checkAll shaped
  if stop:gate=false then return ⟨none,by
    change none=(if gate then some _ else none)
    simp only [stop,Bool.false_eq_true,ite_false]⟩
  else
    let pre←get
    let book:=(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F).foldl (fun b t=>DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.fill b (weights r Z k F t)) pre
    set book
    let total:=∑t∈F,DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.lookup book (weights r Z k F t)
    return ⟨some (total-(2*k:ℚ)/100000*sq-credit (fee r Z)),by
      have yes:gate=true:=by cases h:gate <;> simp_all
      change some _=(if gate then some _ else none)
      rw [yes]
      simp only [ite_true,total,DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.lookup_eq,summed,F]⟩

noncomputable section
def added (p : Field) (B : Tile→ℝ) (F : Finset Tile) (t : Tile) :=
  ∑x∈t,((mark p F t x:ℝ)/100000)*B (t.erase x)
theorem cancels (p : Field) (B : Tile→ℝ) (F : Finset Tile) : (∑t∈F,added p B F t)=0:=by
  let atom:=fun t x u y=>((pair p t x u y:ℝ)/100000)*B (t.erase x)
  let both:=fun (t u : Tile)=>∑x∈t,∑y∈u,atom t x u y
  have anti (t u : Tile) (x y : Site) : atom t x u y= -atom u y t x:=by
    by_cases eq:t.erase x=u.erase y
    · simp only [atom,pair,eq,↓reduceIte]
      rw [reverse p (u.erase y) x y,Int.cast_neg];ring
    · simp [atom,pair,eq,Ne.symm eq]
  have sum (t : Tile) : added p B F t=∑u∈F,both t u:=by
    simp only [added,mark,Int.cast_sum,Finset.sum_div,Finset.sum_mul,both,atom]
    exact Finset.sum_comm
  simp_rw [sum]
  apply B17.DeepGeometry.Flux.DeepFluxScalar.exchange
  intro t _ u _
  calc
    _=∑y∈u,∑x∈t,atom t x u y:=Finset.sum_comm
    _=∑y∈u,∑x∈t,-atom u y t x:=Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun x _=>anti t u x y))
    _= -both u t:=by simp only [both,Finset.sum_neg_distrib]

variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "B" => Four.B18Actual.TenFourGeometry.bond M T hb
local notation "dSq" => TwoEars.Fan.Zero.sideSq D T.x T.y

def coeff (r : Tariff) (Z : Finset (Fin 10)) (v : Fin M.diagram.m) : ℝ :=
  (if v∈Finset.univ\Q D then -(r.owner:ℝ)/100000 else 0)+
    ∑i : Stars.B18Actual.TenStarBudget.Interior,if I (.inr i)=v then ((fee r Z i).angle:ℝ)/100000 else 0

theorem named (r : Tariff) (Z : Finset (Fin 10)) (v : Site) :
    coeff M T hb r Z (J v)=(axis r Z v:ℝ)/100000:=by
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have name (i : Stars.B18Actual.TenStarBudget.Interior) : I (.inr i)=J v ↔ (.inr i:Site)=Pairs.B18Actual.TenPairChart.rename _ v:=inj.eq_iff
  simp only [coeff,Four.B18Actual.TenFourGeometry.outside,name]
  rcases v with x|i
  · simp [Four.B18Actual.TenFourPlan.owner,Pairs.B18Actual.TenPairChart.rename,axis,own,Stars.B18Actual.TenStarGeometry.inside]
  · simp [Four.B18Actual.TenFourPlan.owner,Pairs.B18Actual.TenPairChart.rename,axis,Stars.B18Actual.TenStarGeometry.inside]

def diagonalCost (k : Int) (t : Tile) := ∑x∈t,((extra k t x:ℝ)/100000)*B (t.erase x)
theorem diagonal_eq (k : Int) (t : Tile) : diagonalCost M T hb k t=(incidence t:ℝ)*((k:ℝ)/100000*dSq):=by
  have full : B diagonal=dSq:=Four.B18Actual.TenFourGeometry.bond_pair M T hb (by decide)
  have term (x : Site) : ((extra k t x:ℝ)/100000)*B (t.erase x)=if t.erase x=diagonal then (k:ℝ)/100000*dSq else 0:=by
    by_cases eq:t.erase x=diagonal <;> simp [extra,eq,full]
  simp only [diagonalCost,term,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,incidence]

theorem face (r : Tariff) (Z : Finset (Fin 10)) (k : Int) (F : Finset Tile) (t : Tile) (f : M.diagram.Face)
    (src : f.val=t.image J) (shape : shaped t=true) :
    Pairs.B18Actual.TenPairGeometry.cost D (coeff M T hb r Z) f+added (field r Z) B F t+diagonalCost M T hb k t≤
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (weights r Z k F t):ℝ):=by
  let x:=order t 0;let y:=order t 1;let z:=order t 2
  obtain ⟨xy,xz,yz,eq⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have phys:f.val={J x,J y,J z}:=by simpa [eq] using src
  obtain ⟨XY,XZ,YZ⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f phys
  have ex : t.erase x={y,z}:=by rw [eq,Finset.erase_insert (by simp [xy,xz])]
  have ey : t.erase y={x,z}:=by rw [eq,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez : t.erase z={x,y}:=by
    rw [eq]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  have add3 (g : Site→ℝ) : (∑u∈t,g u)=g x+(g y+g z):=by
    rw [eq,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
  have pay:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (weights r Z k F t) f
    (x:=J x) (y:=J y) (z:=J z) (by simp [phys]) (by simp [phys]) (by simp [phys]) XY XZ YZ
  rw [Pairs.B18Actual.TenPairGeometry.cost,phys,Finset.sum_insert (by simp [XY,XZ]),Finset.sum_pair YZ,
    named M T hb,named M T hb,named M T hb,added,diagonalCost,add3,add3,ex,ey,ez,
    Four.B18Actual.TenFourGeometry.bond_pair M T hb yz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xy,
    Stars.B18Actual.TenStarCorners.squared_symm M (J y) (J z),Stars.B18Actual.TenStarCorners.squared_symm M (J x) (J y)]
  conv_lhs at pay => dsimp only [weights]
  push_cast at pay
  dsimp only [x,y,z] at *
  linarith only [pay]

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote
