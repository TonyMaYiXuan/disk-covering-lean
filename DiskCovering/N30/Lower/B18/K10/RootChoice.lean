module

public import DiskCovering.N30.Lower.B18.K10.Routing

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical

/-- Move the shell origin. All boundary and deep labels use their original cyclic orientation. -/
def label (s : Fin 10) : Site→Site
  | .inr (.inl i)=>shell (i-s)
  | v=>v
def turn (s : Fin 10) (C : Finset Tile) := C.image (Finset.image (label s))
def canonical (C : Finset Tile) := decide (∀s : Fin 10,Planar.Mesh.B18Actual.RawMesh.rows C≤Planar.Mesh.B18Actual.RawMesh.rows (turn s C))

theorem times (a b : Fin 10) (C : Finset Tile) : turn b (turn a C)=turn (a+b) C:=by
  simp only [turn,Finset.image_image]
  apply Finset.image_congr
  intro f _
  dsimp only [Function.comp_apply]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v _
  rcases v with j|i|d
  · rfl
  · change shell ((i-a)-b)=shell (i-(a+b))
    apply congrArg shell
    abel
  · rfl

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
local notation "D" => M.diagram

def order (s : Fin 10) : Fin 10≃Fin T.P.size := (Equiv.addLeft s).trans (finCongr T.ten.symm)

theorem consecutive (s i : Fin 10) : T.P.vertex (order M T s (finRotate _ i))=
    T.P.vertex (finRotate _ (order M T s i)):=by
  have next:finRotate 10 i=i+1:=by fin_cases i <;> rfl
  rw [next]
  exact (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.vertex_step_all M T.P T.ten s (Or.inl rfl) i).symm

theorem all_names {α : Type*} [DecidableEq α] (s : Fin 10) (f : Fin T.P.size→α) :
    Finset.univ.image (fun i=>f (order M T s i))=Finset.univ.image f:=by
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,eq⟩=>⟨_,eq⟩,fun ⟨j,eq⟩=>⟨(order M T s).symm j,by simpa using eq⟩⟩

def patch (s : Fin 10) : Data M.diagram.center (originalBlock M.root) where
  size:=10
  size_ge_three:=by decide
  vertex:=(order M T s).toEmbedding.trans T.P.vertex
  vertex_image:=by
    change Finset.univ.image (fun i=>T.P.vertex (order M T s i))=_
    rw [all_names M T s,T.P.vertex_image]
  insideFace i:=T.P.insideFace (order M T s i)
  outsideFace i:=T.P.outsideFace (order M T s i)
  support i:=T.P.support (order M T s i)
  inside_subset i:=T.P.inside_subset _
  inside_edge i:=by
    change (T.P.vertex (order M T s i),T.P.vertex (order M T s (finRotate _ i)))∈_
    rw [consecutive];exact T.P.inside_edge _
  outside_edge i:=by
    change (T.P.vertex (order M T s (finRotate _ i)),T.P.vertex (order M T s i))∈_
    rw [consecutive];exact T.P.outside_edge _
  support_outer i:=T.P.support_outer _
  outside_vertices i:=by
    change (T.P.outsideFace _).val={T.P.vertex (order M T s i),T.P.vertex (order M T s (finRotate _ i)),_}
    rw [consecutive];exact T.P.outside_vertices _
  rim_complete:=by
    rw [T.P.rim_complete]
    change _=Finset.univ.image (fun i=>(T.P.vertex (order M T s i),T.P.vertex (order M T s (finRotate _ i))))
    simp_rw [consecutive M T s]
    exact (all_names M T s (fun j=>(T.P.vertex j,T.P.vertex (finRotate _ j)))).symm

def reroot (hb : M.diagram.B=18) (hm : M.diagram.m=30) (s : Fin 10) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M:=by
  let P:=patch M T s
  have sz:P.size=10:=rfl
  have chooseTag:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.original_with_port M P sz T.whole hb T.x T.y hm T.pair T.edge T.ears_max
  have tag:=Classical.choose_spec chooseTag
  have max:T.a+T.b≤8:=by have h:=T.hats;omega
  have score:=Degrees.B18Actual.TenDegreeScore.original M P sz T.whole hm hb T.ears_max T.pair T.edge T.positive T.ordered
    T.upper max T.low_degree T.high_degree
  have quad:(Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P sz T.x T.y)).card≤1:=by
    by_contra! h
    exact Caps.Quad.B18Actual.QuadExit.eighteen M P T.whole sz hm hb T.pair T.edge (by omega)
  exact ⟨P,sz,T.whole,T.x,T.y,T.distinct,T.pair,T.edge,T.a,T.b,T.positive,T.ordered,T.upper,
    T.low_degree,T.high_degree,T.hats,T.ears_max,T.degree_ok,score,quad,chooseTag.choose,tag.2.1,tag.1,tag.2.2.1,tag.2.2.2⟩

theorem rotated (hb : M.diagram.B=18) (hm : M.diagram.m=30) (s : Fin 10) :
    let T':=reroot M T hb hm s
    turn s (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=
      Caps.B18Actual.CapBalanced.originalCenter M T'.P T'.ten T'.x T'.y:=by
  let T':=reroot M T hb hm s
  let C:=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
  let I:=interpret M T.P T.ten hb T.x T.y
  let I':=interpret M T'.P T'.ten hb T'.x T'.y
  have names (z : Fin 10 ⊕ Bool):I' (label s (.inr z))=I (.inr z):=by
    rcases z with j|d
    · change T.P.vertex (((s+(j-s)):Fin 10).cast T.ten.symm)=T.P.vertex (j.cast T.ten.symm)
      have shift:s+(j-s)=j:=by abel
      rw [shift]
    · cases d <;> rfl
  apply Finset.image_injective (Finset.image_injective (Planar.Mesh.B18Actual.RawMesh.inj M T'.P T'.ten hb T'.x T'.y T'.pair T'.edge))
  rw [Joined.B18Actual.TenJoined.total_center M T' hb hm,←Joined.B18Actual.TenJoined.total_center M T hb hm]
  simp only [turn,Finset.image_image]
  apply Finset.image_congr
  intro t ht
  dsimp only [Function.comp_apply]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v hv
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hv
  exact names z

/-- Every competing cover has a true shell root minimizing its own twelve central rows. -/
theorem from_remaining (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    ∃U : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M,U.a=T.a ∧ U.b=T.b ∧ ∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices U.a U.b,
      let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
      let R:=Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
      C=Caps.B18Actual.CapBalanced.originalCenter M U.P U.ten U.x U.y ∧ canonical C=true ∧
      R.steps∈Scalar.B18Actual.TenScalarDomain.widths 10 18 ∧ U.tag∈Scalar.B18Actual.TenScalarDomain.tags R.steps ∧
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible U.a U.b c R=true:=by
  let C:=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
  let name:=fun s:Fin 10=>Planar.Mesh.B18Actual.RawMesh.rows (turn s C)
  obtain ⟨s,_,least⟩:=Finset.univ.exists_min_image name Finset.univ_nonempty
  let U:=reroot M T hb hm s
  obtain ⟨c,on,id,domain,tag,legal⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.original M U hb hm
  refine ⟨U,rfl,rfl,c,on,id,?_,domain,tag,legal⟩
  apply decide_eq_true
  intro t
  rw [id,←rotated M T hb hm s,times]
  exact least (s+t) (Finset.mem_univ _)

theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    ∃U : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M,∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices U.a U.b,
      let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
      let R:=Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
      C=Caps.B18Actual.CapBalanced.originalCenter M U.P U.ten U.x U.y ∧ canonical C=true ∧
      R.steps∈Scalar.B18Actual.TenScalarDomain.widths 10 18 ∧ U.tag∈Scalar.B18Actual.TenScalarDomain.tags R.steps ∧
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible U.a U.b c R=true:=by
  obtain ⟨T⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.original M hm hb
  obtain ⟨U,_,_,c,on,src,root,words,tags,possible⟩:=from_remaining M T hm hb
  exact ⟨U,c,on,src,root,words,tags,possible⟩

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice
