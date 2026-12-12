module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalFill
open K9.LeafNineWords K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows
open K9.LeafNineBand K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral B16.StarFaceGeometry
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A) (Z : Deeps M)

def chooseFace (t : Triangle) : M.diagram.Face :=
  if h:real Q Z t then h.choose else P.outsideFace Q.i

theorem actual {t : Triangle} (tm : t∈active Q Z) :
    chooseFace Q Z t∈DiskCovering.N30.Lower.B17.Leaf.core M ∧ reads Q Z t (chooseFace Q Z t):=by
  have h:real Q Z t:=(Finset.mem_filter.mp tm).2
  simpa [chooseFace,h] using h.choose_spec

theorem injective : Set.InjOn (chooseFace Q Z) (active Q Z : Set Triangle):=by
  intro t ht u hu eq
  exact row_unique Q Z (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
    (List.mem_toFinset.mp (Finset.mem_filter.mp hu).1) (actual Q Z ht).2 (eq.symm ▸ (actual Q Z hu).2)

theorem image_core : (active Q Z).image (chooseFace Q Z)=DiskCovering.N30.Lower.B17.Leaf.core M:=by
  ext f
  constructor
  · rintro hf
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hf
    exact (actual Q Z ht).1
  · intro hf
    obtain ⟨t,tm,read⟩:=complete Q Z hf
    have ht:t∈active Q Z:=Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr tm,⟨f,hf,read⟩⟩
    exact Finset.mem_image.mpr ⟨t,ht,face_unique Q Z (actual Q Z ht).2 read⟩

theorem card : (active Q Z).card=(DiskCovering.N30.Lower.B17.Leaf.core M).card:=by
  rw [←image_core Q Z,Finset.card_image_of_injOn (injective Q Z)]

theorem swap (e : Edge) : physicalEdge Q Z e.swap=(physicalEdge Q Z e).swap:=by
  cases e
  cases r:Q.back <;> simp [physicalEdge,r]

theorem seen_iff (e : Edge) (bound : outside e) :
    (∃t∈active Q Z,e∈oriented t) ↔ physicalEdge Q Z e∈allEdges (DiskCovering.N30.Lower.B17.Leaf.core M) (fun f=>directedEdges (positiveTriangle f)):=by
  constructor
  · rintro ⟨t,tm,hit⟩
    obtain ⟨fm,read⟩:=actual Q Z tm
    exact Finset.mem_biUnion.mpr ⟨_,fm,read.2 ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hit)⟩
  · intro use
    obtain ⟨f,fm,used⟩:=Finset.mem_biUnion.mp use
    obtain ⟨t,tm,read⟩:=complete Q Z fm
    rw [←read.2] at used
    obtain ⟨k,km,eq⟩:=Finset.mem_image.mp used
    have inside:=List.mem_toFinset.mp km
    exact ⟨t,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr tm,⟨f,fm,read⟩⟩,
      (edge_injective Q Z (edge_bound tm inside) bound eq) ▸ inside⟩

def step (k : Fin 10) : Edge := (k.val,(finRotate 10 k).val)
def beginAt (k : Fin 10) : Fin P.size:=if Q.back then rimIndex Q (finRotate 10 k) else rimIndex Q k

private theorem cast_next {n : ℕ} (h : n=10) (v : Fin 10) :
    (finRotate 10 v).cast h.symm=finRotate n (v.cast h.symm):=by cases h;rfl

theorem step_edge (k : Fin 10) : physicalEdge Q Z (step k)=
    (P.vertex (beginAt Q k),P.vertex (finRotate P.size (beginAt Q k))):=by
  have val (v : Fin 10) : (v.val:Fin 12)=⟨v.val,by have lim:=v.isLt;omega⟩:=by
    apply Fin.ext;exact Nat.mod_eq_of_lt (by have lim:=v.isLt;omega)
  cases r:Q.back
  · simp only [physicalEdge,step,r,Bool.false_eq_true,ite_false,val,loc_shell,beginAt,rimSite,Prod.mk.injEq,true_and]
    apply congrArg P.vertex
    simp only [rimIndex,K9.LeafNinePay.shifted,r,Bool.false_eq_true,ite_false,←cast_next Q.size]
    apply congrArg (fun s : Fin 10=>s.cast Q.size.symm)
    simp [finRotate_apply,add_assoc]
  · simp only [physicalEdge,step,r,ite_true,val,loc_shell,beginAt,rimSite,Prod.mk.injEq,true_and]
    apply congrArg P.vertex
    simp only [rimIndex,K9.LeafNinePay.shifted,r,ite_true,←cast_next Q.size]
    apply congrArg (fun s : Fin 10=>s.cast Q.size.symm)
    simp only [finRotate_apply]
    abel

theorem begin_onto : Function.Surjective (beginAt Q):=by
  intro v
  obtain ⟨k,e⟩:=(rim_bijective Q).2 v
  cases r:Q.back
  · exact ⟨k,by simpa [beginAt,r] using e⟩
  · exact ⟨(finRotate 10).symm k,by simpa [beginAt,r] using e⟩

theorem rim_iff (e : Edge) (bound : outside e) : e∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.rim ↔
    physicalEdge Q Z e∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim M.diagram.center (originalBlock M.root):=by
  have stepAt (k : Fin 10) : step k=(k.val,(k.val+1)%10):=by fin_cases k <;> decide
  rw [P.rim_complete]
  constructor
  · intro m
    obtain ⟨v,vm,eq⟩:=List.mem_map.mp m
    let k : Fin 10:=⟨v,List.mem_range.mp vm⟩
    have same:step k=e:=(stepAt k).trans eq
    exact Finset.mem_image.mpr ⟨beginAt Q k,Finset.mem_univ _,same ▸ (step_edge Q Z k).symm⟩
  · intro m
    obtain ⟨a,_,eq⟩:=Finset.mem_image.mp m
    obtain ⟨k,rfl⟩:=begin_onto Q a
    have same:=edge_injective Q Z (a:=step k) (b:=e)
      ⟨by have h:=k.isLt;dsimp [step];omega,by have h:=(finRotate 10 k).isLt;dsimp [step];omega⟩
      bound ((step_edge Q Z k).trans eq)
    exact same ▸ (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,(stepAt k).symm⟩)

theorem border (e : Edge) : e∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.rim ↔
    (∃t∈active Q Z,e∈oriented t) ∧ ¬∃u∈active Q Z,e.swap∈oriented u:=by
  by_cases range:outside e
  · rw [rim_iff Q Z e range]
    unfold DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim boundaryEdges
    rw [Finset.mem_filter]
    have hcore : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root) = DiskCovering.N30.Lower.B17.Leaf.core M := rfl
    rw [hcore,←seen_iff Q Z e range,←swap,←seen_iff Q Z e.swap ⟨range.2,range.1⟩]
  · have h:e∉DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.rim:=by
      rintro hm
      obtain ⟨a,am,rfl⟩:=List.mem_map.mp hm
      have lo:=List.mem_range.mp am
      exact range ⟨by omega,by have h:=Nat.mod_lt (a+1) (by decide : 0<10);omega⟩
    rw [iff_def]
    refine ⟨fun m=>(h m).elim,?_⟩
    rintro ⟨⟨t,tm,use⟩,_⟩
    exact (range (edge_bound (List.mem_toFinset.mp (Finset.mem_filter.mp tm).1) use)).elim

theorem free (B : Finset Triangle) (sub : B⊆active Q Z) (hb : B.Nonempty) :
    ∃t∈B,∃e∈oriented t,¬∃u∈B,e.swap∈oriented u:=by
  let G:=B.image (chooseFace Q Z)
  obtain ⟨a,am,count⟩:=exists_free_directed_edge M.diagram.normalizedCover G (hb.image _)
  obtain ⟨f,fm,af⟩:=Finset.mem_biUnion.mp am
  obtain ⟨t,tm,eq⟩:=Finset.mem_image.mp fm
  subst f
  have read:=(actual Q Z (sub tm)).2
  rw [←read.2] at af
  obtain ⟨e,em,ae⟩:=Finset.mem_image.mp af
  refine ⟨t,tm,e,List.mem_toFinset.mp em,?_⟩
  rintro ⟨u,um,use⟩
  have back : a.swap∈directedEdges (positiveTriangle (chooseFace Q Z u)):=by
    rw [←ae,←swap,←(actual Q Z (sub um)).2.2]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr use)
  have inside : a∈directedEdges (positiveTriangle (chooseFace Q Z t)):=by
    rw [←ae,←read.2];exact Finset.mem_image_of_mem _ em
  obtain ⟨z,only⟩:=Finset.card_eq_one.mp count
  have left : chooseFace Q Z t=z:=Finset.mem_singleton.mp (only ▸ Finset.mem_filter.mpr ⟨fm,Or.inl inside⟩)
  have right : chooseFace Q Z u=z:=Finset.mem_singleton.mp (only ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ um,Or.inr back⟩)
  have same:=injective Q Z (sub tm) (sub um) (left.trans right.symm)
  subst u
  have noBoth:triples.all (fun t=>(oriented t).all (fun e=>decide (e.swap∉oriented t)))=true:=by native_decide
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp noBoth t
    (List.mem_toFinset.mp (Finset.mem_filter.mp (sub tm)).1)) e (List.mem_toFinset.mp em))) use

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalFill
