module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows
open K9.LeafNineWords K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames
open K9.LeafNineBand K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A) (Z : Deeps M)

def triples : Faces:=(List.range 12).flatMap fun a=>(List.range 12).flatMap fun b=>
  (List.range 12).filterMap fun c=>if a<b ∧ a<c ∧ b≠c then some (a,b,c) else none

def physicalEdge (e : Edge) : Fin M.diagram.m×Fin M.diagram.m:=
  let a:=loc Q Z (e.1:Fin 12)
  let b:=loc Q Z (e.2:Fin 12)
  if Q.back then (b,a) else (a,b)

def labels (t : Triangle) : Finset (Fin M.diagram.m) :=
  {loc Q Z (t.1:Fin 12),loc Q Z (t.2.1:Fin 12),loc Q Z (t.2.2:Fin 12)}

def reads (t : Triangle) (f : M.diagram.Face) : Prop:=
  labels Q Z t=f.val ∧ (oriented t).toFinset.image (physicalEdge Q Z)=directedEdges (positiveTriangle f)

def real (t : Triangle) : Prop:=∃f∈DiskCovering.N30.Lower.B17.Leaf.core M,reads Q Z t f

def active : Finset Triangle:=triples.toFinset.filter (real Q Z)

theorem range_valid {f : M.diagram.Face} (hc : f∈DiskCovering.N30.Lower.B17.Leaf.core M) (u : Fin M.diagram.m) (hu : u∈f.val) :
    ∃a,loc Q Z a=u:=loc_onto Q Z ((Finset.mem_filter.mp hc).2 hu)

def atLabel (u : Fin M.diagram.m) : Fin 12:=Function.invFun (loc Q Z) u

theorem at_loc (a : Fin 12) : atLabel Q Z (loc Q Z a)=a:=Function.leftInverse_invFun (loc_injective Q Z) a

theorem canonical (a b c : Fin 12) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    K9.LeafNineWords.normalize (a.val,b.val,c.val)∈triples:=by
  have finite : ∀a b c : Fin 12,a≠b→a≠c→b≠c→K9.LeafNineWords.normalize (a.val,b.val,c.val)∈triples:=by native_decide
  exact finite a b c ab ac bc

theorem complete {f : M.diagram.Face} (inside : f∈DiskCovering.N30.Lower.B17.Leaf.core M) :
    ∃t∈triples,reads Q Z t f:=by
  let F:=positiveTriangle f
  obtain ⟨a,ae⟩:=range_valid Q Z inside F.a (by rw [←positiveTriangle_vertices f];simp [F,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  obtain ⟨b,be⟩:=range_valid Q Z inside F.b (by rw [←positiveTriangle_vertices f];simp [F,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  obtain ⟨c,ce⟩:=range_valid Q Z inside F.c (by rw [←positiveTriangle_vertices f];simp [F,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have pos:=positiveTriangle_valid M.diagram.normalizedCover f
  have ab : a≠b:=fun e=>pos.1.ne (ae.symm.trans ((congrArg (loc Q Z) e).trans be))
  have bc : b≠c:=fun e=>pos.2.1.ne (be.symm.trans ((congrArg (loc Q Z) e).trans ce))
  have ac : a≠c:=fun e=>pos.2.2.ne.symm (ae.symm.trans ((congrArg (loc Q Z) e).trans ce))
  have members : f.val={F.a,F.b,F.c}:=(positiveTriangle_vertices f).symm
  cases h:Q.back
  · refine ⟨K9.LeafNineWords.normalize (a.val,b.val,c.val),canonical a b c ab ac bc,?_⟩
    unfold K9.LeafNineWords.normalize; dsimp only
    split_ifs
    · exact ⟨by simp [labels,ae,be,ce,members], by simp [physicalEdge,h,oriented,directedEdges,ae,be,ce,F]⟩
    · constructor <;> (ext u; simp [labels,physicalEdge,h,oriented,directedEdges,ae,be,ce,members,F]; tauto)
    · constructor <;> (ext u; simp [labels,physicalEdge,h,oriented,directedEdges,ae,be,ce,members,F]; tauto)
  · refine ⟨K9.LeafNineWords.normalize (b.val,a.val,c.val),canonical b a c ab.symm bc ac,?_⟩
    unfold K9.LeafNineWords.normalize; dsimp only
    split_ifs <;> constructor <;> (ext u; simp [labels,physicalEdge,h,oriented,directedEdges,ae,be,ce,members,F]; tauto)

theorem face_unique {t : Triangle} {f g : M.diagram.Face} (a : reads Q Z t f) (b : reads Q Z t g) : f=g:=
  Subtype.ext (a.1.symm.trans b.1)

def outside (e : Edge) := (e.1<12 ∧ e.2<12)

theorem edge_injective {a b : Edge} (ha : outside a) (hb : outside b)
    (eq : physicalEdge Q Z a=physicalEdge Q Z b) : a=b:=by
  have v {j k : ℕ} (hj : j<12) (hk : k<12) (e : loc Q Z (j:Fin 12)=loc Q Z (k:Fin 12)) : j=k:=by
    have z:=congrArg Fin.val (loc_injective Q Z e)
    simpa [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] using z
  cases r:Q.back <;> simp only [physicalEdge,r,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at eq
  · exact Prod.ext (v ha.1 hb.1 eq.1) (v ha.2 hb.2 eq.2)
  · exact Prod.ext (v ha.1 hb.1 eq.2) (v ha.2 hb.2 eq.1)

theorem edge_bound {t : Triangle} (ht : t∈triples) {e : Edge} (he : e∈oriented t) : outside e:=by
  have h:triples.all (fun t=>(oriented t).all (fun e=>decide (e.1<12 ∧ e.2<12)))=true:=by native_decide
  unfold outside
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h t ht) e he)

theorem row_unique {t u : Triangle} (ht : t∈triples) (hu : u∈triples) {f : M.diagram.Face}
    (rt : reads Q Z t f) (ru : reads Q Z u f) : t=u:=by
  have same : (oriented t).toFinset=(oriented u).toFinset:=by
    ext e
    have sub (t u : Triangle) (a : t∈triples) (b : u∈triples)
        (h : (oriented t).toFinset.image (physicalEdge Q Z)=(oriented u).toFinset.image (physicalEdge Q Z))
        (used : e∈(oriented t).toFinset) : e∈(oriented u).toFinset:=by
      obtain ⟨j,jm,eq⟩:=Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem (physicalEdge Q Z) used)
      exact (edge_injective Q Z (edge_bound b (List.mem_toFinset.mp jm))
        (edge_bound a (List.mem_toFinset.mp used)) eq) ▸ jm
    exact ⟨sub t u ht hu (rt.2.trans ru.2.symm),sub u t hu ht (ru.2.trans rt.2.symm)⟩
  have h:triples.all (fun a=>triples.all (fun b=>decide ((oriented a).toFinset=(oriented b).toFinset→a=b)))=true:=by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h t ht) u hu) same

theorem distinct_edges {t u : Triangle} (ht : t∈active Q Z) (hu : u∈active Q Z) {e : Edge}
    (atT : e∈oriented t) (atU : e∈oriented u) : t=u:=by
  obtain ⟨tm,f,_,rf⟩:=Finset.mem_filter.mp ht
  obtain ⟨um,g,_,rg⟩:=Finset.mem_filter.mp hu
  have eq:=directed_edge_unique M.diagram.normalizedCover f g (physicalEdge Q Z e)
    (rf.2 ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr atT))
    (rg.2 ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr atU))
  subst g
  exact row_unique Q Z (List.mem_toFinset.mp tm) (List.mem_toFinset.mp um) rf rg

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows
