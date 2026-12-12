module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N29.Lower.B15.Four.RecipeCoverage
meta import DiskCovering.N29.Lower.B15.Four.RecipeCoverage

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Gap
def rawFaces : Vector (Fin 14 × Fin 14 × Fin 14) 16:=#v[(0,1,2),(0,2,10),(0,9,13),(0,10,13),(2,3,4),(2,4,11),(2,10,11),(4,5,12),(4,11,12),(5,6,12),(6,7,12),(7,8,12),(8,9,13),(8,12,13),(10,11,12),(10,12,13)]
def normalizedFaces : Vector (Fin 14 × Fin 14 × Fin 14) 16:=#v[(0,1,2),(0,2,10),(0,8,9),(0,8,11),(0,10,11),(2,3,12),(2,10,12),(3,4,12),(4,5,12),(5,6,12),(6,7,13),(6,12,13),(7,8,13),(8,11,13),(10,11,12),(11,12,13)]
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Gap

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Gap
open DiskCovering.N29.Lower.Classification (FaceSet)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour

def rx : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Recipe:=⟨3,⟨0,by decide⟩,fun i=>if i.val<2 then 1 else if i.val=2 then 4 else 2,{0,1}⟩
def faces (R : Vector (Fin 14 × Fin 14 × Fin 14) 16) : FaceSet 14:=
  Finset.univ.image (fun j : Fin 16=>let t:=R.get j;({t.1,t.2.1,t.2.2}:Finset (Fin 14)))
def edges (G : FaceSet 14):=G.biUnion (fun f=>f.powersetCard 2)
def shellSide (i : Fin 10) : Finset (Fin 14):={shellId i,shellId (i+1)}
def copies (G : FaceSet 14) (e : Finset (Fin 14)):=(G.filter (fun f=>e⊆f)).card

theorem recipe : rx.Valid ∧ rx.width=8 ∧ rx.faces=faces rawFaces ∧ Required rx.faces:=by
  unfold Tour.Recipe.Valid
  native_decide
theorem incidences : (edges rx.faces).card=29 ∧ (∀ e∈edges rx.faces,
    copies rx.faces e=if e∈Finset.univ.image shellSide then 1 else 2) ∧
    (∀ f∈(Finset.univ : Finset (Fin 14)).powersetCard 3,f.powersetCard 2⊆edges rx.faces → f∈rx.faces) :=by native_decide
theorem stars : (List.ofFn (degree rx.faces))=[5,4,8,5] ∧ (shellRows rx.faces).card=2 :=by native_decide
theorem orbit_form : ∃ p : Pose,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit rx.faces p.1 p.2.1 p.2.2=faces normalizedFaces:=by native_decide
theorem missing : lookup rx.faces=none ∧ lookup (faces normalizedFaces)=none:=by native_decide

/-- The complete search over the original 480 poses has no row for this
valid combinatorial input. No continuous placement of the competitor is assumed. -/
theorem invalid_group : group rx.k rx.offset rx.width=false:=by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨H,found⟩:=group_sound rx recipe.1 recipe.2.2.2 h
  exact Option.some_ne_none _ (found.symm.trans missing.1)

theorem invalid_full : checkAll=false:=by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Bool.noConfusion (invalid_group.symm.trans (all_groups h rx recipe.1))

/-- The internal source triangles of the diamond distinguish its two diagonals. -/
def cornerMap (a : Fin 4) (rev : Bool) (i : Fin 4):=if rev then a-i else a+i
theorem fixed_internal_diagonal : ∀ (r : Fin 4) (f : Bool),
    ((sourceTriangles.get 3).image (fun t=>t.image (cornerMap r f))=sourceTriangles.get 3) ↔
    (r=0 ∨ r=2) :=by native_decide

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Gap
