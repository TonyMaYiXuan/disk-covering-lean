module

public import DiskCovering.N29.Lower.Classification.OriginalFilling
meta import DiskCovering.N29.Lower.Classification.OriginalFilling

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (FaceSet)

def sourceSides : Vector (FaceSet 4) 4 := #v[
  {{0,1},{1,2},{2,3}},
  {{0,1},{0,2},{0,3}},
  {{0,1},{0,2},{0,3},{1,2}},
  {{0,1},{0,2},{0,3},{1,2},{2,3}}]

def sourceTriangles : Vector (FaceSet 4) 4 := #v[
  ∅,
  ∅,
  {{0,1,2}},
  {{0,1,2},{0,2,3}}]

def sourceWalk : Vector (List (Fin 4)) 4 := #v[[0,1,2,3,2,1],[0,1,0,2,0,3],[0,1,2,0,3],[0,1,2,3]]

def permTable : Vector (Vector (Fin 4) 4) 24 := #v[
  #v[0,1,2,3],
  #v[0,1,3,2],
  #v[0,2,1,3],
  #v[0,2,3,1],
  #v[0,3,1,2],
  #v[0,3,2,1],
  #v[1,0,2,3],
  #v[1,0,3,2],
  #v[1,2,0,3],
  #v[1,2,3,0],
  #v[1,3,0,2],
  #v[1,3,2,0],
  #v[2,0,1,3],
  #v[2,0,3,1],
  #v[2,1,0,3],
  #v[2,1,3,0],
  #v[2,3,0,1],
  #v[2,3,1,0],
  #v[3,0,1,2],
  #v[3,0,2,1],
  #v[3,1,0,2],
  #v[3,1,2,0],
  #v[3,2,0,1],
  #v[3,2,1,0]]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (FaceSet)

def pairs : FaceSet 4 := Finset.univ.powersetCard 2
def triangles (G : FaceSet 4) : FaceSet 4 :=
  (Finset.univ.powersetCard 3).filter fun f=>f.powersetCard 2⊆G

abbrev Connected (G : FaceSet 4) : Prop :=
  ∀ U : Finset (Fin 4),U.Nonempty → U≠Finset.univ → ∃ i∈U,∃ j∉U,({i,j}:Finset (Fin 4))∈G

abbrev rename (p : Fin 24) (a : Fin 4) := (permTable.get p).get a

theorem perm_injective : ∀ p : Fin 24,Function.Injective (rename p) := by native_decide
theorem perm_image : ∀ p : Fin 24,Finset.univ.image (rename p)=Finset.univ := by native_decide

private instance connectedDecidable (G : FaceSet 4) : Decidable (Connected G) := by
  unfold Connected
  infer_instance

/-- All sixty-four simple four-site graphs are checked, together with the identical deep labelling of their true triangles. -/
theorem graph_cases : ∀ G : ↥pairs.powerset,Connected G.val → G.val.card=3+(triangles G.val).card →
    ∃ k : Fin 4,∃ p : Fin 24,
      G.val=(sourceSides.get k).image (fun e=>e.image (rename p)) ∧
      triangles G.val=(sourceTriangles.get k).image (fun f=>f.image (rename p)) := by native_decide

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
