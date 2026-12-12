module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Fin
meta import Mathlib.Data.Finset.Powerset
meta import Mathlib.Data.Fintype.Defs
meta import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
abbrev Site := Fin 14
abbrev Face := Finset Site
abbrev Complex := Finset Face
def shellSite (j : Fin 11) : Site := ⟨j.val,by omega⟩
def admissiblePair (i j : Site) : Bool :=
  decide (i≠j ∧ (11 ≤ i.val ∨ 11 ≤ j.val ∨ (i.val+11-j.val)%11≤3 ∨ (j.val+11-i.val)%11≤3))
namespace Catalog
def triples : List Face :=
  (List.finRange 14).flatMap fun a=>(List.finRange 14).flatMap fun b=>
    if a<b then ((List.finRange 14).filter (fun c=>decide (b<c))).map (fun c=>({a,b,c}:Face)) else []
def boundary : Complex := Finset.univ.image (fun j : Fin 11=>({shellSite j,shellSite (finRotate 11 j)}:Face))
def skeleton (fs : Complex) : Complex := fs.biUnion (fun f=>f.powersetCard 2)
end Catalog
def admissible : Complex := Catalog.triples.toFinset.filter (fun f=>∀ i∈f,∀ j∈f,i≠j→admissiblePair i j=true)
def possibleEdges : Complex := (Finset.univ.powersetCard 2).filter (fun e=>∀ i∈e,∀ j∈e,i≠j→admissiblePair i j=true)
theorem all_triples : Catalog.triples.toFinset=(Finset.univ:Finset Site).powersetCard 3 := by native_decide
def atEdge (F : Complex) (e : Face) := (F.filter (fun t=>e⊆t)).card
def atVertex (F : Complex) (i : Site) := (F.filter (fun t=>i∈t)).card
def quota (e : Face) : ℕ := if e∈Catalog.boundary then 1 else 2
def Flag (fs es : Complex) : Prop := ∀ i j k : Site,({i,j}:Face)∈es→
    ({j,k}:Face)∈es→({k,i}:Face)∈es→({i,j,k}:Face)∈fs
def required (G : Complex) : Prop :=
  G.card=15 ∧ G⊆admissible ∧ (Catalog.skeleton G).card=28 ∧
  Catalog.boundary⊆Catalog.skeleton G ∧
  (∀ e∈Catalog.skeleton G,atEdge G e=quota e) ∧ Flag G (Catalog.skeleton G) ∧
  ∀ i:Site,11 ≤ i.val → 5≤atVertex G i ∧ atVertex G i≤8
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
