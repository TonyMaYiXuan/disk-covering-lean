module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Fin
meta import Mathlib.Data.Finset.Powerset
meta import Mathlib.Data.Fintype.Defs
meta import Mathlib.Data.Fintype.Basic
public import DiskCovering.N29.Lower.B15.AreaTariff
public import DiskCovering.N29.Lower.Classification.NinePairPrice
meta import DiskCovering.N29.Lower.B15.AreaTariff
meta import DiskCovering.N29.Lower.Classification.NinePairPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenTen
open DiskCovering.N29.Lower.Classification.EightPrice
/- Original block-size and candidate cap inputs:
1c5bc069497f49aaa6eabdc6b6d3e069a7ada9b6fba6a417bfd705d2f8763074  the offline certificate generator
fef6af16eeb41d972cff8f766ec9cddb36c41fac2fea2e0e48fd6eb1630c76fc  the exact certificate input
-/
def rule0 : B15.Classification.FifteenArea.Tariff := ⟨28/5,27/2,9,267/100⟩
def edges0 : DiskCovering.N29.Lower.Classification.NinePair.Tariff := ⟨2/27,73/135,1/3,9481/22500,13931/45000⟩
theorem single0 : run edges0.single vDomain dDomain 24=true := by native_decide
theorem pair0 : DiskCovering.N29.Lower.Classification.NinePair.pairRun edges0 vDomain dDomain 24=true := by native_decide
def rule1 : B15.Classification.FifteenArea.Tariff := ⟨20,25,10,777/100⟩
def edges1 : DiskCovering.N29.Lower.Classification.NinePair.Tariff := ⟨1/25,3/5,1/5,334/625,2113/5000⟩
theorem single1 : run edges1.single vDomain dDomain 24=true := by native_decide
theorem pair1 : DiskCovering.N29.Lower.Classification.NinePair.pairRun edges1 vDomain dDomain 24=true := by native_decide
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenTen
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
abbrev Site := Fin 13
abbrev Face := Finset Site
abbrev Complex := Finset Face
def shellSite (j : Fin 10) : Site := ⟨j.val,by omega⟩
def admissiblePair (i j : Site) : Bool :=
  decide (i≠j ∧ (10 ≤ i.val ∨ 10≤j.val ∨ (i.val+10-j.val)%10≤3 ∨ (j.val+10-i.val)%10≤3))
namespace Catalog
def triples : List Face :=
  (List.finRange 13).flatMap fun a=>(List.finRange 13).flatMap fun b=>
    if a<b then ((List.finRange 13).filter (fun c=>decide (b<c))).map (fun c=>({a,b,c}:Face)) else []
def boundary : Complex := Finset.univ.image (fun j : Fin 10=>({shellSite j,shellSite (finRotate 10 j)}:Face))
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
  G.card=14 ∧ G⊆admissible ∧ (Catalog.skeleton G).card=26 ∧
  Catalog.boundary⊆Catalog.skeleton G ∧
  (∀ e∈Catalog.skeleton G,atEdge G e=quota e) ∧ Flag G (Catalog.skeleton G) ∧
  ∀ i:Site,10 ≤ i.val → 4≤atVertex G i ∧ atVertex G i≤9
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
