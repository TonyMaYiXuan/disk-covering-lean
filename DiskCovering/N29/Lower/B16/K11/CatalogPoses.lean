module

public import DiskCovering.N29.Lower.B16.K11.Chord
public import DiskCovering.N29.Lower.B16.K11.Names
meta import DiskCovering.N29.Lower.B16.K11.Chord
meta import DiskCovering.N29.Lower.B16.K11.Names

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog
open DiskCovering.N29.Lower.Classification (FaceSet)
abbrev Site := Fin 13
abbrev Pose := Fin 11 × Bool × Bool
def triples : List (Finset Site) :=
  (List.finRange 13).flatMap fun a=>(List.finRange 13).flatMap fun b=>
    if a<b then ((List.finRange 13).filter (fun c=>decide (b<c))).map (fun c=>({a,b,c}:Finset Site)) else []
def numberAt (word i : Nat) := (word >>> (9*i))%512
def unpack (word : Nat) : FaceSet 13 :=
  ((List.range 13).map (fun i=>(triples[numberAt word i]?).getD ∅)).toFinset
def permute (p : Pose) (i : Site) : Site :=
  if h : i.val<11 then ⟨(p.1.val+(if p.2.1 then 11-i.val else i.val))%11,by omega⟩
  else if p.2.2 then ⟨23-i.val,by omega⟩ else i
theorem symmetry : ∀ p : Pose,∀ i j : Site,permute p i=permute p j→i=j := by native_decide
def embedding (p : Pose) : Site ↪ Site := ⟨permute p,symmetry p⟩
def moved (code : Nat) (p : Pose) := (unpack code).image (fun f=>f.map (embedding p))
def boundary : FaceSet 13 := Finset.univ.image (fun j : Fin 11=>({(⟨j.val,by omega⟩:Site),⟨(j.val+1)%11,by omega⟩}:Finset Site))
def skeleton (fs : FaceSet 13) : FaceSet 13 := fs.biUnion (fun f=>f.powersetCard 2)
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
open DiskCovering.N29.Lower.Classification (FaceSet)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked
def allowed (i j : Fin 13) : Prop := i≠j ∧ ∀ (x y : Fin 11),i.val=x.val → j.val=y.val → Chord.close x y
instance (i j : Fin 13) : Decidable (allowed i j) := by unfold allowed Chord.close;infer_instance
def shellSite (i : Fin 11) : Fin 13 := Fin.castAdd 2 i
def edgeTrace (es : FaceSet 13) (i : Fin 11) : List Nat→Bool
  | []=>true
  | k::ks=>decide (({shellSite i,shellSite (slot i k)}:Finset (Fin 13))∈es) && edgeTrace es (slot i k) ks
def steps : ℕ → List (List ℕ)
  | 0=>[[]]
  | n+1=>[1,2,3,4].flatMap (fun a : ℕ=>(steps n).map (List.cons a))
def cuts := (steps 3++steps 4).filter (fun ks=>decide (ks.sum=11))
def noShortCycle (es : FaceSet 13) := (List.finRange 11).all fun i=>cuts.all fun ks=> !edgeTrace es i ks
theorem actualCuts : cuts.all (fun ks=>decide (ks.sum=11 ∧ ks.length≤4 ∧ ∀ k∈ks,k≤4))=true :=by native_decide
def admissible : FaceSet 13 := Catalog.triples.toFinset.filter (fun f=>∀ i∈f,∀ j∈f,i≠j→allowed i j)
def possibleEdges : FaceSet 13 := (Finset.univ.powersetCard 2).filter (fun e=>∀ i∈e,∀ j∈e,i≠j→allowed i j)
theorem all_triples : Catalog.triples.toFinset=(Finset.univ:Finset (Fin 13)).powersetCard 3 := by native_decide

def Flag (fs es : FaceSet 13) : Prop := ∀ i j k : Fin 13,({i,j}:Finset (Fin 13))∈es→
    ({j,k}:Finset (Fin 13))∈es→({k,i}:Finset (Fin 13))∈es→({i,j,k}:Finset (Fin 13))∈fs
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators

abbrev Site := Fin 13
abbrev Complex := FaceSet 13
abbrev Face := Finset Site
def atEdge (F : Complex) (e : Face) := (F.filter (fun t=>e⊆t)).card
def atVertex (F : Complex) (i : Site) := (F.filter (fun t=>i∈t)).card
def quota (e : Face) : ℕ := if e∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary then 1 else 2
def required (G : Complex) : Prop :=
  G.card=13 ∧ G⊆admissible ∧ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton G).card=25 ∧
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary⊆DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton G ∧
  (∀ e∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton G,atEdge G e=quota e) ∧ Flag G (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton G) ∧
  (∀ i : Site,11≤ i.val → 4≤atVertex G i ∧ atVertex G i≤9) ∧ noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton G)=true

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

private theorem sub_image {m n : ℕ} (e : Fin m↪Fin n) (a b : Finset (Fin m)) : a.map e⊆b.map e ↔ a⊆b := by
  constructor
  · intro h i m;exact Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨i,m,rfl⟩)) |>.elim (fun j ⟨m,h⟩=>e.injective h ▸ m)
  · intro h j m;obtain ⟨i,a,rfl⟩:=Finset.mem_map.mp m;exact Finset.mem_map.mpr ⟨_,h a,rfl⟩
private theorem injective_map {m n : ℕ} (e : Fin m↪Fin n) : Function.Injective (fun t : Finset (Fin m)=>t.map e) := by
  intro a b h
  exact Finset.Subset.antisymm ((sub_image e a b).mp h.le) ((sub_image e b a).mp h.ge)

theorem edge_count (L : Labels D Q P) (e : Face) :
    atEdge L.faces e=((onBlock D.labels.1 Q).filter (fun f=>e.map L.core⊆f)).card := by
  have matching : (L.faces.filter (fun f=>e⊆f)).image (fun f=>f.map L.core)=
      (onBlock D.labels.1 Q).filter (fun f=>e.map L.core⊆f) := by
    rw [←L.real.1]
    ext f
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨inF,sub⟩,rfl⟩;exact ⟨⟨a,inF,rfl⟩,(sub_image L.core _ _).mpr sub⟩
    · rintro ⟨⟨a,inF,rfl⟩,sub⟩;exact ⟨a,⟨inF,(sub_image L.core _ _).mp sub⟩,rfl⟩
  simpa only [atEdge,Finset.card_image_of_injective _ (injective_map L.core)] using congrArg Finset.card matching

theorem rim_image (L : Labels D Q P) (sz : P.size=11) :
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary.image (fun e=>e.map L.core)=cyclicEdges P.vertices := by
  have small (i : Fin P.size) : L.core (shellSite (finCongr sz i))=P.vertices i := L.shell_at i
  have rotate {m : ℕ} (s : m=11) (i : Fin m) : finCongr s (finRotate m i)=finRotate 11 (finCongr s i) := by subst m;rfl
  have describe : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary=Finset.univ.image (fun j : Fin 11=>({shellSite j,shellSite (finRotate 11 j)}:Face)) := by native_decide
  rw [describe,Finset.image_image]
  ext f;simp only [cyclicEdges,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩;let j:=finCongr sz.symm i;refine ⟨j,?_⟩
    have id : finCongr sz j=i := by simp [j]
    simp only [Function.comp_apply,Finset.map_insert,Finset.map_singleton,←id,←rotate,small]
  · rintro ⟨j,rfl⟩;refine ⟨finCongr sz j,?_⟩
    simp only [Function.comp_apply,Finset.map_insert,Finset.map_singleton,←rotate,small]

theorem rim_iff (L : Labels D Q P) (sz : P.size=11) (e : Face) :
    e.map L.core∈cyclicEdges P.vertices ↔ e∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary := by
  rw [←rim_image L sz]
  constructor
  · intro m;obtain ⟨a,h,eq⟩:=Finset.mem_image.mp m
    exact (injective_map L.core eq) ▸ h
  · exact Finset.mem_image_of_mem _

theorem original_incidence (L : Labels D Q P) (sz : P.size=11) {e : Face} (m : e∈L.edges) :
    atEdge L.faces e=quota e := by
  have src := Finset.mem_image_of_mem (fun f : Face => f.map L.core) m
  rw [L.real.2] at src
  rw [edge_count,P.incidence _ src,quota]
  simp only [rim_iff L sz e]

theorem true_skeleton (L : Labels D Q P) (sz : P.size=11) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton L.faces=L.edges := by
  ext e
  constructor
  · intro h;obtain ⟨f,m,sub⟩:=Finset.mem_biUnion.mp h
    obtain ⟨s,two⟩:=Finset.mem_powersetCard.mp sub
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨f.map L.core,(Finset.mem_filter.mp m).2,?_⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨(sub_image L.core e f).mpr s,by simpa using two⟩
  · intro m
    have cnt:=original_incidence L sz m
    have pos : 0<atEdge L.faces e := by rw [cnt,quota];split <;> decide
    obtain ⟨f,h⟩:=Finset.card_pos.mp pos
    obtain ⟨src,sub⟩:=Finset.mem_filter.mp h
    have raw:=(Finset.mem_filter.mp m).2
    obtain ⟨z,_,b⟩:=Finset.mem_biUnion.mp raw
    have two := (Finset.mem_powersetCard.mp b).2
    exact Finset.mem_biUnion.mpr ⟨f,src,Finset.mem_powersetCard.mpr ⟨sub,by simpa using two⟩⟩
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
