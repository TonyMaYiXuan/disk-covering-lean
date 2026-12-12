module

public import DiskCovering.N29.Lower.B17.Central.ShortFaces
meta import DiskCovering.N29.Lower.B17.Central.ShortFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators

abbrev Site := Fin 12
abbrev Complex := FaceSet 12
abbrev Face := Finset Site
def atEdge (F : Complex) (e : Face) := (F.filter (fun t=>e⊆t)).card
def atVertex (F : Complex) (i : Site) := (F.filter (fun t=>i∈t)).card
def quota (e : Face) : ℕ := if e∈DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary then 1 else 2
def required (G : Complex) : Prop :=
  G.card=12 ∧ G⊆admissible ∧ (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton G).card=23 ∧
  DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary⊆DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton G ∧
  (∀ e∈DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton G,atEdge G e=quota e) ∧ Flag G (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton G) ∧
  4≤atVertex G 10 ∧ 4≤atVertex G 11 ∧ noQuadrilateral (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton G)=true

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q D.labels.1}

private theorem sub_image {m n : ℕ} (e : Fin m↪Fin n) (a b : Finset (Fin m)) : a.map e⊆b.map e ↔ a⊆b := by
  constructor
  · intro h i m;exact Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨i,m,rfl⟩)) |>.elim (fun j ⟨m,h⟩=>e.injective h ▸ m)
  · intro h j m;obtain ⟨i,a,rfl⟩:=Finset.mem_map.mp m;exact Finset.mem_map.mpr ⟨_,h a,rfl⟩
private theorem injective_map {m n : ℕ} (e : Fin m↪Fin n) : Function.Injective (fun t : Finset (Fin m)=>t.map e) := by
  intro a b h
  exact Finset.Subset.antisymm ((sub_image e a b).mp h.le) ((sub_image e b a).mp h.ge)

theorem edge_count (L : Labels D Q P hb) (e : Face) :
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

theorem rim_image (L : Labels D Q P hb) (sz : P.size=10) :
    DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary.image (fun e=>e.map L.core)=cyclicEdges P.vertices := by
  have small (i : Fin P.size) : L.core (shellSite (finCongr sz i))=P.vertices i := L.shell_at i
  have rotate {m : ℕ} (s : m=10) (i : Fin m) : finCongr s (finRotate m i)=finRotate 10 (finCongr s i) := by subst m;rfl
  have describe : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary=Finset.univ.image (fun j : Fin 10=>({shellSite j,shellSite (finRotate 10 j)}:Face)) := by native_decide
  have mapped (j : Fin P.size) :
      ({shellSite (finCongr sz j),shellSite (finRotate 10 (finCongr sz j))}:Face).map L.core =
      {P.vertices j,P.vertices (finRotate P.size j)} := by
    simp only [Finset.map_insert,Finset.map_singleton,←rotate,small]
  rw [describe,Finset.image_image]
  ext f;simp only [cyclicEdges,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩;let j:=finCongr sz.symm i;refine ⟨j,?_⟩
    have id : finCongr sz j=i := by simp [j]
    change {P.vertices j,P.vertices (finRotate P.size j)} =
      ({shellSite i,shellSite (finRotate 10 i)}:Face).map L.core
    rw [←id,mapped]
  · rintro ⟨j,rfl⟩
    exact ⟨finCongr sz j,mapped j⟩

theorem rim_iff (L : Labels D Q P hb) (sz : P.size=10) (e : Face) :
    e.map L.core∈cyclicEdges P.vertices ↔ e∈DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary := by
  rw [←rim_image L sz]
  constructor
  · intro m;obtain ⟨a,h,eq⟩:=Finset.mem_image.mp m
    exact (injective_map L.core eq) ▸ h
  · exact Finset.mem_image_of_mem _

theorem original_incidence (L : Labels D Q P hb) (sz : P.size=10) {e : Face} (m : e∈L.edges) :
    atEdge L.faces e=quota e := by
  have src : e.map L.core∈onBlock (diskEdges D.labels.1) Q := by
    rw [←L.real.2]
    exact Finset.mem_image_of_mem (fun f : Face=>f.map L.core) m
  rw [edge_count,P.incidence _ src,quota]
  simp only [rim_iff L sz e]

theorem true_skeleton (L : Labels D Q P hb) (sz : P.size=10) : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton L.faces=L.edges := by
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
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
