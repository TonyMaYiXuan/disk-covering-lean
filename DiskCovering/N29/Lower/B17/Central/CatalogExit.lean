module

public import DiskCovering.N29.Lower.B17.Central.CatalogData
public import DiskCovering.N29.Lower.B17.Unit22Data
meta import DiskCovering.N29.Lower.B17.Central.CatalogData
meta import DiskCovering.N29.Lower.B17.Unit22Data

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical
noncomputable section
def original22 : FaceSet 12 := (DiskCovering.N29.Lower.B17.B17Unit22.faces.map (fun t=>(t.map (Fin.ofNat 12)).toFinset)).toFinset
theorem source : triples.length=220 ∧ triples.Nodup ∧ patterns.size=471 ∧ patterns.toList.Nodup ∧
    patterns.toList.all wellFormed=true ∧ roots.length=194 ∧
    (roots.map (fun s=>(s.family,s.unit))).Nodup ∧
    ((List.range 4).map (fun j=>(roots.filter (fun s=>decide (s.family=j))).length))=[90,21,53,30] ∧
    roots.all (fun s=>decide (s.pattern<patterns.size ∧ (s.family<2 → s.ear=10) ∧ (2≤s.family→s.ear<10)))=true ∧
    (roots.any fun s=>decide (s.family=2 ∧ s.unit=22 ∧ s.disk=8 ∧ s.ear=0 ∧ s.earMask=1 ∧
      unpack (patterns[s.pattern]?.getD 0)=original22))=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
def agrees (L : Labels D Q P hb) (k : Fin 471) (p : Pose) := moved (patterns[k.val]?.getD 0) p=L.faces
def sites (L : Labels D Q P hb) (p : Pose) := (embedding p).trans L.core
attribute [local irreducible] patterns unpack in
theorem transport (L : Labels D Q P hb) (k : Fin 471) (p : Pose) (hit : agrees L k p) :
    (unpack (patterns[k.val]?.getD 0)).image (fun f=>f.map (sites L p))=onBlock D.labels.1 Q := by
  have actual:=L.real.1
  change moved (patterns[k.val]?.getD 0) p=L.faces at hit
  rw [←hit,moved,Finset.image_image] at actual
  simpa only [Function.comp_def,Finset.map_map,sites] using actual

def RealizedShape (L : Labels D Q P hb) (_cover : covers n d r) (k : Fin 471) (p : Pose) : Prop :=
  let fs:=unpack (patterns[k.val]?.getD 0)
  wellFormed (patterns[k.val]?.getD 0)=true ∧ fs.image (fun f=>f.map (sites L p))=onBlock D.labels.1 Q ∧
    ∀ f∈fs,∃ w,inUnitDisk w ∧ (∀ i∈f,sqDist (d (sites L p i)) w≤r^2) ∧
      ∀ i∈f,∀ j∈f,sqDist w (d (sites L p i))=sqDist w (d (sites L p j))

attribute [local irreducible] patterns unpack in
theorem actual (L : Labels D Q P hb) (cover : covers n d r) (k : Fin 471) (p : Pose) (id : agrees L k p) :
    RealizedShape L cover k p := by
  have bound : k.val<patterns.size := by rw [source.2.2.1];exact k.isLt
  have entry : patterns[k.val]?.getD 0∈patterns.toList := by
    rw [Array.getElem?_eq_getElem bound,Option.getD_some]
    exact Array.getElem_mem_toList bound
  refine ⟨List.all_eq_true.mp source.2.2.2.2.1 _ entry,transport L k p id,?_⟩
  intro f m
  have after : f.map (embedding p)∈L.faces := by
    change moved (patterns[k.val]?.getD 0) p=L.faces at id
    rw [←id,moved]
    exact Finset.mem_image_of_mem (fun f : Finset Site=>f.map (embedding p)) m
  obtain ⟨w,h,b,eq⟩:=L.circle cover after
  exact ⟨w,h,fun i mi=>b _ (Finset.mem_map.mpr ⟨_,mi,rfl⟩),
    fun i mi j mj=>eq _ (Finset.mem_map.mpr ⟨_,mi,rfl⟩) _ (Finset.mem_map.mpr ⟨_,mj,rfl⟩)⟩

attribute [local irreducible] patterns unpack in
private theorem model_ok (k : Fin 471) : wellFormed (patterns[k.val]?.getD 0)=true := by
  have h : k.val<patterns.size := by rw [source.2.2.1];exact k.isLt
  apply List.all_eq_true.mp source.2.2.2.2.1
  rw [Array.getElem?_eq_getElem h,Option.getD_some]
  exact Array.getElem_mem_toList h

def Missing (L : Labels D Q P hb) := ∀ k : Fin 471,∀ p : Pose,∃ f∈unpack (patterns[k.val]?.getD 0),
  f.map (sites L p)∉D.labels.1

theorem absent (L : Labels D Q P hb) (count : L.faces.card=12)
    (none : ¬∃ k p,agrees L k p) : Missing L := by
  intro k p
  by_contra! all
  apply none
  refine ⟨k,p,?_⟩
  let fs:=unpack (patterns[k.val]?.getD 0)
  have size : fs.card=12 := (of_decide_eq_true (model_ok k)).1
  have bag : Function.Injective (fun f : Finset Site=>f.map (embedding p)) :=
    Finset.map_injective (embedding p)
  apply Finset.eq_of_subset_of_card_le
  · intro f hm
    obtain ⟨u,mem,rfl⟩:=Finset.mem_image.mp hm
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simpa only [Finset.map_map,sites] using all u mem⟩
  · change L.faces.card≤(fs.image (fun f=>f.map (embedding p))).card
    rw [Finset.card_image_of_injective _ bag,size,count]

def Routed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (cover : covers n d r) : Prop :=
  ∃ L : Labels D Q P hb,L.faces.card=12 ∧ L.edges.card=23 ∧
    ((∃ k p,agrees L k p ∧ RealizedShape L cover k p) ∨ Missing L)
theorem from_original (D : PhysicalDiagram d mark r) (cover : covers n d r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (hs : P.size=10) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) : Routed D Q P hb cover := by
  obtain ⟨L,_,_,_,f,e,_⟩:=frame D cover P hb hn q full
  refine ⟨L,by omega,by omega,?_⟩
  by_cases h : ∃ k p,agrees L k p
  · obtain ⟨k,p,hit⟩:=h
    exact Or.inl ⟨k,p,hit,actual L cover k p hit⟩
  · exact Or.inr (absent L (by omega) h)
end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog
