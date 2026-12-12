module

public import DiskCovering.N28.Lower.Minimality.Flat27.SpokePairs
public import DiskCovering.N28.Lower.Classification.AnnularReading
public import DiskCovering.N28.Lower.Classification.SupportWord

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
open Root (upperRadius)
open DiskCovering.N28.Lower.Minimality.ThreeChain Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 27→Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

structure Anchored where
  shell : Fin 9 ≃ Fin A.rim.size
  rot (i : Fin 9) : shell (i+1)=finRotate A.rim.size (shell i)
  deep : Fin 2 ↪ Fin 27
  image : Finset.univ.map deep=deepSites d
  shared : VoronoiAdjacent d (deep 0) (deep 1)
  first (j : Fin 2) : VoronoiAdjacent d (deep j) (A.rim.vertex (shell 0))
  common : (Finset.univ.filter (fun i : Fin A.rim.size => VoronoiAdjacent d (deep 0) (A.rim.vertex i) ∧
    VoronoiAdjacent d (deep 1) (A.rim.vertex i))).card=2

theorem anchor (h9 : A.rim.size=9) {x y : Fin 27} (hD : deepSites d={x,y}) (xy : x≠y)
    (e : VoronoiAdjacent d x y) (common : (Finset.univ.filter (fun i : Fin A.rim.size =>
      VoronoiAdjacent d x (A.rim.vertex i) ∧ VoronoiAdjacent d y (A.rim.vertex i))).card=2) : Nonempty (Anchored A) := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter (fun i : Fin A.rim.size =>
    VoronoiAdjacent d x (A.rim.vertex i) ∧ VoronoiAdjacent d y (A.rim.vertex i))).card by omega)
  let reading := Classification.AnnularReading.around h9 t false
  have first : reading.map 0=t := Classification.AnnularReading.around_zero h9 t false
  have next (i : Fin 9) : reading.map (i+1)=finRotate A.rim.size (reading.map i) := by
    rw [←finRotate_apply]
    exact reading.step i
  let dp : Fin 2 ↪ Fin 27 := ⟨fun j => if j=0 then x else y,by
    intro i j he; fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨⟨reading.map,next,dp,?_,e,?_,common⟩⟩
  · rw [hD]
    ext a
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · intro j
    rw [first]
    fin_cases j
    · exact (Finset.mem_filter.mp ht).2.1
    · exact (Finset.mem_filter.mp ht).2.2

theorem count_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α≃β) (p : β→Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (e i))).card=(Finset.univ.filter p).card := by
  simp only [Finset.card_filter]
  exact e.sum_comp (fun i => if p i then (1:ℕ) else 0)

namespace Anchored
variable {A} (J : Anchored A)
def sh : Fin 9 ↪ Fin 27 := J.shell.toEmbedding.trans A.rim.vertex
def mask (j : Fin 2) := Finset.univ.filter (fun i : Fin 9 => VoronoiAdjacent d (J.deep j) (J.sh i))
def colors : Pair := (J.mask 0,J.mask 1)

theorem set_eq (j : Fin 2) : set J.colors j=J.mask j := by fin_cases j <;> rfl
theorem hit {i : Fin 9} {j : Fin 2} : i∈set J.colors j ↔ VoronoiAdjacent d (J.deep j) (J.sh i) := by
  rw [J.set_eq]; simp [mask]
theorem deepMem (j : Fin 2) : J.deep j∈deepSites d := by rw [←J.image]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
theorem other (j : Fin 2) : VoronoiAdjacent d (J.deep j) (J.deep (1-j)) := by
  fin_cases j
  · exact J.shared
  · exact J.shared.symm
theorem missing_iff (i : Fin 9) : i∈missing J.colors ↔ ¬HasDeep A (J.shell i) := by
  constructor
  · intro h ⟨v,hv,near⟩
    rw [←J.image] at hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    have hit := (J.hit (j:=j) (i:=i)).mpr near.symm
    fin_cases j
    · exact (Finset.mem_compl.mp h) (Finset.mem_union_left _ hit)
    · exact (Finset.mem_compl.mp h) (Finset.mem_union_right _ hit)
  · intro no
    apply Finset.mem_compl.mpr
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact no ⟨J.deep 0,J.deepMem 0,((J.hit (j:=0)).mp h).symm⟩
    · exact no ⟨J.deep 1,J.deepMem 1,((J.hit (j:=1)).mp h).symm⟩

theorem step_iff (i k : Fin 9) : DiskCovering.N28.Lower.Minimality.ThreeChain.step (J.shell i) (J.shell k) ↔ DiskCovering.N28.Lower.Minimality.ThreeChain.step i k := by
  have cmp : ∀ x : Fin 9,finRotate 9 x=x+1 := by decide
  simp only [DiskCovering.N28.Lower.Minimality.ThreeChain.step,←J.rot,cmp,J.shell.injective.eq_iff]

theorem allowed (Q : originalBlock A.root=interiorSites d) (ears : OnlyEars A) {i k : Fin 9}
    (near : VoronoiAdjacent d (J.sh i) (J.sh k)) : rim J.colors i k := by
  refine ⟨fun h => near.1 (congrArg J.sh h),?_⟩
  rcases shortcut A Q ears near with direct|⟨l,a,b,c⟩
  · exact Or.inl ((J.step_iff i k).mp direct)
  · obtain ⟨t,rfl⟩ := J.shell.surjective l
    exact Or.inr ⟨t,(J.missing_iff t).mpr c,(J.step_iff i t).mp a,(J.step_iff t k).mp b⟩

theorem cover (Q : originalBlock A.root=interiorSites d) {v : Fin 27} (hi : v∈interiorSites d) :
    (∃ j,J.deep j=v) ∨ ∃ i,J.sh i=v := by
  by_cases h : v∈shellSites d
  · have mem : v∈Finset.univ.image A.rim.vertex := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨Q.symm ▸ hi,h⟩
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp mem
    obtain ⟨i,rfl⟩ := J.shell.surjective l
    exact Or.inr ⟨i,hl⟩
  · have mem : v∈deepSites d := Finset.mem_sdiff.mpr ⟨hi,h⟩
    rw [←J.image] at mem
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp mem
    exact Or.inl ⟨j,hj⟩

theorem separate (j : Fin 2) (i : Fin 9) : J.deep j≠J.sh i := fun eq =>
  (Finset.mem_sdiff.mp (J.deepMem j)).2 (eq.symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (J.shell i))).2)

theorem deep_cases (Q : originalBlock A.root=interiorSites d) {j : Fin 2} {v : Fin 27}
    (near : VoronoiAdjacent d (J.deep j) v) : v=J.deep (1-j) ∨ ∃ i∈set J.colors j,J.sh i=v := by
  have hd := Finset.mem_sdiff.mp (J.deepMem j)
  rcases J.cover Q (deep_neighbor_interior hd.1 hd.2 near) with ⟨t,rfl⟩|⟨i,rfl⟩
  · have ne : j≠t := fun h => near.1 (congrArg J.deep h)
    apply Or.inl; apply congrArg J.deep
    fin_cases j <;> fin_cases t <;> simp_all
  · exact Or.inr ⟨i,J.hit.mpr near,rfl⟩

theorem degree (Q : originalBlock A.root=interiorSites d) (j : Fin 2) :
    (neighbors d (J.deep j)).card=(set J.colors j).card+1 := by
  have eq : neighbors d (J.deep j)=insert (J.deep (1-j)) ((set J.colors j).image J.sh) := by
    ext x
    constructor
    · intro h
      rcases J.deep_cases Q (mem_neighbors.mp h) with h|h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr h)
    · intro h
      rcases Finset.mem_insert.mp h with h|h
      · exact mem_neighbors.mpr (h.symm ▸ J.other j)
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact mem_neighbors.mpr (J.hit.mp hi)
  rw [eq,Finset.card_insert_of_notMem (by
    intro h; obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h; exact J.separate _ i hi.symm),
    Finset.card_image_of_injective _ J.sh.injective]

/-- Every spoke has two different original triangles. Their third vertices
are either a common shell neighbor or the other deep label at a port. -/
theorem link_bound (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d) (ears : OnlyEars A)
    (j : Fin 2) (i : Fin 9) (hit : i∈set J.colors j) : 2≤link J.colors j i := by
  let p := J.sh i
  let z := J.deep j
  let B := ((close J.colors i)∩set J.colors j).image J.sh
  let D : Finset (Fin 27) := if i∈ports J.colors then {J.deep (1-j)} else ∅
  have edge := J.hit.mp hit
  have inner := mem_interiorSites.mp (Finset.mem_sdiff.mp (J.deepMem j)).1
  obtain ⟨f,zf,pf⟩ := neighbor_has_face hn inner (mem_neighbors.mpr edge)
  obtain ⟨g,gf,zg,pg⟩ := interior_edge_second_face hn inner f zf pf edge.1
  have third (f : VoronoiFace d) (hz : z∈f.val) (hp : p∈f.val) : ∃ y∈B∪D,f.val={z,p,y} := by
    obtain ⟨y,hy,yz,yp⟩ := Geometry.UnitDiskVoronoi.face_exists_third_label f z p
    have zy := from_face hn hz hy yz.symm
    have py := from_face hn hp hy yp.symm
    refine ⟨y,?_,Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three hn f edge.1 yz.symm yp.symm hz hp hy⟩
    rcases J.deep_cases Q zy with other|⟨k,hk,rfl⟩
    · have also : i∈set J.colors (1-j) := J.hit.mpr (other ▸ py.symm)
      have port : i∈ports J.colors := by
        fin_cases j
        · exact Finset.mem_inter.mpr ⟨hit,also⟩
        · exact Finset.mem_inter.mpr ⟨also,hit⟩
      exact Finset.mem_union_right _ (by simpa [D,port] using other)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,J.allowed Q ears py⟩,hk⟩,rfl⟩)
  obtain ⟨a,ha,fa⟩ := third f zf pf
  obtain ⟨b,hb,gb⟩ := third g zg pg
  have ab : a≠b := fun eq => gf (Subtype.ext (gb.trans ((eq ▸ fa).symm)))
  have size := (Finset.card_le_card (show ({a,b}:Finset (Fin 27))⊆B∪D by
    intro x hx; rcases Finset.mem_insert.mp hx with h|h
    · exact h.symm ▸ ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb)).trans (Finset.card_union_le B D)
  rw [Finset.card_pair ab,show B.card=((close J.colors i)∩set J.colors j).card from
    Finset.card_image_of_injective _ J.sh.injective] at size
  by_cases h : i∈ports J.colors <;> simpa [link,D,h] using size

end Anchored
end
end DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
