module

public import DiskCovering.N29.Lower.B15.Four.GraphCases
public import DiskCovering.N29.Lower.B15.Four.ShellCount

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim ShellPatch diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def DeepShape (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  let H:=Q\shell Q (positiveOwners d) D.labels.1
  ∃ (k : Fin 4) (vertex : Fin 4 ↪ Fin n),Finset.univ.image vertex=H ∧
    (sourceSides.get k).image (fun e=>e.image vertex)=innerEdges (onBlock (diskEdges D.labels.1) Q) H ∧
    (sourceTriangles.get k).image (fun f=>f.image vertex)=(onBlock D.labels.1 Q).filter (fun f=>f⊆H)

private theorem family_image {b : Fin 4→Fin n} (inj : Function.Injective b) {H : Finset (Fin n)}
    (all : Finset.univ.image b=H) (T : FaceSet n) (k : ℕ)
    (sub : ∀ f∈T,f⊆H) (num : ∀ f∈T,f.card=k) :
    ((Finset.univ.powersetCard k).filter (fun f=>f.image b∈T)).image (fun f=>f.image b)=T := by
  ext f
  constructor
  · intro m
    obtain ⟨s,hm,rfl⟩:=Finset.mem_image.mp m
    exact (Finset.mem_filter.mp hm).2
  · intro fm
    let X:=Finset.univ.filter (fun i=>b i∈f)
    have same : X.image b=f := by
      ext z
      constructor
      · intro m;obtain ⟨i,hm,rfl⟩:=Finset.mem_image.mp m;exact (Finset.mem_filter.mp hm).2
      · intro m
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (all.symm ▸ sub f fm m)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩
    have sz : X.card=k:=by rw [←Finset.card_image_of_injective _ inj,same,num f fm]
    exact Finset.mem_image.mpr ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩,same.symm ▸ fm⟩,same⟩

theorem shape_of_count {H : Finset (Fin n)} (defH : H=Q\shell Q (positiveOwners d) D.labels.1) (card : H.card=4)
    (conn : DeepConnected D Q)
    (number : (innerEdges (onBlock (diskEdges D.labels.1) Q) H).card=3+((onBlock D.labels.1 Q).filter (fun f=>f⊆H)).card) :
    DeepShape D Q := by
  let b:=H.orderEmbOfFin card
  have bi : Function.Injective b:=b.injective
  have bz (i : Fin 4) : b i∈H:=H.orderEmbOfFin_mem card _
  have bQ (i : Fin 4) : b i∈Q:=(Finset.mem_sdiff.mp (defH ▸ bz i)).1
  have sites : Finset.univ.image b=H:=by dsimp only [b];rw [Finset.image_orderEmbOfFin_univ]
  let E:=innerEdges (onBlock (diskEdges D.labels.1) Q) H
  let F:=(onBlock D.labels.1 Q).filter (fun f=>f⊆H)
  let G:=pairs.filter (fun e=>e.image b∈E)
  let J:=(Finset.univ.powersetCard 3).filter (fun f=>f.image b∈F)
  have esize (e) (h : e∈E) : e.card=2 := by
    obtain ⟨f,_,pair⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    exact (Finset.mem_powersetCard.mp pair).2
  have sided : G.image (fun e=>e.image b)=E:=family_image bi sites E 2 (fun _ m=>(Finset.mem_filter.mp m).2) esize
  have tri : J.image (fun f=>f.image b)=F:=family_image bi sites F 3 (fun _ m=>(Finset.mem_filter.mp m).2)
    (fun f m=>(D.incidences.faces f (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1).1)
  have pair {i j : Fin 4} (ij : i≠j) :
      ({i,j}:Finset (Fin 4))∈G ↔ b j∈neighbors D.labels.1 (b i) := by
    constructor
    · intro h
      have both:=(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1).1
      exact mem_neighbors.mpr (by simpa using both)
    · intro m
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ij]⟩,?_⟩
      change _∈innerEdges _ H
      simp only [Finset.image_insert,Finset.image_singleton]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_neighbors.mp m,by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,bQ,and_self]⟩,by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,bz,and_self]⟩
  have cliques : triangles G=J := by
    ext f
    simp only [triangles,J,Finset.mem_filter]
    apply and_congr_right
    intro three
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩:=Finset.card_eq_three.mp (Finset.mem_powersetCard.mp three).2
    constructor
    · intro S
      have side {x y : Fin 4} (ne : x≠y) (incl : ({x,y}:Finset (Fin 4))⊆{i,j,k}) :=
        (pair ne).mp (S (Finset.mem_powersetCard.mpr ⟨incl,Finset.card_pair ne⟩))
      have real:=original_three D (side ij (by simp))
        (side jk (by simp)) (side ik.symm (by
          intro x hx
          rcases Finset.mem_insert.mp hx with hx|hx
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simpa only [Finset.mem_singleton] using hx))
          · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hx))))
      simp only [Finset.image_insert,Finset.image_singleton]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨real,by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,bQ,and_self]⟩,by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,bz,and_self]⟩
    · intro inF e hm
      obtain ⟨x,y,ne,eq⟩:=Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hm).2
      have sub:=eq ▸ (Finset.mem_powersetCard.mp hm).1
      rw [eq]
      have real:=(Finset.mem_filter.mp (Finset.mem_filter.mp inF).1).1
      apply (pair ne).mpr (adjacent_of_face real (bi.ne ne) _ _)
      · exact Finset.mem_image_of_mem b (sub (Finset.mem_insert_self _ _))
      · exact Finset.mem_image_of_mem b (sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have linked : Connected G := by
    intro U start proper
    by_contra! no
    let ok (x : Fin n):=x∈U.image b
    have carry (x) (xh : x∈Q\shell Q (positiveOwners d) D.labels.1) (y) (yh : y∈Q\shell Q (positiveOwners d) D.labels.1)
        (adj : y∈neighbors D.labels.1 x) (u : ok x) : ok y := by
      obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp u
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (sites.symm ▸ defH.symm ▸ yh)
      by_cases found : j∈U
      · exact Finset.mem_image_of_mem b found
      have ne : i≠j:=fun e=>found (e ▸ im)
      exact (no i im j found ((pair ne).mpr adj)).elim
    obtain ⟨i,im⟩:=start
    apply proper
    apply Finset.eq_univ_of_forall
    intro j
    have all:=conn ok carry (b i) (defH ▸ bz i) (Finset.mem_image_of_mem b im) (b j) (defH ▸ bz j)
    obtain ⟨u,um,e⟩:=Finset.mem_image.mp all
    exact bi e ▸ um
  have inject : Function.Injective (fun f : Finset (Fin 4)=>f.image b):=Finset.image_injective bi
  have eqnumber : G.card=3+(triangles G).card:=by
    rw [cliques,←Finset.card_image_of_injective G inject,←Finset.card_image_of_injective J inject,sided,tri]
    exact number
  obtain ⟨k,p,gs,fs⟩:=graph_cases ⟨G,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩ linked eqnumber
  let w : Fin 4 ↪ Fin n:=⟨fun i=>b (rename p i),bi.comp (perm_injective p)⟩
  have ws : Finset.univ.image w=H:=by
    change Finset.univ.image (b ∘ rename p)=_
    rw [←Finset.image_image,perm_image,sites]
  have sides : (sourceSides.get k).image (fun e=>e.image w)=E:=by
    change G = _ at gs
    rw [←sided,gs,Finset.image_image]
    apply Finset.image_congr
    intro e _
    change e.image (b ∘ rename p) = (e.image (rename p)).image b
    rw [Finset.image_image]
  have faces : (sourceTriangles.get k).image (fun f=>f.image w)=F:=by
    change triangles G = _ at fs
    rw [←tri,←cliques,fs,Finset.image_image]
    apply Finset.image_congr
    intro f _
    change f.image (b ∘ rename p) = (f.image (rename p)).image b
    rw [Finset.image_image]
  exact ⟨k,w,ws.trans defH,defH ▸ sides,defH ▸ faces⟩

theorem original {m : ℕ} {v o : Fin m→Fin n} (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (ps : P.size=m) (hq : Q.card=14)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (short : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.Actual D Q v) (trim : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (linked : m=10 → DeepConnected D Q)
    (size : m=10) : DeepShape D Q := by
  rw [size] at ps
  subst m
  let S:=shell Q (positiveOwners d) D.labels.1
  have sc : S.card=10:=by change (shell Q (positiveOwners d) D.labels.1).card=10;rw [←L.2.1,Finset.card_image_of_injective _ L.1];simp
  have Z:=(Finset.card_sdiff_add_card_eq_card (show S⊆Q from fun _ h=>(Finset.mem_filter.mp h).1))
  exact shape_of_count (H:=Q \ S) rfl (by omega) (linked rfl) (edge_triangle_count A P ps hq L (short rfl) (trim rfl))

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
