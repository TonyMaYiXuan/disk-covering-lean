module

public import DiskCovering.N29.Lower.B15.Four.Drawing

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

/-- The four triangular faces of a four-site clique would saturate all six sides.
Their closure under original-face adjacency contradicts any central patch of more than four faces. -/
theorem no_four_clique (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (large : 4<(onBlock D.labels.1 Q).card) {C : Finset (Fin n)} (size : C.card=4) (inQ : C⊆Q)
    (edges : ∀ x∈C,∀ y∈C,x≠y → y∈neighbors D.labels.1 x) : False := by
  let F:=onBlock D.labels.1 Q
  let all:=C.powersetCard 3
  have card : all.card=4:=by simp [all,Finset.card_powersetCard,size]
  have original {f} (m : f∈all) : f∈F:=by
    obtain ⟨sub,num⟩:=Finset.mem_powersetCard.mp m
    obtain ⟨x,y,z,xy,xz,yz,id⟩:=Finset.card_eq_three.mp num
    rw [id] at sub ⊢
    have xC:=sub (Finset.mem_insert_self _ _)
    have yC : y∈C:=sub (by simp)
    have zC : z∈C:=sub (by simp)
    exact Finset.mem_filter.mpr ⟨original_three D (edges x xC y yC xy) (edges y yC z zC yz)
      (edges z zC x xC xz.symm),sub.trans inQ⟩
  have step (f) (fm : f∈F) (g) (gm : g∈F) (share : Share f g) (known : f∈all) : g∈all:=by
    obtain ⟨x,xf,y,yf,ne,xg,yg⟩:=share
    let p : Finset (Fin n):={x,y}
    have pair : p⊆C:=Finset.insert_subset_iff.mpr ⟨(Finset.mem_powersetCard.mp known).1 xf,
      Finset.singleton_subset_iff.mpr ((Finset.mem_powersetCard.mp known).1 yf)⟩
    have num : (C\p).card=2:=by
      have split:=Finset.card_sdiff_add_card_eq_card pair
      have two : p.card=2:=by simp [p,ne]
      omega
    obtain ⟨u,v,uv,split⟩:=Finset.card_eq_two.mp num
    have uf:=Finset.mem_sdiff.mp (split.symm ▸ Finset.mem_insert_self u {v})
    have vf:=Finset.mem_sdiff.mp (split.symm ▸ Finset.mem_insert_of_mem (b := u) (Finset.mem_singleton_self v))
    have face (z : Fin n) (inside : z∈C) (outside : z∉p) : insert z p∈all :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨inside,pair⟩,by
        rw [Finset.card_insert_of_notMem outside];simp [p,ne]⟩
    have l:=face u uf.1 uf.2
    have h:=face v vf.1 vf.2
    have differ : insert u p≠insert v p:=by
      intro eq
      exact (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self u p)).elim uv uf.2
    by_cases either : insert u p=g
    · exact either ▸ l
    have eq:=across_pair ne (Finset.mem_filter.mp (original l)).1 (Finset.mem_filter.mp (original h)).1
      (Finset.mem_filter.mp gm).1 (by simp [p]) (by simp [p]) (by simp [p]) (by simp [p]) xg yg differ either
    exact eq ▸ h
  obtain ⟨f,first⟩:=Finset.card_pos.mp (by omega : 0<all.card)
  have sub : F⊆all:=fun g gm=>propagate A attach (fun t=>t∈all) step (original first) gm first
  have max : F.card≤all.card := Finset.card_le_card sub
  change 4<F.card at large
  omega

def adjacentDeep (D : PhysicalDiagram d mark r) (s : Fin n) (w : Fin 4 ↪ Fin n) :=
  Finset.univ.filter (fun i=>w i∈neighbors D.labels.1 s)
def localSides (k : Fin 4) (U : Finset (Fin 4)) := (sourceSides.get k).filter (fun e=>e⊆U)

/-- On every physical shell vertex the local SDD graph is exactly the induced subgraph
of the four source deep sites which touch that shell vertex. -/
theorem junction_induced {k : Fin 4} {w : Fin 4 ↪ Fin n} {s : Fin n} {H : Finset (Fin n)}
    (sQ : s∈Q) (sh : s∉H) (sites : Finset.univ.image w=H)
    (sides : (sourceSides.get k).image (fun e=>e.image w)=innerEdges (onBlock (diskEdges D.labels.1) Q) H)
    (e : Finset (Fin 4)) (em : e∈sourceSides.get k) :
    insert s (e.image w)∈onBlock D.labels.1 Q ↔ e⊆adjacentDeep D s w := by
  have edge:=Finset.mem_filter.mp (sides ▸ Finset.mem_image_of_mem (fun e : Finset (Fin 4)=>e.image w) em)
  have original:=(Finset.mem_filter.mp edge.1).1
  obtain ⟨f,_,two⟩:=Finset.mem_biUnion.mp original
  have sz:=(Finset.mem_powersetCard.mp two).2
  rw [Finset.card_image_of_injective _ w.injective] at sz
  obtain ⟨a,b,ab,rfl⟩:=Finset.card_eq_two.mp sz
  have deep (i : Fin 4) : w i∈H:=sites ▸ Finset.mem_image_of_mem w (Finset.mem_univ _)
  have ne (i : Fin 4) : s≠w i:=fun eq=>sh (eq.symm ▸ deep i)
  simp only [Finset.image_insert,Finset.image_singleton] at original edge ⊢
  constructor
  · intro m
    have t:=(Finset.mem_filter.mp m).1
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent_of_face t (ne a) (by simp) (by simp)⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent_of_face t (ne b) (by simp) (by simp)⟩)⟩
  · intro sub
    have sa:=(Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2
    have sb:=(Finset.mem_filter.mp (sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    exact Finset.mem_filter.mpr ⟨original_three D sa (mem_neighbors.mpr original) (neighbor_symm sb),
      Finset.insert_subset_iff.mpr ⟨sQ,(Finset.mem_filter.mp edge.1).2⟩⟩

theorem no_local_triangle (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (large : 4<(onBlock D.labels.1 Q).card) {k : Fin 4} {w : Fin 4 ↪ Fin n} {H : Finset (Fin n)} {s : Fin n}
    (hq : H⊆Q) (sQ : s∈Q) (sh : s∉H) (_sites : Finset.univ.image w=H)
    (faces : (sourceTriangles.get k).image (fun f=>f.image w)=(onBlock D.labels.1 Q).filter (fun f=>f⊆H)) :
    ∀ f∈sourceTriangles.get k,¬f⊆adjacentDeep D s w := by
  intro f fm sub
  let T:=f.image w
  have all:=Finset.mem_filter.mp (faces ▸ Finset.mem_image_of_mem (fun f : Finset (Fin 4)=>f.image w) fm)
  have orig:=(Finset.mem_filter.mp all.1).1
  have toH : T⊆H:=all.2
  have ne : s∉T:=fun h=>sh (toH h)
  have rad {z} (m : z∈T) : z∈neighbors D.labels.1 s:=by
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp m;exact (Finset.mem_filter.mp (sub im)).2
  apply no_four_clique A attach large (C:=insert s T)
  · rw [Finset.card_insert_of_notMem ne,(D.incidences.faces _ orig).1]
  · exact Finset.insert_subset_iff.mpr ⟨sQ,toH.trans hq⟩
  · intro x xm y ym xy
    rcases Finset.mem_insert.mp xm with rfl|xt <;>rcases Finset.mem_insert.mp ym with rfl|yt
    · exact (xy rfl).elim
    · exact rad yt
    · exact neighbor_symm (rad xt)
    · exact adjacent_of_face orig xy xt yt

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
