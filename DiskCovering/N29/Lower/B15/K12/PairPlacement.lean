module

public import DiskCovering.N29.Lower.B15.K12.PairRing

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
abbrev Vtx:=S⊕Bool
abbrev F (D : PhysicalDiagram d mark r):=D.labels.1
def label (v : S→Fin n) (x y : Fin n) : Vtx→Fin n:=Sum.elim v (fun h=>if h then y else x)
def related (F : FaceSet n) (b : Vtx→Fin n) (i j : Vtx):=b j∈neighbors F (b i)
def common (F : FaceSet n) (b : Vtx→Fin n) (i j : Vtx):=Finset.univ.filter (fun t=>related F b i t ∧ related F b j t)

theorem labelled {v : S→Fin n} {x y : Fin n} (ne : x≠y) (inj : Function.Injective v)
    (shells : Finset.univ.image v=shell Q (positiveOwners d) D.labels.1) (deep : Q\shell Q (positiveOwners d) D.labels.1={x,y}) :
    Function.Injective (label v x y) ∧ Finset.univ.image (label v x y)=Q := by
  have sh (i : S) : v i∈shell Q (positiveOwners d) D.labels.1:=shells ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have xd : x∈Q\shell Q (positiveOwners d) D.labels.1:=deep.symm ▸ Finset.mem_insert_self x {y}
  have yd : y∈Q\shell Q (positiveOwners d) D.labels.1:=deep.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y)
  have vx (i) : v i≠x:=fun h=>(Finset.mem_sdiff.mp xd).2 (h ▸ sh i)
  have vy (i) : v i≠y:=fun h=>(Finset.mem_sdiff.mp yd).2 (h ▸ sh i)
  constructor
  · intro i j eq
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact congrArg Sum.inl (inj eq)
      | inr j=>cases j <;> simp_all [label]
    | inr i=>
      cases j with
      | inl j=>cases i <;> simp_all [label,Ne.symm (vx j),Ne.symm (vy j)]
      | inr j=>cases i <;>cases j <;>simp_all [label,Ne.symm ne]
  · ext z
    constructor
    · intro h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      cases i with
      | inl j=>exact (Finset.mem_filter.mp (sh j)).1
      | inr j=>cases j;exact (Finset.mem_sdiff.mp xd).1;exact (Finset.mem_sdiff.mp yd).1
    · intro zQ
      by_cases s : z∈shell Q (positiveOwners d) D.labels.1
      · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (shells.symm ▸ s)
        exact Finset.mem_image.mpr ⟨Sum.inl i,Finset.mem_univ _,rfl⟩
      · have which:=deep ▸ Finset.mem_sdiff.mpr ⟨zQ,s⟩
        rcases (show z=x ∨ z=y by simpa using which) with rfl|rfl
        · exact Finset.mem_image.mpr ⟨Sum.inr false,Finset.mem_univ _,rfl⟩
        · exact Finset.mem_image.mpr ⟨Sum.inr true,Finset.mem_univ _,rfl⟩

/-- The third vertex of each real triangle through an edge gives exactly
one common neighbor in the fourteen-site labelling. -/
theorem thirds (P : ShellPatch (positiveOwners d) Q D.labels.1) {b : Vtx→Fin n}
    (inj : Function.Injective b) (onto : Finset.univ.image b=Q) {i j : Vtx} (side : related (F D) b i j) :
    (common (F D) b i j).card=if ({b i,b j}:Finset (Fin n))∈cyclicEdges P.vertices then 1 else 2 := by
  let e : Finset (Fin n):={b i,b j}
  let T:=common (F D) b i j
  let H:=(onBlock (F D) Q).filter (fun f=>e⊆f)
  have mem (k) : b k∈Q:=onto ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  change b j∈neighbors (F D) (b i) at side
  have ne : b i≠b j := by
    intro eq
    rw [←eq] at side
    exact not_self _ _ side
  have both : e⊆Q := Finset.insert_subset_iff.mpr ⟨mem i,Finset.singleton_subset_iff.mpr (mem j)⟩
  have existsE : e∈onBlock (diskEdges (F D)) Q := Finset.mem_filter.mpr ⟨mem_neighbors.mp side,both⟩
  have away (k) (km : k∈T) : b k≠b i ∧ b k≠b j:=by
    obtain ⟨l,r⟩:=(Finset.mem_filter.mp km).2
    change b k∈neighbors (F D) (b i) at l
    change b k∈neighbors (F D) (b j) at r
    exact ⟨fun eq=>not_self _ _ (eq ▸ l),fun eq=>not_self _ _ (eq ▸ r)⟩
  have count : T.card=H.card:=by
    apply Finset.card_bij (fun k _=>({b i,b j,b k}:Finset (Fin n)))
    · intro k km
      obtain ⟨l,r⟩:=(Finset.mem_filter.mp km).2
      have inQ : ({b i,b j,b k}:Finset (Fin n))⊆Q :=
        Finset.insert_subset_iff.mpr ⟨mem i,Finset.insert_subset_iff.mpr ⟨mem j,Finset.singleton_subset_iff.mpr (mem k)⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨original_three D side r (neighbor_symm l),inQ⟩,
        by simp [e,Finset.insert_subset_iff]⟩
    · intro a ha c hc eq
      have h : b a∈({b i,b j,b c}:Finset (Fin n)):=eq ▸ (by simp : b a∈({b i,b j,b a}:Finset (Fin n)))
      exact inj (by simpa [(away a ha).1,(away a ha).2] using h)
    · intro f fm
      obtain ⟨mf,sub⟩:=Finset.mem_filter.mp fm
      obtain ⟨orig,inQ⟩:=Finset.mem_filter.mp mf
      have sz : (f\e).card=1:=by rw [Finset.card_sdiff_of_subset sub,(D.incidences.faces f orig).1];simp [e,ne]
      obtain ⟨z,sing⟩:=Finset.card_eq_one.mp sz
      have zm:=Finset.mem_sdiff.mp (sing.symm ▸ Finset.mem_singleton_self z)
      obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp (onto.symm ▸ inQ zm.1)
      have off : b i≠b k ∧ b j≠b k:=⟨fun h=>zm.2 (h ▸ Finset.mem_insert_self _ _),
        fun h=>zm.2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent_of_face orig off.1 (sub (by simp [e])) zm.1,
        adjacent_of_face orig off.2 (sub (by simp [e])) zm.1⟩,?_⟩
      have union:=Finset.union_sdiff_of_subset sub
      rw [sing] at union;simpa [e] using union
  exact count.trans (P.incidence e existsE)

def members (F : FaceSet n) (v : S→Fin n) (x : Fin n):=Finset.univ.filter (fun i=>v i∈neighbors F x)

theorem neighbors_image {v : S→Fin n} {x y : Fin n} (deep : Q\shell Q (positiveOwners d) D.labels.1={x,y})
    (full : Q∪positiveOwners d=Finset.univ) (sh : Finset.univ.image v=shell Q (positiveOwners d) D.labels.1)
    (nonedge : y∉neighbors (F D) x) : (members (F D) v x).image v=neighbors (F D) x := by
  ext z
  constructor
  · intro h;obtain ⟨i,m,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp m).2
  · intro m
    have xd:=Finset.mem_sdiff.mp (deep.symm ▸ Finset.mem_insert_self x {y})
    have notO : z∉positiveOwners d:=fun o=>xd.2 (Finset.mem_filter.mpr ⟨xd.1,z,o,mem_neighbors.mp m⟩)
    have zQ:=(Finset.mem_union.mp (full.symm ▸ Finset.mem_univ z)).resolve_right notO
    have zS : z∈shell Q (positiveOwners d) D.labels.1:=by
      by_contra miss
      have hit:=deep ▸ Finset.mem_sdiff.mpr ⟨zQ,miss⟩
      rcases (show z=x ∨ z=y by simpa using hit) with rfl|rfl
      · exact not_self _ _ m
      · exact nonedge m
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (sh.symm ▸ zS)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
