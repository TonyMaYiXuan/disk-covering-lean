module

public import DiskCovering.N29.Lower.Residual.Twelve.Canonical
public import DiskCovering.N29.Lower.Residual.Twelve.Patterns

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open DiskCovering.N29.Lower.Residual.Receiver (deep edges shellDegree)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open scoped Classical BigOperators
noncomputable section

private theorem rim_pair : ∀ i j : S,({sh i,sh j}:Finset CoreSite)∈rim ↔ i=j+1 ∨ j=i+1 := by decide
private theorem no_triangle : ∀ i j : S,i≠j → i+1≠j →
    ¬((i=j+1 ∨ j=i+1) ∧ (i+1=j+1 ∨ j=(i+1)+1)) := by decide
private theorem consecutive : ∀ i : S,i≠i+1 ∧ (i-1)+1=i := by decide
private theorem flip_pair (a b : CoreSite) (F : Finset (Finset CoreSite)) :
    ({b,a}:Finset CoreSite)∈F ↔ ({a,b}:Finset CoreSite)∈F := by rw [Finset.pair_comm]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1}

def patchSite (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) (i : S) := P.vertices (finCongr hs.symm i)
def ShellChord (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) : Prop :=
  ∃ i j : S,i≠j+1 ∧ j≠i+1 ∧
    ({patchSite P hs i,patchSite P hs j}:Finset (Fin n))∈diskEdges A.labels.1

structure Patch (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) where
  site : Fin n
  deep : site∈Q \ Finset.univ.image P.vertices
  mask : Finset S
  marked : mask∈patterns
  edges : ∀ i∈mask,({site,patchSite P hs i}:Finset (Fin n))∈diskEdges A.labels.1
  faces : ∀ i∈mask,i+1∈mask → ({site,patchSite P hs i,patchSite P hs (i+1)}:Finset (Fin n))∈onBlock A.labels.1 Q

theorem edge_in_face {F : FaceSet n} {f : Finset (Fin n)} (hf : f∈F) {a b : Fin n}
    (ne : a≠b) (ha : a∈f) (hb : b∈f) : ({a,b}:Finset (Fin n))∈diskEdges F :=
  Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_powersetCard.mpr
    ⟨by simp [Finset.insert_subset_iff,ha,hb],by simp [ne]⟩⟩

/-- Marked shell and deep labels form one bijection onto the true twelve
block sites. All normalized edges are pulled back from the original
retained diagram. -/
private theorem core_labels (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) (size : Q.card=12) :
    ∃ l : CoreSite ↪ Fin n,(∀ i,l (sh i)=patchSite P hs i) ∧
      Finset.univ.image l=Q ∧ Finset.univ.image (fun k => l (dp k))=Q \ Finset.univ.image P.vertices := by
  let S₀ := Finset.univ.image P.vertices
  let T := Q \ S₀
  have sub : S₀⊆Q := by
    dsimp only [S₀]
    rw [P.vertex_set]
    exact Finset.filter_subset _ _
  have sc : S₀.card=9 := by simp [S₀,Finset.card_image_of_injective _ P.vertices.injective,hs]
  have tc : T.card=3 := by have := Finset.card_sdiff_add_card_eq_card sub; dsimp [T]; omega
  let e : Fin 3 ≃ ↥T := Fintype.equivOfCardEq (by simp [tc])
  let v := patchSite P hs
  let z := fun k : D => (e k).val
  let f := Sum.elim v z
  have sv : Finset.univ.image v=S₀ := by
    ext x
    constructor
    · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨finCongr hs j,Finset.mem_univ _,by simp [v,patchSite]⟩
  have tu : Finset.univ.image z=T := by
    ext x
    constructor
    · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact (e j).property
    · intro h; exact Finset.mem_image.mpr ⟨e.symm ⟨x,h⟩,Finset.mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have away (j k) : v j≠z k := by
    intro eq
    apply (Finset.mem_sdiff.mp (e k).property).2
    change z k∈S₀
    rw [←eq, ←sv]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have inj : Function.Injective f := by
    intro a b h
    cases a with
    | inl j =>
      cases b with
      | inl k => exact congrArg Sum.inl ((P.vertices.injective.comp (finCongr hs.symm).injective) h)
      | inr k => exact (away j k h).elim
    | inr j =>
      cases b with
      | inl k => exact (away k j h.symm).elim
      | inr k => exact congrArg Sum.inr (e.injective (Subtype.ext h))
  let l : CoreSite ↪ Fin n := ⟨f,inj⟩
  refine ⟨l,fun _ => rfl,?_,tu⟩
  ext x
  constructor
  · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    cases j with
    | inl i => exact sub (sv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | inr k => exact (Finset.mem_sdiff.mp (e k).property).1
  · intro h
    by_cases inS : x∈S₀
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (sv.symm ▸ inS)
      exact Finset.mem_image_of_mem l (Finset.mem_univ (sh i))
    · have ht : x∈T := Finset.mem_sdiff.mpr ⟨h,inS⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (tu.symm ▸ ht)
      exact Finset.mem_image_of_mem l (Finset.mem_univ (dp i))

def pull (F : FaceSet n) (l : CoreSite ↪ Fin n) := (Finset.univ.powersetCard 2).filter
  (fun e : Finset CoreSite => e.image l∈diskEdges F)

private theorem pull_pair (F : FaceSet n) (l : CoreSite ↪ Fin n) (a b : CoreSite) :
    ({a,b}:Finset CoreSite)∈pull F l ↔ ({l a,l b}:Finset (Fin n))∈diskEdges F := by
  constructor
  · intro h; simpa only [Finset.image_insert,Finset.image_singleton] using (Finset.mem_filter.mp h).2
  · intro h
    have ne : a≠b := by
      rintro rfl; obtain ⟨_,_,m⟩ := Finset.mem_biUnion.mp h; simpa using (Finset.mem_powersetCard.mp m).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ne]⟩,
      by simpa only [Finset.image_insert,Finset.image_singleton] using h⟩

private theorem pull_count (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) (size : Q.card=12)
    (l : CoreSite ↪ Fin n) (range : Finset.univ.image l=Q) : (pull A.labels.1 l).card=24 := by
  let E := onBlock (diskEdges A.labels.1) Q
  have count : E.card=24 := by have c := P.edge_count; change E.card+P.size+3=3*Q.card at c; omega
  have same : (pull A.labels.1 l).image (fun e => e.image l)=E := by
    ext f
    constructor
    · intro h; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2,range ▸ Finset.image_subset_image (Finset.subset_univ _)⟩
    · intro h
      obtain ⟨edge,sub⟩ := Finset.mem_filter.mp h
      obtain ⟨r,_,inc⟩ := Finset.mem_biUnion.mp edge
      obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp inc).2
      obtain ⟨i,_,li⟩ := Finset.mem_image.mp (range.symm ▸ sub (by simp [eq] : a∈f))
      obtain ⟨j,_,lj⟩ := Finset.mem_image.mp (range.symm ▸ sub (by simp [eq] : b∈f))
      exact Finset.mem_image.mpr ⟨{i,j},(pull_pair _ _ _ _).mpr (by simpa [li,lj,eq] using edge),by simp [li,lj,eq]⟩
  have n := congrArg Finset.card same
  rw [Finset.card_image_of_injective _ (Finset.image_injective l.injective)] at n
  exact n.trans count

private theorem central_fans (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9)
    (l : CoreSite ↪ Fin n) (shellId : ∀ i,l (sh i)=patchSite P hs i)
    (range : Finset.univ.image l=Q) (plain : ¬ShellChord P hs) :
    ∃ g : S→D,forced g⊆pull A.labels.1 l := by
  let H := pull A.labels.1 l
  have onto (x) (mem : x∈Q) : ∃ i,l i=x := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (range.symm ▸ mem); exact ⟨i,rfl⟩
  have short (i j) (h : ({sh i,sh j}:Finset CoreSite)∈H) : i=j+1 ∨ j=i+1 := by
    by_contra! no
    exact plain ⟨i,j,no.1,no.2,by simpa only [←shellId] using (pull_pair _ _ _ _).mp h⟩
  have next (i : S) : finRotate P.size (finCongr hs.symm i)=finCongr hs.symm (i+1) := Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs i
  have actual (j : S) : ∃ k : D,
      ({dp k,sh j}:Finset CoreSite)∈H ∧ ({dp k,sh (j+1)}:Finset CoreSite)∈H ∧
      ({sh j,sh (j+1)}:Finset CoreSite)∈H := by
    let a := finCongr hs.symm j
    let f := P.inside a
    obtain ⟨real',inQ⟩ := Finset.mem_filter.mp (P.inside_mem a)
    have pair := P.inside_edge a
    have left : l (sh j)∈f := by simpa only [shellId,patchSite] using pair.1
    have right : l (sh (j+1))∈f := by simpa only [shellId,patchSite,a,next] using pair.2
    have ne : l (sh j)≠l (sh (j+1)) := l.injective.ne (fun eq => (consecutive j).1 (Sum.inl.inj eq))
    let e : Finset (Fin n) := {l (sh j),l (sh (j+1))}
    have extra : ¬f⊆e := by
      intro sub
      have bound := Finset.card_le_card sub
      have num := (A.incidences.faces f real').1
      have two : e.card=2 := by simp [e,ne]
      omega
    obtain ⟨x,xf,xe⟩ := Finset.not_subset.mp extra
    obtain ⟨k,lk⟩ := onto x (inQ xf)
    have ed (y : CoreSite) (hy : l y∈f) (hx : l y∈e) : ({y,k}:Finset CoreSite)∈H :=
      (pull_pair _ _ _ _).mpr (edge_in_face real' (fun eq => xe (lk ▸ eq ▸ hx)) hy (lk.symm ▸ xf))
    have one := ed (sh j) left (by simp [e])
    have two := ed (sh (j+1)) right (by simp [e])
    cases k with
    | inl i =>
      have ii : j≠i := fun eq => xe (lk ▸ eq ▸ (by simp [e] : l (sh j)∈e))
      have nn : j+1≠i := fun eq => xe (lk ▸ eq ▸ (by simp [e] : l (sh (j+1))∈e))
      exact (no_triangle j i ii nn ⟨short _ _ one,short _ _ two⟩).elim
    | inr k =>
      exact ⟨k,(flip_pair _ _ _).mpr one,(flip_pair _ _ _).mpr two,
        (pull_pair _ _ _ _).mpr (edge_in_face real' ne left right)⟩
  choose g side using actual
  refine ⟨g,?_⟩
  intro e he
  rcases Finset.mem_union.mp he with r|m
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp r; exact (side j).2.2
  · obtain ⟨k,_,hit⟩ := Finset.mem_biUnion.mp m
    obtain ⟨j,js,rfl⟩ := Finset.mem_image.mp hit
    rcases (Finset.mem_filter.mp js).2 with s|s
    · exact s ▸ (side j).1
    · simpa only [s,(consecutive j).2] using (side (j-1)).2.1

private theorem upper_graph (H : Finset (Finset CoreSite)) (g : S→D)
    (two : ∀ e∈H,e.card=2)
    (short : ∀ i j,({sh i,sh j}:Finset CoreSite)∈H → i=j+1 ∨ j=i+1)
    (found : ∀ k j,({dp k,sh j}:Finset CoreSite)∈H → j∈fanEnds g k) : H⊆possible g := by
  intro e h
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (two _ h)
  subst e
  have dd (a b : D) (ne : dp a≠dp b) : ({dp a,dp b}:Finset CoreSite)∈possible g := by
    apply Finset.mem_union_right
    exact Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff],by simp [ne]⟩
  have sd (k : D) (j : S) (mem : ({dp k,sh j}:Finset CoreSite)∈H) :
      ({dp k,sh j}:Finset CoreSite)∈possible g :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_univ _,Finset.mem_image_of_mem _ (found _ _ mem)⟩))
  cases x with
  | inl i =>
    cases y with
    | inl j => exact Finset.mem_union_left _ (Finset.mem_union_left _ ((rim_pair _ _).mpr (short _ _ h)))
    | inr k => exact (flip_pair _ _ _).mpr (sd k i ((flip_pair _ _ _).mpr h))
  | inr k =>
    cases y with
    | inl j => exact sd k j h
    | inr a => exact dd k a ne

/-- An original twelve-site disk with a deep degree at most five either
has an actual shell chord or realizes one of the 63 source five-shell
sets at one and the same deep site. Every consecutive marked pair comes
with its actual triangular face on the same block. -/
theorem chord_or_patch (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) (size : Q.card=12)
    (low : ∃ z∈Q \ Finset.univ.image P.vertices,shellDegree A.labels z≤5) :
    ShellChord P hs ∨ Nonempty (Patch P hs) := by
  by_cases chord : ShellChord P hs
  · exact Or.inl chord
  right
  obtain ⟨l,sv,total,deep⟩ := core_labels P hs size
  let H := pull A.labels.1 l
  let N (k : D) := Finset.univ.filter (fun j : S => ({dp k,sh j}:Finset CoreSite)∈H)
  have count : H.card=24 := pull_count P hs size l total
  obtain ⟨g,required⟩ := central_fans P hs l sv total chord
  have ends (k : D) : fanEnds g k⊆N k := by
    intro j mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,required (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image_of_mem _ mem⟩))⟩
  have some : ∃ k,good (N k) := by
    by_contra! none
    have nogood (k) : ¬good (fanEnds g k) := fun ⟨p,src,sub⟩ => none k ⟨p,src,sub.trans (ends k)⟩
    have fin := finite_fans g ((Finset.card_le_card required).trans count.le) nogood
    have noextra (k j) (h : ({dp k,sh j}:Finset CoreSite)∈H) : j∈fanEnds g k := by
      by_contra out
      obtain ⟨p,hit,sub⟩ := (fin.2 k).2 j out
      exact none k ⟨p,hit,sub.trans (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ends k⟩)⟩
    have all : H=possible g := by
      apply Finset.eq_of_subset_of_card_le
      · apply upper_graph _ _ (fun e h => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2) _ noextra
        intro i j hit
        by_contra! ne
        exact chord ⟨i,j,ne.1,ne.2,by simpa only [←sv] using (pull_pair _ _ _ _).mp hit⟩
      · rw [count,fin.1]
    obtain ⟨z,zmem,small⟩ := low
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (deep.symm ▸ zmem)
    have le : ((near H (dp k)).image l)⊆Finset.univ.filter (fun j => j≠z ∧ ({z,j}:Finset (Fin n))∈diskEdges A.labels.1) := by
      intro x mem
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨ne,ed⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ l.injective.ne ne.symm,eq ▸ (pull_pair _ _ _ _).mp ed⟩
    have deg := Finset.card_le_card le
    rw [Finset.card_image_of_injective _ l.injective,all,(fin.2 k).1] at deg
    change 6≤shellDegree A.labels z at deg
    omega
  obtain ⟨k,p,hp,sub⟩ := some
  have touches (j : S) (m : j∈p) : ({l (dp k),patchSite P hs j}:Finset (Fin n))∈diskEdges A.labels.1 := by
    rw [←sv]; exact (pull_pair _ _ _ _).mp (Finset.mem_filter.mp (sub m)).2
  have inside (i : CoreSite) : l i∈Q := total ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨⟨l (dp k),deep ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k),p,hp,touches,?_⟩⟩
  intro i left right
  have edge : ({patchSite P hs i,patchSite P hs (i+1)}:Finset (Fin n))∈diskEdges A.labels.1 := by
    rw [←sv,←sv]
    exact (pull_pair _ _ _ _).mp (required (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine Finset.mem_filter.mpr ⟨DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.clique_face A (touches _ left) edge
    (by rw [Finset.pair_comm]; exact touches _ right),?_⟩
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,←sv]
  exact ⟨inside _,inside _,inside _⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
