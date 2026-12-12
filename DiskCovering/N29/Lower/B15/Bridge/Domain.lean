module

public import DiskCovering.N29.Lower.B15.Bridge.DeepFrame

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical

theorem kinds : ∀ x : Vertex,(∃ i : Shell,sx i=x) ∨ ∃ j : Deep,dx j=x := by decide +kernel
theorem rim_shift : ∀ s i j : Shell,rimPair (s+i) (s+j)=rimPair i j := by decide +kernel

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10} {C : Core D Q}

noncomputable section
abbrev Frame.point (F : Frame C P hk) := address C P hk F.shift F.order
abbrev Frame.word (F : Frame C P hk) := readWord D F.point

theorem Frame.shell (F : Frame C P hk) (i : Shell) : F.point (sx i)=boundary P hk (F.shift+i) := by
  simp [Frame.point,address,relabel_shell,shell_label]
theorem Frame.deep (F : Frame C P hk) (i : Deep) : F.point (dx i)=sites C (perm F.order i) := by
  simp [Frame.point,address,relabel_deep,deep_label]

theorem Frame.in_deep (F : Frame C P hk) (i : Deep) : F.point (dx i)∈DiskCovering.N29.Lower.B15.Classification.FifteenOuter.deep D Q := by
  rw [F.deep,←deepImage C];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem Frame.named (F : Frame C P hk) : Function.Injective F.point ∧ Finset.univ.image F.point=Q := by
  obtain ⟨inj,onto⟩ := labelled C P hk
  refine ⟨inj.comp (relabel_bij F.shift F.order).1,?_⟩
  calc
    Finset.univ.image F.point = Finset.univ.image (label C P hk) := ?_
    _ = Q := onto
  ext t
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨relabel F.shift F.order i,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,eq⟩ := (relabel_bij F.shift F.order).2 i
    exact ⟨j,congrArg (label C P hk) eq⟩

theorem Frame.shell_rim (F : Frame C P hk) (i j : Shell) :
    ({F.point (sx i),F.point (sx j)}:Finset (Fin n))∈cyclicEdges P.vertices ↔ rimPair i j=true := by
  rw [F.shell,F.shell,←rim_shift F.shift i j]
  exact rimEdges_iff hk P.vertices _ _

theorem Frame.deep_not_rim (F : Frame C P hk) (x : Vertex) (j : Deep) :
    ({F.point x,F.point (dx j)}:Finset (Fin n))∉cyclicEdges P.vertices := by
  intro h
  obtain ⟨t,_,eq⟩ := Finset.mem_image.mp h
  have inc : F.point (dx j)∈({P.vertices t,P.vertices (finRotate P.size t)}:Finset (Fin n)) :=
    eq.symm ▸ (by simp : F.point (dx j)∈({F.point x,F.point (dx j)}:Finset (Fin n)))
  have no := (Finset.mem_sdiff.mp (F.in_deep j)).2
  rw [←P.vertex_set] at no
  rcases (show F.point (dx j)=P.vertices t ∨ F.point (dx j)=P.vertices (finRotate P.size t) by simpa using inc) with a|b
  · exact no (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,a.symm⟩)
  · exact no (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,b.symm⟩)

theorem Frame.clique (F : Frame C P hk) (x y z : Vertex)
    (xy : Edge F.point D.labels.1 x y) (yz : Edge F.point D.labels.1 y z) (zx : Edge F.point D.labels.1 z x) :
    Faces F.point (onBlock D.labels.1 Q) x y z := by
  have site (v : Vertex) : F.point v∈Q := by
    have h := Finset.mem_image_of_mem F.point (Finset.mem_univ v)
    rwa [F.named.2] at h
  exact Finset.mem_filter.mpr ⟨original_three D xy yz zx,by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,site,and_self]⟩

def number {k : Nat} (f : Fin k→Bool) := (Finset.univ.filter (fun i => f i=true)).card

theorem count_list {k : Nat} (f : Fin k→Bool) : ((List.finRange k).filter f).length=number f := by
  have h : (List.finRange k).toFinset=(Finset.univ:Finset (Fin k)) := by ext i;simp
  have eq := (List.nodup_finRange k).card_eq_countP (P:=fun i => f i=true)
  rw [h] at eq
  simpa [number,List.countP_eq_length_filter] using eq.symm

theorem count_mixed (F : Frame C P hk) (f : Mask→Bool) :
    (F.word.filter f).length=number (fun i : Shell => f (tag F.word i)) := by
  have read (i : Shell) : tag F.word i=mixed D F.point i := by
    unfold Frame.word tag readWord
    rw [List.getElem?_ofFn]
    simp [i.isLt]
  simp_rw [read]
  unfold Frame.word readWord
  rw [List.ofFn_eq_map]
  simpa only [←List.countP_eq_length_filter,List.countP_map,Function.comp_def] using
    (count_list (fun i : Shell => f (mixed D F.point i)))

theorem split_count (f : Vertex→Bool) : number f=number (fun i => f (sx i))+number (fun j => f (dx j)) := by
  let S := Finset.univ.filter (fun i : Shell => f (sx i)=true)
  let Z := Finset.univ.filter (fun i : Deep => f (dx i)=true)
  have distinct : ∀ i j,sx i≠dx j := by decide +kernel
  have si : Function.Injective sx := by decide +kernel
  have di : Function.Injective dx := by decide +kernel
  have apart : Disjoint (S.image sx) (Z.image dx) := by
    apply Finset.disjoint_left.mpr
    intro i s z;obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp s
    obtain ⟨y,_,eq⟩ := Finset.mem_image.mp z;exact distinct x y eq.symm
  have union : (S.image sx)∪(Z.image dx)=Finset.univ.filter (fun i => f i=true) := by
    ext i
    constructor
    · intro h
      rcases Finset.mem_union.mp h with a|b
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp b
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro h
      rcases kinds i with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,rfl⟩)
  unfold number
  rw [←union,Finset.card_union_of_disjoint apart,Finset.card_image_of_injective _ si,Finset.card_image_of_injective _ di]

theorem Frame.degree_count (F : Frame C P hk) (A : Autonomous d mark r D.labels Q) (outer : Outside D Q) (j : Deep) :
    number (edge (innerType C) F.word (dx j))=6 := by
  have eq : Finset.univ.filter (fun x => edge (innerType C) F.word (dx j) x=true)=adjacent D.labels.1 F.point (dx j) := by
    ext x;simp only [adjacent,Finset.mem_filter,Finset.mem_univ,true_and,F.edges]
  rw [number,eq,original_degree A outer F.named.1 F.named.2 _ (F.in_deep j),C.degrees _ (F.in_deep j)]

theorem Frame.incidence_count (F : Frame C P hk) (x y : Vertex) (w : edge (innerType C) F.word x y=true) :
    number (fun k => edge (innerType C) F.word x k && edge (innerType C) F.word y k)=
      if ({F.point x,F.point y}:Finset (Fin n))∈cyclicEdges P.vertices then 1 else 2 := by
  have eq : Finset.univ.filter (fun k => (edge (innerType C) F.word x k && edge (innerType C) F.word y k)=true)=
      common D.labels.1 F.point x y := by
    ext z;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true_iff,inCommon,F.edges]
  rw [number,eq];exact original_incidence P F.named.1 F.named.2 ((F.edges _ _).mp w)

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
