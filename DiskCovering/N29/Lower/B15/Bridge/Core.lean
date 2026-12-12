module

public import DiskCovering.N29.Lower.B15.Profiles
public import DiskCovering.N29.Lower.B16.ThreeCore

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B16.Classification.SixteenCore
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def pairCount (F : FaceSet n) (a b : Fin n) := (pairFaces F a b).card
def outerFaces (F : FaceSet n) (a b c : Fin n) := F.filter (fun f => a∉f ∧ b∉f ∧ c∉f)
structure Core (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  a : Fin n
  b : Fin n
  c : Fin n
  distinct : a≠b ∧ b≠c ∧ c≠a
  labels : deep D Q={a,b,c}
  degrees : ∀ i∈deep D Q,(neighbors D.labels.1 i).card=6
  chain : let F := onBlock D.labels.1 Q
    (({a,b,c}:Finset (Fin n))∈F ∧ (outerFaces F a b c).card=1 ∧
      pairCount F a b=2 ∧ pairCount F b c=2 ∧ pairCount F c a=2) ∨
    (({a,b,c}:Finset (Fin n))∉F ∧ (outerFaces F a b c).card=0 ∧
      (pairCount F a b,pairCount F b c,pairCount F c a)∈([(0,2,2),(2,0,2),(2,2,0)] : List (Nat×Nat×Nat)))

theorem pair_inside (P : ShellPatch (positiveOwners d) Q D.labels.1) {a b : Fin n}
    (ha : a∈deep D Q) (hb : b∈deep D Q) (ne : a≠b) :
    pairCount (onBlock D.labels.1 Q) a b=(if b∈neighbors D.labels.1 a then 2 else 0) := by
  let F := onBlock D.labels.1 Q
  obtain ⟨aq,ash⟩ := Finset.mem_sdiff.mp ha
  have bq := (Finset.mem_sdiff.mp hb).1
  by_cases edge : b∈neighbors D.labels.1 a
  · have edgeMem : ({a,b}:Finset (Fin n))∈onBlock (diskEdges D.labels.1) Q :=
      Finset.mem_filter.mpr ⟨mem_neighbors.mp edge,by
        simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro aq bq⟩
    have e := P.incidence _ edgeMem
    have no : ({a,b}:Finset (Fin n))∉cyclicEdges P.vertices := by
      intro hit;obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hit
      have atEnd : a∈({P.vertices i,P.vertices (finRotate P.size i)}:Finset (Fin n)) := eq.symm ▸ Finset.mem_insert_self _ _
      rw [←P.vertex_set] at ash
      rcases (show a=P.vertices i ∨ a=P.vertices (finRotate P.size i) by simpa using atEnd) with l|l <;>
        exact ash (by rw [l];exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have filters : pairFaces F a b=F.filter (fun f => ({a,b}:Finset (Fin n))⊆f) := by
      ext f
      simp only [pairFaces,Finset.mem_filter,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [ite_eq_left edge]
    change (pairFaces F a b).card=2
    rw [filters,e,ite_eq_right no]
  · have none : pairFaces F a b=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f m
      obtain ⟨mem,af,bf⟩ := Finset.mem_filter.mp m
      exact edge (adjacent_of_face (Finset.mem_filter.mp mem).1 ne af bf)
    change (pairFaces F a b).card=_
    simp [none,edge]

theorem core_of_stars (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (d3 : (deep D Q).card=3) (n14 : (onBlock D.labels.1 Q).card=14)
    (deg : ∀ i∈deep D Q,(neighbors D.labels.1 i).card=6)
    (stars : ∀ i∈deep D Q,((onBlock D.labels.1 Q).filter (fun f=>i∈f)).card=6) : Nonempty (Core D Q) := by
  let F := onBlock D.labels.1 Q
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp d3
  have vertices : a∈deep D Q ∧ b∈deep D Q ∧ c∈deep D Q := by rw [eq];simp
  obtain ⟨aD,bD,cD⟩ := vertices
  have angles (i) (hi : i∈deep D Q) : (F.filter (fun f => i∈f)).card=6 :=
    stars i hi
  have counts := count_three_sites F a b c
  rw [angles a aD,angles b bD,angles c cD,n14] at counts
  let tri : Finset (Fin n) := {a,b,c}
  have size : tri.card=3 := by simp [tri,ab,ac,bc]
  have all : F.filter (fun f => a∈f ∧ b∈f ∧ c∈f)=if tri∈F then {tri} else ∅ := by
    have same {f} (mem : f∈F) (fa : a∈f) (fb : b∈f) (fc : c∈f) : f=tri :=
      (Finset.eq_of_subset_of_card_le (show tri⊆f by
        simp only [tri,Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨fa,fb,fc⟩)
        (by rw [(D.incidences.faces _ (Finset.mem_filter.mp mem).1).1,size])).symm
    ext f
    by_cases t : tri∈F
    · rw [ite_eq_left t,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨mem,fa,fb,fc⟩;exact same mem fa fb fc
      · rintro rfl;simp [t,tri]
    · rw [ite_eq_right t,Finset.mem_filter]
      constructor
      · rintro ⟨mem,fa,fb,fc⟩
        exact (t (same mem fa fb fc ▸ mem)).elim
      · intro empty;exact (Finset.notMem_empty f empty).elim
  have edges (h : tri∈F) : b∈neighbors D.labels.1 a ∧ c∈neighbors D.labels.1 b ∧ a∈neighbors D.labels.1 c := by
    have f := (Finset.mem_filter.mp h).1
    exact ⟨adjacent_of_face f ab (by simp [tri]) (by simp [tri]),
      adjacent_of_face f bc (by simp [tri]) (by simp [tri]),adjacent_of_face f ac.symm (by simp [tri]) (by simp [tri])⟩
  have ifTri (x : b∈neighbors D.labels.1 a) (y : c∈neighbors D.labels.1 b) (z : a∈neighbors D.labels.1 c) : tri∈F :=
    Finset.mem_filter.mpr ⟨original_three D x y z,by
      simp only [tri,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨(Finset.mem_sdiff.mp aD).1,(Finset.mem_sdiff.mp bD).1,(Finset.mem_sdiff.mp cD).1⟩⟩
  refine ⟨⟨a,b,c,⟨ab,bc,ac.symm⟩,eq,deg,?_⟩⟩
  change 6+6+6+(outerFaces F a b c).card+_=14+pairCount F a b+pairCount F b c+pairCount F c a at counts
  rw [all,pair_inside P aD bD ab,pair_inside P bD cD bc,pair_inside P cD aD ac.symm] at counts
  change (tri∈F ∧ (outerFaces F a b c).card=1 ∧
    pairCount F a b=2 ∧ pairCount F b c=2 ∧ pairCount F c a=2) ∨
    (tri∉F ∧ (outerFaces F a b c).card=0 ∧
      (pairCount F a b,pairCount F b c,pairCount F c a)∈
        ([(0,2,2),(2,0,2),(2,2,0)] : List (Nat×Nat×Nat)))
  by_cases t : tri∈F
  · obtain ⟨x,y,z⟩ := edges t
    simp only [t,x,y,z,ite_true,Finset.card_singleton] at counts
    exact Or.inl ⟨t,by omega,(pair_inside P aD bD ab).trans (ite_eq_left x),
      (pair_inside P bD cD bc).trans (ite_eq_left y),(pair_inside P cD aD ac.symm).trans (ite_eq_left z)⟩
  · refine Or.inr ⟨t,?_⟩
    simp only [t,ite_false,Finset.card_empty,add_zero] at counts
    rw [pair_inside P aD bD ab,pair_inside P bD cD bc,pair_inside P cD aD ac.symm]
    by_cases x : b∈neighbors D.labels.1 a <;> by_cases y : c∈neighbors D.labels.1 b <;>
      by_cases z : a∈neighbors D.labels.1 c <;> simp_all <;> omega

theorem original (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (outer : Outside D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (shape : Profile D P 13 10 12 14 3) (deg : ∀ i∈deep D Q,(neighbors D.labels.1 i).card=6) : Nonempty (Core D Q) :=
  core_of_stars P shape.2.2.2.2 shape.2.2.2.1 deg (fun i hi=>(deep_stars A M outer hi).2.1.trans (deg i hi))

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
