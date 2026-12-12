module

public import DiskCovering.N29.Lower.B15.JointHighExit
public import DiskCovering.N29.Lower.B15.K12.PairResult

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def pureFaces (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  (onBlock D.labels.1 Q).filter (fun f=>f⊆shell Q (positiveOwners d) D.labels.1)
def «only» (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) :=
  (onBlock D.labels.1 Q).filter (fun f=>x∈f ∧ y∉f)
def caps (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) :=
  (onBlock D.labels.1 Q).filter (fun f=>x∈f ∧ y∈f)

def FanRows (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  ∃ x y : Fin n,x≠y ∧ Q\shell Q (positiveOwners d) D.labels.1={x,y} ∧
    y∈neighbors D.labels.1 x ∧ (caps D Q x y).card=2 ∧
    («only» D Q x y).card+2=(neighbors D.labels.1 x).card ∧
    («only» D Q y x).card+2=(neighbors D.labels.1 y).card ∧
    («only» D Q x y).card+(«only» D Q y x).card+(pureFaces D Q).card=12 ∧
    1≤(pureFaces D Q).card ∧ (pureFaces D Q).card≤5

/-- Two genuine DDS caps and the remaining two disjoint DSS families exhaust
the non-pure central faces. The common angular price rules out zero SSS faces. -/
theorem fan_rows (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=15) (hq : Q.card=14) (size : P.size=12)
    (joined : Joined D Q) (low : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.Joint P) (high : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh.Limits P) : FanRows D Q := by
  let S:=shell Q (positiveOwners d) D.labels.1
  let C:=onBlock D.labels.1 Q
  have sc : S.card=12:=P.size_eq.symm.trans size
  have deepCount:=Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : S⊆Q)
  change (Q\S).card+S.card=Q.card at deepCount
  obtain ⟨x,y,ne,labs⟩:=Finset.card_eq_two.mp (show (Q\S).card=2 by omega)
  have hx : x∈Q\S:=labs.symm ▸ Finset.mem_insert_self x {y}
  have hy : y∈Q\S:=labs.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y)
  have shellSite (i) : P.vertices i∈S := by
    change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have xy:=joined x hx y hy ne
  let e : Finset (Fin n):={x,y}
  have inQ : e∈onBlock (diskEdges D.labels.1) Q:=Finset.mem_filter.mpr
    ⟨mem_neighbors.mp xy,Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hy).1⟩⟩
  have interior : e∉cyclicEdges P.vertices:=by
    intro h;obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
    have xmem : x∈({P.vertices j,P.vertices (finRotate P.size j)}:Finset (Fin n)):=eq.symm ▸ Finset.mem_insert_self x {y}
    rcases Finset.mem_insert.mp xmem with left|right
    · exact (Finset.mem_sdiff.mp hx).2 (left.symm ▸ shellSite j)
    · exact (Finset.mem_sdiff.mp hx).2 ((Finset.mem_singleton.mp right).symm ▸ shellSite _)
  have capCount : (caps D Q x y).card=2:=by
    have hit:=P.incidence e inQ
    rw [ite_eq_right interior] at hit
    simpa [caps,e,Finset.insert_subset_iff] using hit
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have row (z w : Fin n) (deep : z∈Q\S) : («only» D Q z w).card+(caps D Q z w).card=(neighbors D.labels.1 z).card := by
    let Z:=C.filter (fun f=>z∈f)
    have pos : Z.filter (fun f=>w∈f)=caps D Q z w:=by ext f;simp [Z,C,caps,and_assoc]
    have neg : Z.filter (fun f=>w∉f)=«only» D Q z w:=by ext f;simp [Z,C,«only»,and_assoc]
    have h:=Finset.card_filter_add_card_filter_not (s:=Z) (p:=fun f=>w∈f)
    rw [pos,neg] at h
    have degree : Z.card=(neighbors D.labels.1 z).card:=(block_degree D A all deep).2
    omega
  have swap : caps D Q y x=caps D Q x y:=by ext f;simp [caps,and_comm]
  have left:=row x y hx;have right:=row y x hy
  rw [capCount] at left;rw [swap,capCount] at right
  let X:=C.filter (fun f=>x∈f)
  let Y:=C.filter (fun f=>x∉f)
  have hX : X.card=(neighbors D.labels.1 x).card:=(block_degree D A all hx).2
  have split : X.card+Y.card=C.card:=Finset.card_filter_add_card_filter_not (s:=C) (p:=fun f=>x∈f)
  have y1 : Y.filter (fun f=>y∈f)=«only» D Q y x:=by ext f;simp [Y,«only»,C,and_assoc,and_left_comm,and_comm]
  have y0 : Y.filter (fun f=>y∉f)=pureFaces D Q:=by
    ext f
    simp only [Y,pureFaces,Finset.mem_filter]
    change ((f∈C ∧ x∉f) ∧ y∉f) ↔ f∈C ∧ f⊆S
    constructor
    · rintro ⟨⟨fm,ax⟩,ay⟩
      refine ⟨fm,?_⟩
      intro z zf
      by_contra miss
      have which : z∈({x,y}:Finset (Fin n)):=labs ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp fm).2 zf,miss⟩
      rcases (show z=x ∨ z=y by simpa using which) with rfl|rfl
      · exact ax zf
      · exact ay zf
    · rintro ⟨fm,sub⟩;exact ⟨⟨fm,fun h=>(Finset.mem_sdiff.mp hx).2 (sub h)⟩,fun h=>(Finset.mem_sdiff.mp hy).2 (sub h)⟩
  have splitY:=Finset.card_filter_add_card_filter_not (s:=Y) (p:=fun f=>y∈f)
  rw [y1,y0] at splitY
  have cardC : C.card=14:=by have h:=P.face_count;change C.card+P.size+2=2*Q.card at h;omega
  have sub : ({x,y}:Finset (Fin n))⊆Q\S:=by rw [labs]
  have lo:=(low {x,y} sub).1 size (Finset.card_pair ne)
  have hi:=(high {x,y} sub).1 size (Finset.card_pair ne)
  rw [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.degreeSum,Finset.sum_pair ne] at lo hi
  exact ⟨x,y,ne,labs,xy,capCount,left,right,by omega,by omega,by omega⟩

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
