module

public import DiskCovering.N29.Lower.B15.Bridge.Core
public import DiskCovering.N29.Lower.Classification.LabelIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B16.Classification.SixteenCore DiskCovering.N29.Lower.Classification.LabelIncidence
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def edges (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) := onBlock (diskEdges D.labels.1) Q
def shellEdges (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  (edges D Q).filter (fun e => Disjoint e (deep D Q))
def coreEdges (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  (edges D Q).filter (fun e => e⊆deep D Q)

theorem budget_of_stars (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (q : Q.card=13) (k : P.size=10) (d3 : (deep D Q).card=3) (C : Core D Q)
    (inside : ∀ i∈deep D Q,(onBlock D.labels.1 Q).filter (fun f=>i∈f)=D.labels.1.filter (fun f=>i∈f)) :
    18+(shellEdges D Q).card≤26+(coreEdges D Q).card := by
  let E := edges D Q
  let Z := deep D Q
  have n26 : E.card=26 := by
    have count := P.edge_count
    change E.card+P.size+3=3*Q.card at count
    rw [q,k] at count;omega
  have three : Z.card=3 := d3
  have two (e) (he : e∈E) : e.card=2 := by
    obtain ⟨_,_,hp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    exact (Finset.mem_powersetCard.mp hp).2
  have sum := endpoint_budget E Z two
  have six (i) (hi : i∈Z) : 6≤(E.filter (fun e => i∈e)).card := by
    have sub : (neighbors D.labels.1 i).image (fun j => ({i,j}:Finset (Fin n)))⊆E.filter (fun e => i∈e) := by
      intro e h;obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp h
      have edge := mem_neighbors.mp jm
      obtain ⟨f,fm,inc⟩ := Finset.mem_biUnion.mp edge
      have ss := (Finset.mem_powersetCard.mp inc).1
      have star := inside i hi
      have incident : f∈(onBlock D.labels.1 Q).filter (fun g => i∈g) := by
        rw [star];exact Finset.mem_filter.mpr ⟨fm,ss (Finset.mem_insert_self i _)⟩
      have entire := (Finset.mem_filter.mp incident).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨edge,ss.trans (Finset.mem_filter.mp entire).2⟩,
        Finset.mem_insert_self i _⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (pair_map i),C.degrees i hi] at bound
    exact bound
  have paid := Finset.sum_le_sum six
  change (∑ _i∈Z,6)≤_ at paid
  simp [three] at paid
  rw [n26] at sum
  change 18+(E.filter (fun e => Disjoint e Z)).card≤26+(E.filter (fun e => e⊆Z)).card
  omega

theorem budget (_M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (outer : Outside D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (shape : Profile D P 13 10 12 14 3) (C : Core D Q) :
    18+(shellEdges D Q).card≤26+(coreEdges D Q).card :=
  budget_of_stars P shape.1 shape.2.1 shape.2.2.2.2 C (fun _ hi=>deep_faces A outer hi)

theorem limits (_P : ShellPatch (positiveOwners d) Q D.labels.1)
    (C : Core D Q) (size : (deep D Q).card=3) :
    (coreEdges D Q).card≤3 ∧ (({C.a,C.b,C.c}:Finset (Fin n))∉onBlock D.labels.1 Q → (coreEdges D Q).card≤2) := by
  let Z := deep D Q
  let E := coreEdges D Q
  have sub : E⊆Z.powersetCard 2 := by
    intro e h;obtain ⟨m,inc⟩ := Finset.mem_filter.mp h
    obtain ⟨_,_,s⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp m).1
    exact Finset.mem_powersetCard.mpr ⟨inc,(Finset.mem_powersetCard.mp s).2⟩
  have card : (Z.powersetCard 2).card=3 := by rw [Finset.card_powersetCard,size];decide
  have top := Finset.card_le_card sub
  change E.card≤3 ∧ (({C.a,C.b,C.c}:Finset (Fin n))∉onBlock D.labels.1 Q → E.card≤2)
  constructor
  · omega
  · intro no
    by_contra! excess
    have eq : E=Z.powersetCard 2 := Finset.eq_of_subset_of_card_le sub (by omega)
    have mem : C.a∈Z ∧ C.b∈Z ∧ C.c∈Z := by dsimp [Z];rw [C.labels];simp
    obtain ⟨ma,mb,mc⟩ := mem
    have step {x y : Fin n} (xm : x∈Z) (ym : y∈Z) (ne : x≠y) : y∈neighbors D.labels.1 x := by
      have h : ({x,y}:Finset (Fin n))∈Z.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨by
          simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
          exact ⟨xm,ym⟩,Finset.card_pair ne⟩
      rw [←eq] at h
      exact mem_neighbors.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    have tri := original_three D (step ma mb C.distinct.1) (step mb mc C.distinct.2.1) (step mc ma C.distinct.2.2)
    exact no (Finset.mem_filter.mpr ⟨tri,by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨(Finset.mem_sdiff.mp ma).1,(Finset.mem_sdiff.mp mb).1,(Finset.mem_sdiff.mp mc).1⟩⟩)

theorem rim (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) :
    cyclicEdges P.vertices⊆shellEdges D Q ∧ (cyclicEdges P.vertices).card=10 := by
  have inj : Function.Injective (fun i => ({P.vertices i,P.vertices (finRotate P.size i)}:Finset (Fin n))) := by
    intro i j h
    have pair : ({i,finRotate P.size i}:Finset (Fin P.size))={j,finRotate P.size j} := by
      apply Finset.image_injective P.vertices.injective
      simpa only [Finset.image_insert,Finset.image_singleton] using h
    have rule (k : Nat) (h : k=10) : ∀ i j : Fin k,({i,finRotate k i}:Finset (Fin k))={j,finRotate k j} → i=j := by
      subst k;decide +kernel
    exact rule P.size hk i j pair
  refine ⟨?_,by rw [cyclicEdges,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,hk]⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  let j := finRotate P.size i
  have ne : P.vertices i≠P.vertices j := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := P.size_ge;omega) i).symm
  have f := P.inside_mem i
  have pair : ({P.vertices i,P.vertices j}:Finset (Fin n))⊆P.inside i := by
    simp [Finset.insert_subset_iff,(P.inside_edge i).1,show P.vertices j∈P.inside i from (P.inside_edge i).2]
  have shell (k) : P.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
    P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ k)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨_,(Finset.mem_filter.mp f).1,Finset.mem_powersetCard.mpr ⟨pair,Finset.card_pair ne⟩⟩,
    pair.trans (Finset.mem_filter.mp f).2⟩,?_⟩
  refine Finset.disjoint_left.mpr (fun x hx hz => (Finset.mem_sdiff.mp hz).2 ?_)
  change x∈({P.vertices i,P.vertices j}:Finset (Fin n)) at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact shell i
  · exact shell j

theorem excess (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (outer : Outside D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (shape : Profile D P 13 10 12 14 3) (C : Core D Q) :
    ((shellEdges D Q) \ cyclicEdges P.vertices).card≤1 ∧
    (({C.a,C.b,C.c}:Finset (Fin n))∉onBlock D.labels.1 Q → shellEdges D Q=cyclicEdges P.vertices) := by
  have pay := budget M A outer P shape C
  obtain ⟨absent,card⟩ := rim P shape.2.1
  obtain ⟨upper,path⟩ := limits P C shape.2.2.2.2
  constructor
  · rw [Finset.card_sdiff_of_subset absent,card];omega
  · intro no
    have strict := path no
    exact (Finset.eq_of_subset_of_card_le absent (by omega)).symm

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
