module

public import DiskCovering.N29.Lower.Residual.Bridge.Chord
public import DiskCovering.N29.Lower.Residual.Bridge.Leaf
public import DiskCovering.N29.Lower.Residual.Bridge.Boundary
meta import DiskCovering.N29.Lower.Residual.Bridge.Chord
meta import DiskCovering.N29.Lower.Residual.Bridge.Boundary

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch diskEdges positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def outer (D : PhysicalDiagram d mark r) := (diskEdges D.labels.1).filter (·⊆positiveOwners d)
def cuts (D : PhysicalDiagram d mark r) := outer D \ rimEdges D.labels.2
def allOwner (D : PhysicalDiagram d mark r) := D.labels.1.filter (·⊆positiveOwners d)
def short (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) : Prop :=
  ∀ i j : Slot,ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) → steps i j≤2 ∨ steps j i≤2

/-- Each OO edge pays one incidence on the rim or two in the interior.
An OOO face has three incidences whereas an SOO face has one. -/
theorem budget (D : PhysicalDiagram d mark r) (enough : (cuts D).card≤(allOwner D).card) :
    (D.labels.1.filter (fun f => 1<(f∩positiveOwners d).card)).card≤(positiveOwners d).card := by
  let F := D.labels.1
  let O := positiveOwners d
  let U := outer D
  let R := rimEdges D.labels.2
  have each (f : Finset (Fin n)) (hf : f∈F) :
      (U.filter (·⊆f)).card=(if 1<(f∩O).card then 1 else 0)+(if f⊆O then 1 else 0)+(if f⊆O then 1 else 0) := by
    have eq : U.filter (·⊆f)=(f∩O).powersetCard 2 := by
      ext e;constructor
      · intro h
        obtain ⟨he,sub⟩ := Finset.mem_filter.mp h
        obtain ⟨edge,own⟩ := Finset.mem_filter.mp he
        obtain ⟨_,_,ec⟩ := Finset.mem_biUnion.mp edge
        exact Finset.mem_powersetCard.mpr ⟨fun v hv => Finset.mem_inter.mpr ⟨sub hv,own hv⟩,(Finset.mem_powersetCard.mp ec).2⟩
      · intro h
        obtain ⟨sub,k⟩ := Finset.mem_powersetCard.mp h
        have sf := sub.trans Finset.inter_subset_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨f,hf,Finset.mem_powersetCard.mpr ⟨sf,k⟩⟩,sub.trans Finset.inter_subset_right⟩,sf⟩
    have k := (D.incidences.faces f hf).1
    have bound : (f∩O).card≤3 := (Finset.card_le_card (show f∩O⊆f from Finset.inter_subset_left)).trans_eq k
    have test : f⊆O ↔ (f∩O).card=3 := by
      constructor
      · intro yes;rw [Finset.inter_eq_left.mpr yes,k]
      · intro eq
        have all := Finset.eq_of_subset_of_card_le (show f∩O⊆f from Finset.inter_subset_left) (by omega)
        exact fun v hv => (Finset.mem_inter.mp (all.symm ▸ hv)).2
    rw [eq,Finset.card_powersetCard]
    simp only [test]
    have n' := (by decide : ∀ t : Fin 4,t.val.choose 2=(if 1<t.val then 1 else 0)+
      (if t.val=3 then 1 else 0)+(if t.val=3 then 1 else 0)) ⟨(f∩O).card,by omega⟩
    exact n'
  have edge (e : Finset (Fin n)) (he : e∈U) :
      (F.filter (fun f => e⊆f)).card=(if e∈R then 1 else 0)+(if e∈cuts D then 1 else 0)+(if e∈cuts D then 1 else 0) := by
    obtain ⟨f,hf,ec⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨sub,k⟩ := Finset.mem_powersetCard.mp ec
    have inc := D.incidences.recurs.edge_incidence hf sub k
    change (F.filter (fun f => e⊆f)).card=(if e∈R then 1 else 2) at inc
    have belongs : e∈cuts D ↔ e∉R := by change e∈U \ R ↔ _;simp [he]
    by_cases h : e∈R <;> simpa [belongs,h] using inc
  have flip : (∑ f∈F,(U.filter (·⊆f)).card)=∑ e∈U,(F.filter (fun f => e⊆f)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl each,Finset.sum_congr rfl edge] at flip
  simp only [Finset.sum_add_distrib, ←Finset.card_filter] at flip
  have cr : U.filter (·∈cuts D)=cuts D := by ext e; simp [U,cuts]
  have count : (U.filter (·∈R)).card≤O.card := (Finset.card_le_card
    (show U.filter (·∈R)⊆R from fun _ h => (Finset.mem_filter.mp h).2)).trans (rim_limited D)
  change (cuts D).card≤(F.filter (·⊆O)).card at enough
  rw [cr] at flip
  change (F.filter (fun f => 1<(f∩O).card)).card≤O.card
  omega

def diagonal (i : Slot) : Finset Slot := {i,nextOwner (nextOwner i)}
def triple (i : Slot) : Finset Slot := {i,nextOwner i,nextOwner (nextOwner i)}
def rimPair (i : Slot) : Finset Slot := {i,nextOwner i}

theorem keys : Function.Injective triple ∧ ∀ i j : Slot,i≠j → (steps i j≤2 ∨ steps j i≤2) →
    j=nextOwner i ∨ i=nextOwner j ∨ j=nextOwner (nextOwner i) ∨ i=nextOwner (nextOwner j) := by native_decide

/-- Every internal OO edge is the diagonal of its own distinct genuine ear
when all such edges have short index span at most two. -/
theorem enough (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (h : short D hb) :
    (cuts D).card≤(allOwner D).card := by
  let o := ownerAt D hb
  let E := fun i : Slot => (diagonal i).image o
  let F := fun i : Slot => (triple i).image o
  let S := Finset.univ.filter (fun i => E i∈cuts D)
  have oi := (rim17 D hb).1
  have O := (rim17 D hb).2.1
  have own (a : Slot) : o a∈positiveOwners d := O ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have R (a) : (rimPair a).image o∈rimEdges D.labels.2 := by simpa [o,rimPair] using rim_edge D hb a
  have re (a) : o (nextOwner a)∈neighbors D.labels.1 (o a) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (by simpa [rimPair] using R a))
  have cover : cuts D⊆S.image E := by
    intro e he
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp he
    obtain ⟨g,hg,faces⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp mem).1
    have size := (Finset.mem_powersetCard.mp faces).2
    obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp size
    have named (x : Fin n) (hx : x∈positiveOwners d) : ∃ i : Slot,o i=x := by
      obtain ⟨i,_,ix⟩ := Finset.mem_image.mp (O.symm ▸ hx);exact ⟨i,ix⟩
    obtain ⟨i,rfl⟩ := named x ((Finset.mem_filter.mp mem).2 (by simp))
    obtain ⟨j,rfl⟩ := named y ((Finset.mem_filter.mp mem).2 (by simp))
    have near : o j∈neighbors D.labels.1 (o i) := mem_neighbors.mpr (Finset.mem_filter.mp mem).1
    rcases keys.2 i j (fun e => xy (congrArg o e)) (h i j near) with ab|ba|ab|ba
    · exact (out (ab.symm ▸ (by simpa [rimPair] using R i))).elim
    · have rim : ({o j,o (nextOwner j)}:Finset (Fin n))∈rimEdges D.labels.2 := by simpa [rimPair] using R j
      exact (out (by simpa [ba,Finset.pair_comm] using rim)).elim
    · have eq : E i={o i,o j} := by simp [E,diagonal,ab]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ he⟩,eq⟩
    · have eq : E j={o i,o j} := by simp [E,diagonal,ba,Finset.pair_comm]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ he⟩,eq⟩
  have trueFaces : S.image F⊆allOwner D := by
    intro f m
    obtain ⟨i,ii,rfl⟩ := Finset.mem_image.mp m
    have ee := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ii).2).1).1
    have cut : o (nextOwner (nextOwner i))∈neighbors D.labels.1 (o i) := mem_neighbors.mpr (by simpa [E,diagonal] using ee)
    have realF := original_three D (re i) (re (nextOwner i)) (neighbor_symm cut)
    refine Finset.mem_filter.mpr ⟨by simpa [F,triple] using realF,?_⟩
    intro v hv;obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv;exact own k
  have inject : Function.Injective F := fun i j eq => keys.1 (Finset.image_injective oi eq)
  have left := (Finset.card_le_card cover).trans Finset.card_image_le
  have right := Finset.card_le_card trueFaces
  rw [Finset.card_image_of_injective _ inject] at right
  exact left.trans right

theorem parent (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    {x : Fin n} (alone : rest (positiveOwners d) Q={x}) (h : short D hb) :
    ∃ y∈Q,Q.filter (fun i => i∈neighbors D.labels.1 x)={y} :=
  general_parent_budget A P (budget D (enough D hb h)) alone

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars
