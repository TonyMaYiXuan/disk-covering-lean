module

public import DiskCovering.N29.Lower.B15.ClusterEdges
public import DiskCovering.N29.Lower.B16.RingElevenPair

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {P : ShellPatch (positiveOwners d) Q D.labels.1}

def edgeBit (F : FaceSet n) (x y : Fin n) : ℕ:=if y∈neighbors F x then 1 else 0
def edges (F : FaceSet n) (a b c : Fin n) :=edgeBit F a b+edgeBit F b c+edgeBit F c a

/-- The 14 original center faces determine the full deep-star ledger. At minimum degree six,
the only alternatives are a path of three six-stars, or a deep triangle with at most one
all-shell face and total degree eighteen or nineteen. -/
structure Three (D : PhysicalDiagram d m r) (Q : Finset (Fin n)) where
  a : Fin n
  b : Fin n
  c : Fin n
  distinct : a≠b ∧ a≠c ∧ b≠c
  labels : deep D Q={a,b,c}
  central : (onBlock D.labels.1 Q).card=14
  centralTriangle : ({a,b,c}:Finset (Fin n))∈onBlock D.labels.1 Q ↔ edges D.labels.1 a b c=3
  ledger : (neighbors D.labels.1 a).card+(neighbors D.labels.1 b).card+(neighbors D.labels.1 c).card+
      (pure D Q).card+(if edges D.labels.1 a b c=3 then 1 else 0)=14+2*edges D.labels.1 a b c
  highShapes : (∀ z∈deep D Q,6≤(neighbors D.labels.1 z).card) →
      (edges D.labels.1 a b c=2 ∧ (pure D Q).card=0 ∧ ∀ z∈deep D Q,(neighbors D.labels.1 z).card=6) ∨
      (edges D.labels.1 a b c=3 ∧ ((pure D Q).card=1 ∧ (∀ z∈deep D Q,(neighbors D.labels.1 z).card=6) ∨
       (pure D Q).card=0 ∧ (neighbors D.labels.1 a).card+(neighbors D.labels.1 b).card+(neighbors D.labels.1 c).card=19))

theorem three (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (q13 : Q.card=13) (ten : P.size=10) : Nonempty (Three D Q) := by
  let F:=onBlock D.labels.1 Q
  have total : F.card=14:=by have count:=P.face_count;change (onBlock D.labels.1 Q).card=14;omega
  have sub : shell Q (positiveOwners d) D.labels.1⊆Q:=Finset.filter_subset _ _
  have size:=Finset.card_sdiff_add_card_eq_card sub
  change (deep D Q).card+_=_ at size
  have ks : (shell Q (positiveOwners d) D.labels.1).card=P.size:=P.size_eq.symm
  obtain ⟨a,b,c,ab,ac,bc,labels⟩:=Finset.card_eq_three.mp (show (deep D Q).card=3 by omega)
  have mem : a∈deep D Q ∧ b∈deep D Q ∧ c∈deep D Q:=by rw [labels];simp
  let E:=edges D.labels.1 a b c
  have test : E=3 ↔ b∈neighbors D.labels.1 a ∧ c∈neighbors D.labels.1 b ∧ a∈neighbors D.labels.1 c := by
    by_cases h:b∈neighbors D.labels.1 a <;> by_cases j:c∈neighbors D.labels.1 b <;> by_cases k:a∈neighbors D.labels.1 c <;>
      simp [E,edges,edgeBit,h,j,k]
  have neBound : E≤3:=by unfold E edges edgeBit;split <;> split <;> split <;> decide
  have triangle : ({a,b,c}:Finset (Fin n))∈F ↔ E=3 := by
    constructor
    · intro h;have f:=(Finset.mem_filter.mp h).1
      exact test.mpr ⟨adjacent_of_face f ab (by simp) (by simp),adjacent_of_face f bc (by simp) (by simp),
        adjacent_of_face f ac.symm (by simp) (by simp)⟩
    · intro h;obtain ⟨u,v,w⟩:=test.mp h
      refine Finset.mem_filter.mpr ⟨original_three D u v w,?_⟩
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨(Finset.mem_sdiff.mp mem.1).1,(Finset.mem_sdiff.mp mem.2.1).1,(Finset.mem_sdiff.mp mem.2.2).1⟩
  have pureSet : F.filter (fun f=>a∉f ∧ b∉f ∧ c∉f)=pure D Q := by
    ext f
    simp only [pure,Finset.mem_filter]
    constructor
    · rintro ⟨mf,h⟩;exact ⟨mf,(no_deep_iff mf).mpr (by simpa [labels] using h)⟩
    · rintro ⟨mf,h⟩;exact ⟨mf,by simpa [labels] using (no_deep_iff mf).mp h⟩
  have triples : (F.filter (fun f=>a∈f ∧ b∈f ∧ c∈f)).card=if E=3 then 1 else 0 := by
    have eq : F.filter (fun f=>a∈f ∧ b∈f ∧ c∈f)=if E=3 then {{a,b,c}} else ∅ := by
      ext f
      by_cases yes:E=3
      · rw [ite_eq_left yes,Finset.mem_singleton,Finset.mem_filter]
        constructor
        · rintro ⟨fm,ha,hb,hc⟩;exact (pos_three (Finset.mem_filter.mp fm).1 ha hb hc ab ac bc).symm
        · rintro rfl;exact ⟨triangle.mpr yes,by simp⟩
      · rw [ite_eq_right yes,Finset.mem_filter]
        simp only [Finset.notMem_empty,iff_false]
        rintro ⟨fm,ha,hb,hc⟩
        exact yes (triangle.mp ((pos_three (Finset.mem_filter.mp fm).1 ha hb hc ab ac bc).symm ▸ fm))
    rw [eq];split <;> simp
  have pair {x y : Fin n} (mx:x∈deep D Q) (my:y∈deep D Q) (xy:x≠y) :
      (DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces F x y).card=2*edgeBit D.labels.1 x y := by
    rw [SixteenSingleEar.Ten.deep_pair P mx my xy];by_cases h:y∈neighbors D.labels.1 x <;> simp [edgeBit,h]
  have sum:=DiskCovering.N29.Lower.B16.Classification.SixteenCore.count_three_sites F a b c
  rw [pureSet,triples,total,(B.star a mem.1).2.1,(B.star b mem.2.1).2.1,(B.star c mem.2.2).2.1,
    pair mem.1 mem.2.1 ab,pair mem.2.1 mem.2.2 bc,pair mem.2.2 mem.1 ac.symm] at sum
  have ledger : (neighbors D.labels.1 a).card+(neighbors D.labels.1 b).card+(neighbors D.labels.1 c).card+
      (pure D Q).card+(if E=3 then 1 else 0)=14+2*E := by
    calc
      _=14+2*edgeBit D.labels.1 a b+2*edgeBit D.labels.1 b c+2*edgeBit D.labels.1 c a := sum
      _=14+2*E:=by dsimp only [E,edges];omega
  refine ⟨⟨a,b,c,⟨ab,ac,bc⟩,labels,total,triangle,ledger,?_⟩⟩
  intro lo
  have A:=lo a mem.1;have B:=lo b mem.2.1;have C:=lo c mem.2.2
  have six (h:(neighbors D.labels.1 a).card+(neighbors D.labels.1 b).card+(neighbors D.labels.1 c).card=18) :
      ∀ z∈deep D Q,(neighbors D.labels.1 z).card=6 := by
    intro z hz;rw [labels] at hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> omega
  by_cases h:E=3
  · rw [ite_eq_left h] at ledger
    right;refine ⟨h,?_⟩
    by_cases zero:(pure D Q).card=0
    · exact Or.inr ⟨zero,by omega⟩
    · exact Or.inl ⟨by omega,six (by omega)⟩
  · rw [ite_eq_right h] at ledger
    left;exact ⟨by change E=2;omega,by omega,six (by omega)⟩
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
