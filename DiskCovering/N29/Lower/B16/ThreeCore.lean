module

public import DiskCovering.N29.Lower.B16.FiveExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenCore
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

def pairFaces (F : FaceSet n) (a b : Fin n) := F.filter (fun f => a∈f ∧ b∈f)

theorem count_three_sites (F : FaceSet n) (a b c : Fin n) :
    (F.filter (fun f => a∈f)).card+(F.filter (fun f => b∈f)).card+(F.filter (fun f => c∈f)).card+
    (F.filter (fun f => a∉f ∧ b∉f ∧ c∉f)).card+(F.filter (fun f => a∈f ∧ b∈f ∧ c∈f)).card =
    F.card+(pairFaces F a b).card+(pairFaces F b c).card+(pairFaces F c a).card := by
  let bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0
  have term (f : Finset (Fin n)) :
      bit (a∈f)+bit (b∈f)+bit (c∈f)+bit (a∉f ∧ b∉f ∧ c∉f)+bit (a∈f ∧ b∈f ∧ c∈f)
      =1+bit (a∈f ∧ b∈f)+bit (b∈f ∧ c∈f)+bit (c∈f ∧ a∈f) := by
    by_cases ha : a∈f <;> by_cases hb : b∈f <;> by_cases hc : c∈f <;> simp [bit,ha,hb,hc]
  have all := Finset.sum_congr (s₁:=F) rfl (fun f _ => term f)
  simpa only [bit,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Finset.sum_const,smul_eq_mul,mul_one,pairFaces] using all

private theorem bound (P : ShellPatch (positiveOwners d) Q D.labels.1)
    {a b : Fin n} (ne : a≠b) (aq : a∈Q) (bq : b∈Q) :
    (pairFaces (onBlock D.labels.1 Q) a b).card≤2 := by
  let F := onBlock D.labels.1 Q
  by_cases haveEdge : b∈neighbors D.labels.1 a
  · have he : ({a,b}:Finset (Fin n))∈onBlock (diskEdges D.labels.1) Q :=
      Finset.mem_filter.mpr ⟨mem_neighbors.mp haveEdge,by
        simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro aq bq⟩
    have inc := P.incidence _ he
    have eq : pairFaces F a b=F.filter (fun f => ({a,b}:Finset (Fin n))⊆f) := by
      ext f
      simp only [pairFaces,Finset.mem_filter,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    change (pairFaces F a b).card≤2
    rw [eq,inc];split <;> decide
  · have em : pairFaces F a b=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f h
      obtain ⟨fm,ha,hb⟩ := Finset.mem_filter.mp h
      exact haveEdge (adjacent_of_face (Finset.mem_filter.mp fm).1 ne ha hb)
    change (pairFaces F a b).card≤2
    simp only [em,Finset.card_empty,Nat.zero_le]

structure Three (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a≠b
  ac : a≠c
  bc : b≠c
  labels : deep D Q={a,b,c}
  triangle : ({a,b,c}:Finset (Fin n))∈onBlock D.labels.1 Q
  degree : ∀ z∈deep D Q,(neighbors D.labels.1 z).card=6
  filled : ∀ f∈onBlock D.labels.1 Q,∃ z∈deep D Q,z∈f
  both : (pairFaces (onBlock D.labels.1 Q) a b).card=2 ∧
    (pairFaces (onBlock D.labels.1 Q) b c).card=2 ∧ (pairFaces (onBlock D.labels.1 Q) c a).card=2

/-- The thirteen original triangles and the double incidence across the
three possible deep pairs force the central deep triangle and all degrees.
This argument does not require a canonical numbering of the shell. -/
theorem original (P : ShellPatch (positiveOwners d) Q D.labels.1) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (q : Q.card=12) (nine : P.size=9) (lo : ∀ z∈deep D Q,6≤(neighbors D.labels.1 z).card) :
    Nonempty (Three D Q) := by
  let F := onBlock D.labels.1 Q
  have cnt := P.face_count
  have ct : F.card=13 := by dsimp [F];omega
  have sh : ownerShell Q (positiveOwners d) (diskEdges D.labels.1)⊆Q := Finset.filter_subset _ _
  have card := Finset.card_sdiff_add_card_eq_card sh
  rw [←P.size_eq] at card
  change (deep D Q).card+P.size=Q.card at card
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp (show (deep D Q).card=3 by omega)
  have mem : a∈deep D Q ∧ b∈deep D Q ∧ c∈deep D Q := by rw [eq];simp
  obtain ⟨ad,bd,cd⟩ := mem
  have da := (B.star a ad).2.1
  have db := (B.star b bd).2.1
  have dc := (B.star c cd).2.1
  have lowA := lo a ad
  have lowB := lo b bd
  have lowC := lo c cd
  have pa := bound P ab (Finset.mem_sdiff.mp ad).1 (Finset.mem_sdiff.mp bd).1
  have pb := bound P bc (Finset.mem_sdiff.mp bd).1 (Finset.mem_sdiff.mp cd).1
  have pc := bound P ac.symm (Finset.mem_sdiff.mp cd).1 (Finset.mem_sdiff.mp ad).1
  have counts := count_three_sites F a b c
  change (pairFaces F a b).card≤2 at pa
  change (pairFaces F b c).card≤2 at pb
  change (pairFaces F c a).card≤2 at pc
  change (F.filter (fun f => a∈f)).card=_ at da
  change (F.filter (fun f => b∈f)).card=_ at db
  change (F.filter (fun f => c∈f)).card=_ at dc
  have adj {x y : Fin n} (xy : x≠y) (h : 0<(pairFaces F x y).card) : y∈neighbors D.labels.1 x := by
    obtain ⟨f,hf⟩ := Finset.card_pos.mp h
    obtain ⟨fm,hx,hy⟩ := Finset.mem_filter.mp hf
    exact adjacent_of_face (Finset.mem_filter.mp fm).1 xy hx hy
  have tri := original_three D (adj ab (by omega)) (adj bc (by omega)) (adj ac.symm (by omega))
  have central : ({a,b,c}:Finset (Fin n))∈F := Finset.mem_filter.mpr
    ⟨tri,by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨(Finset.mem_sdiff.mp ad).1,(Finset.mem_sdiff.mp bd).1,(Finset.mem_sdiff.mp cd).1⟩⟩
  have hasAll : 0<(F.filter (fun f => a∈f ∧ b∈f ∧ c∈f)).card :=
    Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨central,by simp⟩⟩
  have none : (F.filter (fun f => a∉f ∧ b∉f ∧ c∉f)).card=0 := by omega
  refine ⟨⟨a,b,c,ab,ac,bc,eq,central,?_,?_,?_⟩⟩
  · intro z hz
    rw [eq] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> omega
  · intro f hf
    by_contra! omitted
    have cm : f∈F.filter (fun g => a∉g ∧ b∉g ∧ c∉g) :=
      Finset.mem_filter.mpr ⟨hf,omitted a ad,omitted b bd,omitted c cd⟩
    exact (Finset.card_pos.mpr ⟨_,cm⟩).ne' none
  · change (pairFaces F a b).card=2 ∧ (pairFaces F b c).card=2 ∧ (pairFaces F c a).card=2
    omega

end
end DiskCovering.N29.Lower.B16.Classification.SixteenCore
