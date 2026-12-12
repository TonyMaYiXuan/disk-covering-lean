module

public import DiskCovering.N29.Lower.B15.Four.DeepConnected

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim cyclicEdges diskEdges onBlock)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

/-- Actual edges contained in a selected set of original vertices. -/
def innerEdges (E : FaceSet n) (J : Finset (Fin n)) := E.filter (fun e=>e⊆J)
def hits (F : FaceSet n) (e : Finset (Fin n)) := (F.filter (fun f=>e⊆f)).card
def pairsIn (J f : Finset (Fin n)) := ((f∩J).powersetCard 2).card

theorem pair_count {F E : FaceSet n} (J : Finset (Fin n))
    (real : ∀ f∈F,∀ e∈f.powersetCard 2,e∈E) (size : ∀ e∈E,e.card=2) :
    (∑ f∈F,pairsIn J f)=∑ e∈innerEdges E J,hits F e := by
  let H:=innerEdges E J
  have each (f) (fm : f∈F) : (f∩J).powersetCard 2=H.filter (fun e=>e⊆f) := by
    ext e
    constructor
    · intro m
      obtain ⟨a,b⟩:=Finset.mem_powersetCard.mp m
      have af : e⊆f:=a.trans Finset.inter_subset_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨real f fm e (Finset.mem_powersetCard.mpr ⟨af,b⟩),
        a.trans Finset.inter_subset_right⟩,af⟩
    · intro m
      obtain ⟨h,sub⟩:=Finset.mem_filter.mp m
      obtain ⟨edge,sJ⟩:=Finset.mem_filter.mp h
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter sub sJ,size _ edge⟩
  calc
    _ = ∑ f∈F,∑ e∈H,if e⊆f then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f fm
      simp [pairsIn,each f fm,Finset.sum_boole]
    _ = ∑ e∈H,∑ f∈F,if e⊆f then 1 else 0 := Finset.sum_comm
    _ = _ := by simp [hits,H]

variable {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {m : ℕ} {v : Fin m→Fin n}
def boundaryPart (E : FaceSet n) (v : Fin m→Fin n) (J : Finset (Fin n)) :=
  (innerEdges E J).filter fun e=>e∈cyclicEdges v

theorem incidence_sum (J : Finset (Fin n)) (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) :
    let E:=onBlock (diskEdges D.labels.1) Q
    (∑ f∈onBlock D.labels.1 Q,pairsIn J f)+(boundaryPart E v J).card=2*(innerEdges E J).card := by
  let E:=onBlock (diskEdges D.labels.1) Q
  let F:=onBlock D.labels.1 Q
  let es:=innerEdges E J
  have eq:=pair_count (F:=F) (E:=E) J (fun f fm e em=>Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨f,(Finset.mem_filter.mp fm).1,em⟩,(Finset.mem_powersetCard.mp em).1.trans (Finset.mem_filter.mp fm).2⟩) (by
      intro e m;obtain ⟨f,_,ep⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp m).1
      exact (Finset.mem_powersetCard.mp ep).2)
  change (∑ f∈F,pairsIn J f)+(es.filter (fun e=>e∈cyclicEdges v)).card=2*es.card
  have card := (Finset.sum_boole (R:=ℕ) (fun e => e ∈ cyclicEdges v) es).symm
  change (es.filter (fun e => e ∈ cyclicEdges v)).card = _ at card
  change (∑ f∈F,pairsIn J f) = ∑ e∈es,hits F e at eq
  rw [eq,card,←Finset.sum_add_distrib]
  calc _=∑ _e∈es,2 := by
          apply Finset.sum_congr rfl
          intro e hm
          have h:=inc e (Finset.mem_filter.mp hm).1
          change hits F e=if e∈cyclicEdges v then 1 else 2 at h
          rw [h];split_ifs <;> decide
       _=_ := by simp [Nat.mul_comm]

def bin (F : FaceSet n) (J : Finset (Fin n)) (k : ℕ) := F.filter (fun f=>(f∩J).card=k)

theorem bins {F : FaceSet n} (J : Finset (Fin n)) (size : ∀ f∈F,f.card=3) :
    (bin F J 0).card+(bin F J 1).card+(bin F J 2).card+(bin F J 3).card=F.card ∧
    (∑ f∈F,pairsIn J f)=(bin F J 2).card+3*(bin F J 3).card := by
  have counts (f) (m : f∈F) :
      (if (f∩J).card=0 then 1 else 0)+(if (f∩J).card=1 then 1 else 0)+
        (if (f∩J).card=2 then 1 else 0)+(if (f∩J).card=3 then 1 else 0)=1 ∧
      pairsIn J f=(if (f∩J).card=2 then 1 else 0)+3*(if (f∩J).card=3 then 1 else 0) := by
    have bound:=(Finset.card_le_card (show f∩J⊆f from Finset.inter_subset_left)).trans_eq (size f m)
    rcases (show (f∩J).card=0 ∨ (f∩J).card=1 ∨ (f∩J).card=2 ∨ (f∩J).card=3 by omega) with h|h|h|h <;>
      norm_num [pairsIn,Finset.card_powersetCard,h,Nat.choose]
  have all:=Finset.sum_congr (s₁:=F) rfl (fun f m=>(counts f m).1)
  have other:=Finset.sum_congr (s₁:=F) rfl (fun f m=>(counts f m).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,mul_one] at all other
  exact ⟨all,other⟩

theorem complement_bin {F : FaceSet n} {Q S : Finset (Fin n)} (_ss : S⊆Q)
    (inside : ∀ f∈F,f⊆Q) (three : ∀ f∈F,f.card=3) {i j : ℕ} (sum : i+j=3) :
    bin F S i=bin F (Q\S) j := by
  ext f
  simp only [bin,Finset.mem_filter]
  apply and_congr_right
  intro fm
  have eq : f∩(Q\S)=f\S := by
    ext z
    by_cases zf : z∈f
    · simp [zf,inside _ fm zf]
    · simp [zf]
  rw [eq]
  have n:=Finset.card_sdiff_add_card_inter f S
  rw [three f fm] at n
  omega

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
