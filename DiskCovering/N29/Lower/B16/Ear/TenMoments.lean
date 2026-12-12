module

public import DiskCovering.N29.Lower.B16.Ear.TenCensus
meta import DiskCovering.N29.Lower.B16.Ear.TenCensus

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed original)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def bit (v : Prop) [Decidable v] : ℕ:=if v then 1 else 0
def pureSSS (u : Kind) (k : Fin 3) := bit (u.1=∅ ∧ u.2=k)
def single (u : Kind) (j : Fin 3) := bit (u.1={j})
def paired (u : Kind) (j : Fin 3) := bit (u.1={j} ∧ u.2.val=1)
def edge (u : Kind) (j : Fin 3) := bit (j∈u.1 ∧ j+1∈u.1)
def triple (u : Kind) := bit (u.1=Finset.univ)
def vertex (u : Kind) (j : Fin 3) := bit (j∈u.1)
def admissible (u : Kind) := u.1.Nonempty → u.2.val≤1 ∧ (0<u.2.val → u.1.card=1)

theorem unit_counts : ∀ u : Kind,admissible u →
    1+2*triple u=(∑ k,pureSSS u k)+(∑ j,single u j)+(∑ j,edge u j) ∧
    u.2.val=pureSSS u 1+2*pureSSS u 2+(∑ j,paired u j) ∧
    ∀ j,vertex u j+triple u=single u j+edge u j+edge u (j-1) := by
  unfold admissible pureSSS single edge triple paired vertex bit
  native_decide

def moment (c : Kind→ℕ) (g : Kind→ℕ) := ∑ u,c u*g u

structure Counts (H : Observed D Q hb P i R) : Prop where
  faces : 14+2*moment (count H) triple=(∑ k,moment (count H) (pureSSS · k))+
    (∑ j,moment (count H) (single · j))+(∑ j,moment (count H) (edge · j))
  shell : 10=moment (count H) (pureSSS · 1)+2*moment (count H) (pureSSS · 2)+(∑ j,moment (count H) (paired · j))
  stars : ∀ j,(neighbors D.labels.1 (H.site j)).card+moment (count H) triple=
    moment (count H) (single · j)+moment (count H) (edge · j)+moment (count H) (edge · (j-1))
  supports : ∀ j,moment (count H) (paired · j)≤moment (count H) (single · j)

set_option maxHeartbeats 450000 in
theorem moments (ten : P.size=10) (H : Observed D Q hb P i R) : Counts H := by
  let c:=count H
  have orig:=original ten H
  have each (u : Kind) (k : Fin 3) :
      c u+2*(c u*triple u)=(∑ j,c u*pureSSS u j)+(∑ j,c u*single u j)+(∑ j,c u*edge u j) ∧
      c u*u.2.val=c u*pureSSS u 1+2*(c u*pureSSS u 2)+(∑ j,c u*paired u j) ∧
      c u*vertex u k+c u*triple u=c u*single u k+c u*edge u k+c u*edge u (k-1) := by
    by_cases empty : c u=0
    · simp [empty]
    have eq:=unit_counts u (orig.role u (Nat.pos_of_ne_zero empty))
    have one:=congrArg (c u*·) eq.1
    have two:=congrArg (c u*·) eq.2.1
    have three:=congrArg (c u*·) (eq.2.2 k)
    simp only [Nat.mul_add,Finset.mul_sum,Nat.mul_one] at one two three
    constructor
    · simpa only [Nat.mul_left_comm (c u) 2] using one
    · exact ⟨by simpa only [Nat.mul_left_comm (c u) 2] using two,three⟩
  have swap (g : Kind→Fin 3→ℕ) : (∑ u,c u*(∑ j,g u j))=∑ j,moment c (g · j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have count14 : (∑ u,c u)=14:=orig.faces
  have count10 : (∑ u,c u*u.2.val)=10:=orig.shellSides
  constructor
  · have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _=>(each u 0).1)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,count14] at eq
    rw [swap pureSSS,swap single,swap edge] at eq
    exact eq
  · have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _=>(each u 0).2.1)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,count10] at eq
    rw [swap paired] at eq
    exact eq
  · intro j
    have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _=>(each u j).2.2)
    simp only [Finset.sum_add_distrib] at eq
    have vv : (∑ u,c u*vertex u j)=(neighbors D.labels.1 (H.site j)).card:=orig.degrees j
    rw [vv] at eq;exact eq
  · intro j
    apply Finset.sum_le_sum;intro u _
    apply Nat.mul_le_mul_left
    dsimp only [paired,single,bit]
    split
    · rename_i h;rw [ite_eq_left h.1]
    · exact Nat.zero_le _
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
