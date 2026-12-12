module

public import DiskCovering.N29.Lower.B16.Ear.TenScreen
meta import DiskCovering.N29.Lower.B16.Ear.TenScreen

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed original single)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open B18.Classification.Eighteen.Chord (neighbor_symm)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def marker (o : Fin 3→Fin 3) (u : Kind) : Channel→ℕ
  | none=>triple u
  | some (k,j)=>if k=0 then pureSSS u j else if k=1 then single u (o j) else if k=2 then paired u (o j)
    else bit (o j∈u.1 ∧ o (j+1)∈u.1)
theorem resolve : ∀ (o : Fin 3→Fin 3),Function.Injective o → ∀ (W : Finset (Fin 3)) (u : Kind),admissible u →
    roof (W.image o) u=∑ ch,(marker o u ch:ℚ)*coefficient W ch := by
  unfold Function.Injective admissible marker coefficient roof pureSSS single paired triple bit
  native_decide

theorem edge_table (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H) (j : Fin 3) :
    moment (count H) (marker (orderedKey O) · (some (3,j)))=
      (if j=2 then 2*flag (decide (adj H O.right O.left)) else 2) := by
  let o:=orderedKey O
  have ne : o j≠o (j+1):=by fin_cases j <;> simp [o,orderedKey,O.lm,O.lr.symm,O.mr]
  have count:= (original ten H).deepPairs (o j) (o (j+1)) ne
  change Total _ (fun u=>o j∈u.1 ∧ o (j+1)∈u.1)=_
  rw [count]
  have one : H.site O.middle∈neighbors D.labels.1 (H.site O.left) := O.edge1
  have two : H.site O.right∈neighbors D.labels.1 (H.site O.middle) := O.edge2
  fin_cases j
  · simp [o,orderedKey,one]
  · simp [o,orderedKey,two]
  · by_cases closed : H.site O.left∈neighbors D.labels.1 (H.site O.right) <;> simp [o,orderedKey,adj,closed,flag]

theorem all_readings (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H) :
    ∀ ch,moment (count H) (marker (orderedKey O) · ch)=amount (decide (adj H O.right O.left))
      (fun k=>moment (count H) (pureSSS · k)) (fun j=>solos H (orderedKey O j)) (fun j=>backed H (orderedKey O j)) ch := by
  intro ch;rcases ch with _|⟨k,j⟩
  · let e:=fun j k:Fin 3=>decide (adj H j k)
    have sym (j k:Fin 3) : e j k=e k j:=by
      have eq : adj H j k ↔ adj H k j:=⟨neighbor_symm,neighbor_symm⟩
      change decide (adj H j k)=decide (adj H k j);rw [eq]
    have cycle:=(tagged e O.left O.middle O.right O.lm O.lr O.mr sym (decide_eq_true O.edge1) (decide_eq_true O.edge2)).1
    have source:=(original ten H).deepTriple
    have eq : moment (count H) triple=Total (count H) (fun u=>u.1=Finset.univ) := rfl
    change moment (count H) triple=flag (e O.right O.left)
    rw [eq,source,←cycle]
    by_cases a : H.site 1∈neighbors D.labels.1 (H.site 0) <;>
      by_cases b : H.site 2∈neighbors D.labels.1 (H.site 1) <;>
      by_cases c : H.site 0∈neighbors D.labels.1 (H.site 2) <;>
      simp [e,flag,adj,a,b,c]
  · fin_cases k
    · rfl
    · rfl
    · rfl
    · exact edge_table ten H O j

theorem actual_price (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H) (W : Finset (Fin 3)) :
    upper (count H) (W.image (orderedKey O))=rowPrice (decide (adj H O.right O.left))
      (fun k=>moment (count H) (pureSSS · k)) (fun j=>solos H (orderedKey O j)) (fun j=>backed H (orderedKey O j)) W := by
  let c:=count H;let o:=orderedKey O
  have inj:Function.Injective o:=by
    intro a b h;fin_cases a <;> fin_cases b <;> simp [o,orderedKey,O.lm,O.lr,O.mr,O.lm.symm,O.lr.symm,O.mr.symm] at h ⊢
  have per (u : Kind) : (c u:ℚ)*roof (W.image o) u=∑ ch,((c u*marker o u ch:ℕ):ℚ)*coefficient W ch:=by
    by_cases absent : c u=0
    · simp [absent]
    rw [resolve o inj W u ((original ten H).role u (Nat.pos_of_ne_zero absent)),Finset.mul_sum]
    apply Finset.sum_congr rfl;intro ch _;push_cast;ring
  unfold upper rowPrice
  rw [Finset.card_image_of_injective _ inj]
  congr 1
  change (∑ u,(c u:ℚ)*roof (W.image o) u)=_
  simp_rw [per];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro ch _
  rw [←Finset.sum_mul,←Nat.cast_sum]
  exact congrArg (fun k:ℕ=>(k:ℚ)*coefficient W ch) (all_readings ten H O ch)

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
