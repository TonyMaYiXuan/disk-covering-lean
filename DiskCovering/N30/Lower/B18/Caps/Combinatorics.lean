module

public import DiskCovering.N30.Lower.B18.Planar.BondMask
meta import DiskCovering.N30.Lower.B18.Planar.BondMask

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics

variable {n : ℕ} [NeZero n]

def two (A : Finset (Fin n)) (p : Fin n) := p∈A ∧ p+1∉A ∧ p+2∈A
instance (A : Finset (Fin n)) (p : Fin n) : Decidable (two A p) := by unfold two; infer_instance

def three (A : Finset (Fin n)) (p : Fin n) := p∈A ∧ p+1∉A ∧ p+2∉A ∧ p+3∈A
instance (A : Finset (Fin n)) (p : Fin n) : Decidable (three A p) := by unfold three; infer_instance

def doubleStarts (A : Finset (Fin n)) := Finset.univ.filter (three A)

def capRows (A B : Finset (Fin n)) : Finset (Finset (Fin n)) := A.biUnion fun p =>
  if two A p then {{p,p+1,p+2}} else
  if three A p then
    if p∈B then {{p,p+1,p+2},{p,p+2,p+3}} else {{p,p+1,p+3},{p+1,p+2,p+3}}
  else ∅

def eligible (A : Finset (Fin n)) :=
  3≤A.card ∧ ∀ i j : Fin n, ({i,j}:Finset _)∈Planar.B18Actual.ActiveCycle.pairs A → Planar.B18Actual.BondMask.allowed A i j
instance (A : Finset (Fin n)) : Decidable (eligible A) := by unfold eligible; infer_instance

def keep (A B : Finset (Fin n)) (i j : Fin n) := Planar.B18Actual.BondMask.allowed A i j ∧
  ∀ p∈doubleStarts A, if p∈B then ({i,j}:Finset _)≠{p+1,p+3} else ({i,j}:Finset _)≠{p,p+2}
instance (A B : Finset (Fin n)) (i j : Fin n) : Decidable (keep A B i j) := by unfold keep; infer_instance

def cliqueRows (A B : Finset (Fin n)) :=
  let ordered := (Finset.univ : Finset (Fin n)).product Finset.univ
  let good := ordered.filter fun e=>keep A B e.1 e.2
  (Finset.univ.powersetCard 3).filter fun s : Finset (Fin n) =>
    ∀ i∈s,∀ j∈s, i≠j → (i,j)∈good

private def test (A : Finset (Fin n)) :=
  if eligible A then (doubleStarts A).powerset.checkAll (fun B =>
    decide (cliqueRows A B=capRows A B ∧ (capRows A B).card=n-A.card))
  else true

private theorem accepts_aux :
    ((Finset.univ : Finset (Fin 10)).powerset.checkAll test=true) ∧
    ((Finset.univ : Finset (Fin 11)).powerset.checkAll test=true) := by
  refine ⟨by native_decide,by native_decide⟩

private theorem accepts (sizes : n=10 ∨ n=11) :
    (Finset.univ : Finset (Fin n)).powerset.checkAll test=true := by
  rcases sizes with rfl|rfl
  · convert accepts_aux.1
  · convert accepts_aux.2

theorem bound (sizes : n=10 ∨ n=11) (A B : Finset (Fin n)) (shape : eligible A)
    (valid : B⊆doubleStarts A) : cliqueRows A B=capRows A B ∧ (capRows A B).card=n-A.card := by
  have h := (Finset.checkAll_eq_true _ _).mp (accepts sizes) A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [test,ite_eq_left shape] at h
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp h B (Finset.mem_powerset.mpr valid))

theorem mem_cliques {A B s : Finset (Fin n)} (card : s.card=3)
    (rods : ∀i∈s,∀j∈s,i≠j → keep A B i j) : s∈cliqueRows A B := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩,?_⟩
  exact fun i hi j hj diff => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _⟩,rods i hi j hj diff⟩

private theorem short_start_arith_aux :
    (∀ p s : Fin 10,p≠p+3 ∧ (Planar.B18Actual.ActiveCycle.between p (p+3) s → s=p+1 ∨ s=p+2)) ∧
    (∀ p s : Fin 11,p≠p+3 ∧ (Planar.B18Actual.ActiveCycle.between p (p+3) s → s=p+1 ∨ s=p+2)) := by
  refine ⟨by native_decide,by native_decide⟩

private theorem short_start_arith (size : n=10 ∨ n=11) : ∀ p s : Fin n,
    p≠p+3 ∧ (Planar.B18Actual.ActiveCycle.between p (p+3) s → s=p+1 ∨ s=p+2) := by
  rcases size with rfl|rfl
  · convert short_start_arith_aux.1
  · convert short_start_arith_aux.2

theorem three_pair (size : n=10 ∨ n=11) (A : Finset (Fin n)) {p : Fin n} (h : p∈doubleStarts A) :
    ({p,p+3}:Finset _)∈Planar.B18Actual.ActiveCycle.pairs A := by
  obtain ⟨pa,na,nb,qa⟩ := (Finset.mem_filter.mp h).2
  apply Planar.B18Actual.ActiveCycle.from_clear pa qa (short_start_arith size p p).1
  exact Or.inl (fun s hs between => ((short_start_arith size p s).2 between).elim
    (fun eq=>na (eq ▸ hs)) (fun eq=>nb (eq ▸ hs)))

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics
