module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Routes
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Catalog

@[expose] public section

/-! A single incidence test assigns each surviving rim word either to an
already certified original exterior graph or to a shorter remaining list. -/

namespace DiskCovering.N25.B15.NineExterior.ResidualWords
open Classification

structure Table where
  keys : Array Nat
  choices : Array Nat

def word (i : Fin 1305) : Word := WordTest.digits (Words.Patterns.data.words.getD i.val 0)

def test (t : Table) (i : Fin 1305) : Bool :=
  let choice := t.choices.getD i.val (routes.length+t.keys.size)
  if k : choice<routes.length then equalWord (routes.get ⟨choice,k⟩).word (word i)
  else
    let j := choice-routes.length
    if h : j<t.keys.size then equalWord (WordTest.digits t.keys[j]) (word i) else false

def check (t : Table) : Bool := decide (t.keys.size=674) &&
  (List.finRange 1305).all (test t)

theorem route (t : Table) (cert : check t=true) (i : Fin 1305) :
    (∃r∈routes,r.word=word i) ∨ ∃j : Fin 674,word i=WordTest.digits (t.keys.getD j.val 0) := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp cert
  have n : t.keys.size=674 := of_decide_eq_true size
  let choice := t.choices.getD i.val (routes.length+t.keys.size)
  have known := List.all_eq_true.mp all i (List.mem_finRange i)
  by_cases k : choice<routes.length
  · have hit : equalWord (routes.get ⟨choice,k⟩).word (word i)=true := by
      dsimp only [test] at known
      dsimp only [choice] at k
      rw [dite_eq_left k] at known
      exact known
    exact Or.inl ⟨_,List.get_mem _ _,equalWord_sound hit⟩
  · let j := choice-routes.length
    by_cases hj : j<t.keys.size
    · have eqn : equalWord (WordTest.digits t.keys[j]) (word i)=true := by
        dsimp only [test] at known
        dsimp only [choice] at k
        dsimp only [j,choice] at hj
        rw [dite_eq_right k,dite_eq_left hj] at known
        exact known
      refine Or.inr ⟨⟨j,by omega⟩,?_⟩
      rw [Array.getD,dite_eq_left hj]
      exact (equalWord_sound eqn).symm
    · dsimp only [test] at known
      dsimp only [choice] at k
      dsimp only [j,choice] at hj
      rw [dite_eq_right k,dite_eq_right hj] at known
      exact (Bool.false_ne_true known).elim

theorem original (t : Table) (cert : check t=true) {ρ : ℝ} (C : Prepared25 ρ)
    (D : CentralPatchBoundary.Data C.center C.centralBlock) (P : NineCore.Actual.Parameters C)
    (hB : C.boundary.count=15) (m : BoundaryPhase.CyclicMap 9) (rev : Bool)
    (i : Fin 1305) (shape : Relabel.word C D P hB m rev=word i) :
    ∃j : Fin 674, Relabel.word C D P hB m rev=WordTest.digits (t.keys.getD j.val 0) := by
  rcases route t cert i with ⟨r,listed,eqn⟩|⟨j,hj⟩
  · let a := PhysicalWord.order (Relabel.supports C D P hB m) rev
    have hit : Relabel.Matches C D P hB r.word a m := by
      rw [eqn,←shape]
      exact Relabel.matches_word C D P hB m rev
    exact (impossible_on_word listed (Relabel.original C D P hB _ a m hit)).elim
  · exact ⟨j,shape.trans hj⟩

end DiskCovering.N25.B15.NineExterior.ResidualWords
