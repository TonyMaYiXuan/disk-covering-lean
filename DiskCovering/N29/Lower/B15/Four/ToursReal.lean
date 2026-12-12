module

public import DiskCovering.N29.Lower.B15.Four.EulerTour
meta import DiskCovering.N29.Lower.B15.Four.EulerTour

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Fin.NatCast BigOperators Classical
noncomputable section

def ownerIndex (B : Finset (Fin 10)) (j : Fin 10):=if j∈live B then j else j-1
theorem owner_step : ∀ B : Finset (Fin 10),(∀ i∈B,B18.K9.Classification.Eighteen.Chord.slot i 1∉B) → ∀ j : Fin 10,
    ownerIndex B j∈live B ∧ (j∈live B → ownerIndex B (j-1)=prev B j) ∧
    (j∉live B → ownerIndex B (j-1)=ownerIndex B j) := by native_decide

theorem travel_append (x : Fin 4) (a b : List U4) :
    travel x (a++b)=(travel x a).bind (fun y=>travel y b) := by
  induction a generalizing x with
  | nil=>rfl
  | cons e t ih=>cases h : step x e <;> simp [travel,h,ih]

def chain (w : Fin 10→List U4) : ℕ→List U4
  | 0=>[]
  | n+1=>chain w n++w ((n:Fin 10)+1)

theorem endAt (w : Fin 10→List U4) (side : Fin 10→Fin 4)
    (path : ∀ i,travel (side (i-1)) (w i)=some (side i)) (n : ℕ) :
    travel (side 0) (chain w n)=some (side (n:Fin 10)) := by
  induction n with
  | zero=>simp [chain,travel]
  | succ n ih=>
    rw [chain,travel_append,ih]
    have back : (n:Fin 10)+1-1=(n:Fin 10):=by abel
    simpa only [back,Option.bind_some,Nat.cast_succ] using path ((n:Fin 10)+1)

theorem tally (w : Fin 10→List U4) (e : U4) : (chain w 10).count e=∑ i : Fin 10,(w i).count e:=by
  have partial' (n : ℕ) : (chain w n).count e=∑ i∈Finset.range n,(w ((i:Fin 10)+1)).count e:=by
    induction n with
    | zero=>simp [chain]
    | succ n ih=>rw [chain,List.count_append,ih,Finset.sum_range_succ]
  rw [partial',←Fin.sum_univ_eq_sum_range (fun i : ℕ=>(w ((i:Fin 10)+1)).count e) 10]
  have cast (i : Fin 10) : (i.val:Fin 10)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [cast]
  exact Equiv.sum_comp (Equiv.addRight (1:Fin 10)) (fun i=>(w i).count e)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n}
structure Routed (N : Network D Q v) where
  word : Fin 10→List U4
  path : ∀ j,travel (N.back (ownerIndex (starts D Q v) (j-1))) (word j)=some (N.back (ownerIndex (starts D Q v) j))
  count : ∀ j e,(word j).count e=if e∈N.fanSides j then 1 else 0
  tips : ∀ j,j∉live (starts D Q v) → N.U j=∅
  perm : Fin 24
  offset : Corner N.k
  kept : preserves N.k perm
  first : N.back (ownerIndex (starts D Q v) 0)=rename perm (atCorner N.k offset)
  scan : chain word 10=canonical N.k perm offset

theorem route (N : Network D Q v) (cert : ∀ j,
    (j∈live (starts D Q v) → ∃ p : Path,LocalPath (N.fanSides j) (N.U j) (N.back (prev (starts D Q v) j)) (N.back j) p) ∧
    (j∉live (starts D Q v) → N.U j=∅)) : Nonempty (Routed N) := by
  let B:=starts D Q v
  let side (j : Fin 10):=N.back (ownerIndex B j)
  have at_j (j : Fin 10) : ∃ l : List U4,travel (side (j-1)) l=some (side j) ∧
      ∀ e : U4,l.count e=if e∈N.fanSides j then 1 else 0 := by
    obtain ⟨_,pre,tip⟩:=owner_step B N.disjointTips j
    by_cases liveJ : j∈live B
    · obtain ⟨p,a,b,_,edge,inj⟩:=(cert j).1 liveJ
      obtain ⟨hit,paid⟩:=local_counts p.last p.vertex inj
      refine ⟨tokens p,?_,fun e=>by rw [←edge];exact paid e⟩
      dsimp only [side];rw [pre liveJ,show ownerIndex B j=j from ite_eq_left liveJ,←a,←b]
      exact hit
    · have empty:=(cert j).2 liveJ
      have gone : N.fanSides j=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e m
        obtain ⟨es,sub⟩:=Finset.mem_filter.mp m
        have no : ∀ k (e : U4),e∈sourceSides.get k → e.Nonempty:=by native_decide
        obtain ⟨x,xm⟩:=no _ _ es
        exact Finset.notMem_empty x (empty ▸ sub xm)
      exact ⟨[],by simp [side,travel,tip liveJ],fun e=>by simp [gone]⟩
  choose w both using at_j
  have cycle:=endAt w side (fun j=>(both j).1) 10
  change travel (side 0) (chain w 10)=some (side 0) at cycle
  have each (e : U4) : (chain w 10).count e=(crossings N.k e).card:=by
    rw [tally];simp only [fun j=>(both j).2 e,Finset.sum_boole]
    by_cases m : e∈sourceSides.get N.k
    · have q : Finset.univ.filter (fun j=>e∈N.fanSides j)=shellChoices (central D Q) v N.w e:=by
        ext j;simp only [shellChoices,Finset.mem_filter,Finset.mem_univ,true_and]
        exact (N.getSDD m).symm
      rw [q]
      exact outer_fiber rfl rfl N.shell_labels N.vi N.sites N.DD N.DDD N.incidence m
    · have none (j : Fin 10) : e∉N.fanSides j:=fun h=>m (Finset.mem_filter.mp h).1
      have no : crossings N.k e=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun i im=>m ((Finset.mem_filter.mp im).2 ▸ walk_sides N.k i))
      simp [none,no]
  obtain ⟨p,s,ok,x,scan⟩:=winding N.k (chain w 10) (side 0) cycle each
  exact ⟨⟨w,fun j=>(both j).1,fun j=>(both j).2,fun j=>(cert j).2,p,s,ok,x,scan⟩⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
