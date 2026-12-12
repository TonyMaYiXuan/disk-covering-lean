module

public import DiskCovering.N29.Lower.B15.Four.ShellPath
meta import DiskCovering.N29.Lower.B15.Four.ShellPath

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

def OriginalPaths {m : ℕ} (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop :=
  ∀ sz : m=10,let u:=fun j : Fin 10=>v (finCongr sz.symm j)
    ∃ N : Network D Q u,∀ j,
      (j∈live (starts D Q u) → ∃ p : Path,LocalPath (N.fanSides j) (N.U j) (N.back (prev (starts D Q u) j)) (N.back j) p) ∧
      (j∉live (starts D Q u) → N.U j=∅)

theorem original_paths {m : ℕ} {v o : Fin m→Fin n} (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (ps : P.size=m) (hq : Q.card=14)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (trim : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (draw : OriginalDrawing D Q v) (attach : n<(positiveOwners d).card+Q.card+4) :
    OriginalPaths D Q v := by
  intro sz
  rw [sz] at ps
  subst m
  obtain ⟨k,w,pos,back,sites,dd,ddd,rungs,faces⟩:=draw rfl
  let N : Network D Q v:=⟨k,w,pos,back,L.2.1,L.1,sites,dd,ddd,rungs,faces,(trim rfl).1.2.1,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.incidence A P ps L⟩
  have n:=P.face_count
  have large : 4<(central D Q).card:=by change (onBlock D.labels.1 Q).card+P.size+2=2*Q.card at n;change 4<(onBlock D.labels.1 Q).card;omega
  exact ⟨N,N.shell_path A attach large⟩
end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped BigOperators

def step (s : Fin 4) (e : U4) : Option (Fin 4) :=
  if s∈e ∧ e.card=2 then (List.finRange 4).find? (fun j=>decide (j∈e ∧ j≠s)) else none
def travel (u : Fin 4) : List U4→Option (Fin 4)
  | []=>some u
  | h::t=>(step u h).bind (fun v=>travel v t)

def tokens (p : Path) : List U4 :=
  ((List.finRange 3).filter (fun i=>decide (i.val<p.last.val))).map (fun i=>{p.vertex i.castSucc,p.vertex i.succ})

theorem local_counts : ∀ (u : Fin 4) (v : Fin 4→Fin 4),
    (∀ i j : Fin 4,i≤u → j≤u → v i=v j → i=j) →
    travel (v 0) (tokens ⟨u,v⟩)=some (v u) ∧
      ∀ e : U4,(tokens ⟨u,v⟩).count e=if e∈(⟨u,v⟩:Path).edges then 1 else 0 := by native_decide

def pool : List U4 := (List.finRange 16).map (fun m=>Finset.univ.filter (fun i : Fin 4=>m.val.testBit i.val))
private theorem pool_complete : ∀ e : U4,e∈pool := by native_decide

def candidates : ℕ→(Fin 4)→(U4→ℕ)→List (List U4)
  | 0,_,_=>[[]]
  | n+1,x,c=>pool.flatMap (fun e=>
      if c e=0 then [] else match step x e with
      | none=>[]
      | some y=>(candidates n y (fun a=>if a=e then c a-1 else c a)).map (e::·))

theorem covers (l : List U4) (x v : Fin 4) (c : U4→ℕ)
    (h : travel x l=some v) (budget : ∀ a,l.count a≤c a) : l∈candidates l.length x c := by
  induction l generalizing x c with
  | nil=>simp [candidates]
  | cons e t ih=>
    have positive : c e≠0:=by have hh:=budget e;simp at hh;omega
    have remaining (a : U4) : t.count a≤(if a=e then c a-1 else c a):=by
      have hh:=budget a
      by_cases eq : a=e
      · subst a;simp at hh ⊢;omega
      · simpa [List.count_cons,eq,Ne.symm eq] using hh
    cases next : step x e with
    | none=>simp [travel,next] at h
    | some y=>
      have h' : travel y t=some v:=by simpa [travel,next] using h
      simp only [List.length_cons,candidates,List.mem_flatMap]
      refine ⟨e,pool_complete e,?_⟩
      simp only [positive,ite_false,next,List.mem_map]
      exact ⟨t,ih y _ h' remaining,rfl⟩

def spin (k : Fin 4) (s i : Corner k) : Corner k:=((finRotate _ : Corner k→Corner k)^[s.val]) i
def canonical (k : Fin 4) (p : Fin 24) (s : Corner k) : List U4:=
  List.ofFn fun i : Corner k=>(walkEdge k (spin k s i)).image (rename p)
abbrev preserves (k : Fin 4) (p : Fin 24) :=
  (sourceSides.get k).image (fun e=>e.image (rename p))=sourceSides.get k ∧
  (sourceTriangles.get k).image (fun f=>f.image (rename p))=sourceTriangles.get k

theorem tours : ∀ k (x : Fin 4),∀ l∈candidates (sourceWalk.get k).length x (fun e=>(crossings k e).card),
    ∃ p : Fin 24,∃ s : Corner k,preserves k p ∧ x=rename p (atCorner k s) ∧ l=canonical k p s := by native_decide

theorem length_counts (l : List U4) : (∑ e : U4,l.count e)=l.length:=by
  induction l with
  | nil=>simp
  | cons a l ih=>simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq,add_comm]

theorem winding (k : Fin 4) (l : List U4) (x : Fin 4) (closed : travel x l=some x)
    (inventory : ∀ e,l.count e=(crossings k e).card) :
    ∃ p : Fin 24,∃ s : Corner k,preserves k p ∧ x=rename p (atCorner k s) ∧ l=canonical k p s := by
  have num : l.length=(sourceWalk.get k).length:=by
    rw [←length_counts];simp only [inventory]
    exact (by native_decide : ∀ k : Fin 4,(∑ e : U4,(crossings k e).card)=(sourceWalk.get k).length) k
  have m:=covers l x x (fun e=>(crossings k e).card) closed (fun e=>(inventory e).le)
  rw [num] at m
  exact tours k x l m

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
