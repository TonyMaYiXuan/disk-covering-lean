module

public import DiskCovering.N29.Lower.B15.Bridge.Frame
meta import DiskCovering.N29.Lower.B15.Bridge.Frame

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter

def triangleBits (a b c : Bool) (i j : Deep) : Bool :=
  if i=j then false else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then a
  else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then b else c

def perm (p : Fin 6) (i : Deep) := (permutations.get p).get i

theorem perm_bij : ∀ p : Fin 6,Function.Bijective (perm p) := by decide +kernel
theorem deep_permute : ∀ (tri a b c : Bool),
    (if tri then a=true ∧ b=true ∧ c=true
      else (a,b,c)∈([(false,true,true),(true,false,true),(true,true,false)]:List (Bool×Bool×Bool))) →
    ∃ p : Fin 6,∀ i j : Deep,triangleBits a b c (perm p i) (perm p j)=dd tri i j := by
  intro tri a b c
  cases tri <;> cases a <;> cases b <;> cases c <;> simp <;> decide +kernel

private theorem chain_bits : ∀ (tri a b c : Bool),
    ((tri=true ∧ (if a then 2 else 0)=2 ∧ (if b then 2 else 0)=2 ∧ (if c then 2 else 0)=2) ∨
     (tri=false ∧ ((if a then 2 else 0),(if b then 2 else 0),(if c then 2 else 0)) ∈
       ([(0,2,2),(2,0,2),(2,2,0)]:List (Nat×Nat×Nat)))) →
      (if tri then a=true ∧ b=true ∧ c=true
       else (a,b,c)∈([(false,true,true),(true,false,true),(true,true,false)]:List (Bool×Bool×Bool))) := by
  intro tri a b c
  cases tri <;> cases a <;> cases b <;> cases c <;> simp

open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem deep_frame (P : ShellPatch (positiveOwners d) Q D.labels.1) (C : Core D Q) :
    let tri := decide (({C.a,C.b,C.c}:Finset (Fin n))∈onBlock D.labels.1 Q)
    ∃ p : Fin 6,∀ i j : Deep,dd tri i j=true ↔
      sites C (perm p j)∈neighbors D.labels.1 (sites C (perm p i)) := by
  let F := D.labels.1
  let adj := fun x y : Fin n => decide (y∈neighbors F x)
  let tri := decide (({C.a,C.b,C.c}:Finset (Fin n))∈onBlock F Q)
  let a := adj C.a C.b
  let b := adj C.b C.c
  let c := adj C.c C.a
  have self (i : Fin n) : adj i i=false := by simp [adj,not_self]
  have symm (i j : Fin n) : adj i j=adj j i := by
    have sym : j∈neighbors F i ↔ i∈neighbors F j := ⟨neighbor_symm,neighbor_symm⟩
    exact Bool.eq_iff_iff.mpr (by simpa [adj] using sym)
  have e (i j : Deep) : triangleBits a b c i j=adj (sites C i) (sites C j) := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (self _).symm | exact symm _ _
  have mem : C.a∈deep D Q ∧ C.b∈deep D Q ∧ C.c∈deep D Q := by rw [C.labels];simp
  have one (i j : Fin n) (hi : i∈deep D Q) (hj : j∈deep D Q) (ne : i≠j) :
      pairCount (onBlock F Q) i j=(if adj i j then 2 else 0) := by
    simpa [adj,F] using pair_inside P hi hj ne
  have row := C.chain
  let T : Finset (Fin n) := {C.a,C.b,C.c}
  let E := onBlock F Q
  change (T∈E ∧ (outerFaces E C.a C.b C.c).card=1 ∧
    pairCount E C.a C.b=2 ∧ pairCount E C.b C.c=2 ∧ pairCount E C.c C.a=2) ∨
    (T∉E ∧ (outerFaces E C.a C.b C.c).card=0 ∧
      (pairCount E C.a C.b,pairCount E C.b C.c,pairCount E C.c C.a)∈
       ([(0,2,2),(2,0,2),(2,2,0)]:List (Nat×Nat×Nat))) at row
  have ab : pairCount E C.a C.b = (if a then 2 else 0) := one C.a C.b mem.1 mem.2.1 C.distinct.1
  have bc : pairCount E C.b C.c = (if b then 2 else 0) := one C.b C.c mem.2.1 mem.2.2 C.distinct.2.1
  have ca : pairCount E C.c C.a = (if c then 2 else 0) := one C.c C.a mem.2.2 mem.1 C.distinct.2.2
  rw [ab,bc,ca] at row
  have ok := chain_bits tri a b c (by
    rcases row with ⟨present,_,A,B,C₀⟩ | ⟨absent,_,path⟩
    · exact Or.inl ⟨decide_eq_true present,A,B,C₀⟩
    · exact Or.inr ⟨decide_eq_false absent,path⟩)
  obtain ⟨p,hp⟩ := deep_permute tri a b c ok
  refine ⟨p,fun i j => ?_⟩
  rw [←hp i j,e]
  exact decide_eq_true_iff

def relabel (s : Shell) (p : Fin 6) (x : Vertex) : Vertex :=
  if h : x.val<10 then sx (s+⟨x.val,h⟩) else dx (perm p ⟨x.val-10,by omega⟩)

theorem relabel_shell (s : Shell) (p : Fin 6) (x : Shell) : relabel s p (sx x)=sx (s+x) := by
  simp [relabel,sx,x.isLt]
theorem relabel_deep (s : Shell) (p : Fin 6) (x : Deep) : relabel s p (dx x)=dx (perm p x) := by
  simp [relabel,dx,show ¬10+x.val<10 by omega]
theorem relabel_bij : ∀ s : Shell,∀ p : Fin 6,Function.Bijective (relabel s p) := by native_decide

def maskOf (f : Deep→Bool) : Mask :=
  ⟨(if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0),by split <;> split <;> split <;> decide⟩
theorem represents : ∀ f : Deep→Bool,∀ j : Deep,bit (maskOf f) j=f j := by decide +kernel

def mixed (D : PhysicalDiagram d mark r) (u : Vertex→Fin n) (i : Shell) : Mask :=
  maskOf (fun j => decide (Edge u D.labels.1 (sx i) (dx j)))

def readWord (D : PhysicalDiagram d mark r) (u : Vertex→Fin n) : Word := List.ofFn (mixed D u)
theorem word_length (u : Vertex→Fin n) : (readWord D u).length=10 := by simp [readWord]
theorem read_mixed (u : Vertex→Fin n) (i : Shell) (j : Deep) :
    bit (tag (readWord D u) i) j=true ↔ Edge u D.labels.1 (sx i) (dx j) := by
  have read : tag (readWord D u) i=mixed D u i := by
    unfold tag readWord
    rw [List.getElem?_ofFn]
    simp [i.isLt]
  rw [read,mixed,represents]
  exact decide_eq_true_iff

def innerType (C : Core D Q) := decide (({C.a,C.b,C.c}:Finset (Fin n))∈onBlock D.labels.1 Q)
def address (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10)
    (s : Shell) (p : Fin 6) := label C P hk ∘ relabel s p
structure Frame (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) where
  shift : Shell
  order : Fin 6
  edges : let u := address C P hk shift order
    ∀ x y,edge (innerType C) (readWord D u) x y=true ↔ Edge u D.labels.1 x y

theorem original_frame (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10)
    (C : Core D Q) (drawing : Drawing C P hk) : Nonempty (Frame C P hk) := by
  obtain ⟨s,sh⟩ := shell_frame P hk C drawing
  obtain ⟨p,de⟩ := deep_frame P C
  let u := address C P hk s p
  have vs (j : Shell) : u (sx j)=boundary P hk (s+j) := by simp [u,address,relabel_shell,shell_label]
  have vd (j : Deep) : u (dx j)=sites C (perm p j) := by simp [u,address,relabel_deep,deep_label]
  have kinds : ∀ x : Vertex,(∃ i : Shell,sx i=x) ∨ ∃ j : Deep,dx j=x := by decide +kernel
  have rows (x y : Vertex) : edge (innerType C) (readWord D u) x y=true ↔ Edge u D.labels.1 x y := by
    rcases kinds x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases kinds y with ⟨j,rfl⟩|⟨j,rfl⟩
    · have raw : edge (innerType C) (readWord D u) (sx i) (sx j)=ss (innerType C) i j := by
        simp [edge,sx,i.isLt,j.isLt]
      rw [raw];change _ ↔ u (sx j)∈neighbors D.labels.1 (u (sx i))
      rw [vs,vs];exact sh i j
    · simpa [edge,sx,dx,i.isLt,show ¬10+j.val<10 by omega] using read_mixed (D:=D) u i j
    · have both : Edge u D.labels.1 (sx j) (dx i) ↔ Edge u D.labels.1 (dx i) (sx j) := ⟨neighbor_symm,neighbor_symm⟩
      simpa [edge,sx,dx,j.isLt,show ¬10+i.val<10 by omega] using ((read_mixed (D:=D) u j i).trans both)
    · have raw : edge (innerType C) (readWord D u) (dx i) (dx j)=dd (innerType C) i j := by
        simp [edge,dx,show ¬10+i.val<10 by omega,show ¬10+j.val<10 by omega]
      rw [raw];change _ ↔ u (dx j)∈neighbors D.labels.1 (u (dx i))
      rw [vd,vd];exact de i j
  exact ⟨⟨s,p,rows⟩⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
