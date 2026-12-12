module

public import DiskCovering.N28.Lower.Minimality.Flat27.CoreWord
public import DiskCovering.N28.Lower.Minimality.DeepEdge

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Minimality.ThreeChain
open scoped BigOperators

abbrev Mask := Finset (Fin 9)
abbrev Gaps := Fin 9 → Fin 4
abbrev Pair := Mask × Mask

def set (P : Pair) (j : Fin 2) := if j=0 then P.1 else P.2
def missing (P : Pair) := (P.1∪P.2)ᶜ
def ports (P : Pair) := P.1∩P.2
def spoke (P : Pair) (i : Fin 9) := (Finset.univ.filter (fun j : Fin 2 => i∈set P j)).card
def rim (P : Pair) (i j : Fin 9) : Prop :=
  i≠j ∧ (step i j ∨ ∃ t∈missing P,step i t ∧ step t j)
instance (P : Pair) (i j : Fin 9) : Decidable (rim P i j) := by unfold rim; infer_instance

def close (P : Pair) (i : Fin 9) := Finset.univ.filter (rim P i)
def link (P : Pair) (j : Fin 2) (i : Fin 9) :=
  ((close P i)∩set P j).card + if i∈ports P then 1 else 0

def Shape (P : Pair) : Prop := 0∈ports P ∧ (ports P).card=2 ∧ (missing P).card≤1 ∧
  ∀ j : Fin 2,4≤(set P j).card ∧ (set P j).card≤6 ∧ ∀ i∈set P j,2≤link P j i
instance (P : Pair) : Decidable (Shape P) := by unfold Shape; infer_instance

def GapsOK (G : Gaps) : Prop := (∑ i,(G i).val)=16 ∧
  (Finset.univ.filter (fun i => (G i).val=0)).card≤1 ∧ (Finset.univ.filter (fun i => (G i).val=3)).card≤1
instance (G : Gaps) : Decidable (GapsOK G) := by unfold GapsOK; infer_instance

def Local (P : Pair) (G : Gaps) : Prop := ∀ i : Fin 9,
  5+(if 0<(G i).val then 1 else 0)≤(close P i).card+spoke P i+1+(G i).val
instance (P : Pair) (G : Gaps) : Decidable (Local P G) := by unfold Local; infer_instance

def word (P : Pair) (G : Gaps) : Word := List.ofFn (fun i : Fin 9 => 4*spoke P i+(G i).val)
def flip (b : Bool) (j : Fin 2) := if b then 1-j else j

def raw (P : Pair) (b : Bool) : Inner → Inner → Prop
  | .inl i,.inl j => rim P i j
  | .inl i,.inr j | .inr j,.inl i => i∈set P (flip b j)
  | .inr i,.inr j => i≠j

instance (P : Pair) (b : Bool) (u v : Inner) : Decidable (raw P b u v) := by
  rcases u with i|i <;> rcases v with j|j <;> unfold raw <;> infer_instance

def Readable (w : Word) (G : Gaps) : Prop :=
  (∀ i : Fin 9,width w i=(G i).val ∧ w.getD i.val 0<12) ∧
  (∀ k : Fin 10,0<k.val → prefixOK (w.take k.val)=true) ∧ finish w=true

instance (w : Word) (G : Gaps) : Decidable (Readable w G) := by unfold Readable; infer_instance

def Recovered (P : Pair) (G : Gaps) : Prop :=
  let w := word P G
  Readable w G ∧ ∃ b : Bool,∀ i j : Inner,raw P b i j → hasEdge w (innerNumber i) (innerNumber j)

def Complete : Prop := ∀ {P : Pair} {G : Gaps}, Shape P → GapsOK G → Local P G → Recovered P G

theorem recover (catalogue : Complete) {P : Pair} {G : Gaps} (p : Shape P) (g : GapsOK G) (bounds : Local P G) :
    Constraints (word P G) ∧ (∀ i,width (word P G) i=(G i).val) ∧ ∃ b : Bool,∀ i j : Inner,
      raw P b i j → hasEdge (word P G) (innerNumber i) (innerNumber j) := by
  obtain ⟨⟨digits,pre,endOK⟩,good⟩ := catalogue p g bounds
  have size : (word P G).length=9 := by simp [word]
  refine ⟨⟨size,?_,?_,endOK⟩,fun i => (digits i).1,good⟩
  · intro i
    have n := (digits ⟨i.val,by have := i.isLt; omega⟩).2
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some] using n
  · intro k hk positive
    exact pre ⟨k,by omega⟩ positive

end DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
