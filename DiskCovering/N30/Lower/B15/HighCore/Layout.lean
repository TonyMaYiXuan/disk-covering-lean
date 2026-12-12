module

public import DiskCovering.N30.Lower.B15.HighCore.ShellGraph

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore.Layout
open HighDeep.NeighborWord Fin.NatCast
open scoped BigOperators

def keep (m : Mode) (tip : Fin 11) (i : Fin m.n) : Fin 11 :=
  (↑(if m=.ear ∧ tip.val ≤ i.val then i.val+1 else i.val):Fin 11)
def omitted (m : Mode) (tip : Fin 11) : Finset (Fin 11) := if m=.ear then {tip} else ∅
def graph (m : Mode) (tip : Fin 11) := if m=.ear then insert (chord tip) perimeter else perimeter
def ss (m : Mode) (tip i j : Fin 11) := decide ({i,j}∈graph m tip)
def count (m : Mode) (tip i j : Fin 11) := (Finset.univ.filter (fun k=>ss m tip i k && ss m tip j k)).card
def ports (m : Mode) (tip i : Fin 11) := Finset.univ.filter (fun j=>ss m tip i j=true)
def endCount (i j : Fin 11) : ℕ := if {i,j}∈perimeter then 1 else 2
def prev (m : Mode) (i : Fin m.n) := (finRotate m.n).symm i
def next (m : Mode) (i : Fin m.n) := finRotate m.n i

theorem enumeration : ∀ (m : Mode) (tip : Fin 11), Function.Injective (keep m tip) ∧
    Finset.univ.image (keep m tip)=Finset.univ\omitted m tip := by
  intro m;cases m <;> decide +kernel

theorem neighbors : ∀ (m : Mode) (tip : Fin 11) (i : Fin m.n),
    let a:=keep m tip i
    let p:=keep m tip (prev m i)
    let b:=keep m tip (next m i)
    p≠b ∧ ss m tip a b=true ∧ count m tip a b+1=endCount a b ∧
    ports m tip a\omitted m tip={p,b} := by
  intro m;cases m <;> decide +kernel

theorem tip_ports : ∀ tip j : Fin 11,ss .ear tip tip j=true → count .ear tip tip j=endCount tip j := by
  decide +kernel

theorem no_tip_mask : ∀ a : Mask,¬(bit a 0=true ∧ bit a 2=true) →
    (∀ d,bit a d=true → neighborsIn .ear a d=2) → ∀ d,bit a d=false := by decide +kernel

theorem original_shells : ∀ (m : Mode) (tip a b : Fin 11),
    (ss m tip a b=true) ↔ (a.val+1)%11=b.val ∨ (b.val+1)%11=a.val ∨
      m=.ear ∧ a.val≠tip.val ∧ b.val≠tip.val ∧ ring m (compress tip a.val) (compress tip b.val) := by
  intro m;cases m <;> decide +kernel

theorem recover : ∀ (m : Mode) (tip a : Fin 11), (m=.ear → a≠tip) →
    keep m tip (↑(if m=.ear then compress tip a.val else a.val):Fin m.n)=a := by
  intro m;cases m <;> decide +kernel

section
open scoped Classical
variable (m : Mode) (tip : Fin 11) (p : Fin 11→Prop) [DecidablePred p]

private theorem drop_filter (z : m=.ear → ¬p tip) (A : Finset (Fin 11)) :
    A.filter p=(A\omitted m tip).filter p := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨ha,hp⟩
    refine ⟨⟨ha,?_⟩,hp⟩
    by_cases e : m=.ear
    · simp only [omitted,e,ite_eq_left,Finset.mem_singleton]
      exact fun same=>z e (same ▸ hp)
    · simp [omitted,e]
  · exact fun h=>⟨h.1.1,h.2⟩

theorem reduce_count (z : m=.ear → ¬p tip) :
    (Finset.univ.filter p).card=(Finset.univ.filter (fun i=>p (keep m tip i))).card := by
  rw [drop_filter m tip p z,←(enumeration m tip).2,Finset.filter_image]
  exact Finset.card_image_of_injective _ (enumeration m tip).1

theorem sum_ports (z : m=.ear → ¬p tip) (i : Fin m.n) :
    (Finset.univ.filter (fun x=>ss m tip (keep m tip i) x=true ∧ p x)).card=
      (if p (keep m tip (prev m i)) then 1 else 0)+(if p (keep m tip (next m i)) then 1 else 0) := by
  let A:=ports m tip (keep m tip i)
  have eq : Finset.univ.filter (fun x=>ss m tip (keep m tip i) x=true ∧ p x)=A.filter p:=by ext;simp [A,ports,and_comm]
  rw [eq,drop_filter m tip p z,(neighbors m tip i).2.2.2,Finset.card_filter,Finset.sum_pair (neighbors m tip i).1]

end
end DiskCovering.N30.Lower.B15.HighCore.Layout
