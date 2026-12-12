module

public import DiskCovering.N29.Lower.B17.Central.AnnularLocal
public import DiskCovering.N29.Lower.B17.Central.AnnularTourData
meta import DiskCovering.N29.Lower.B17.Central.AnnularLocal
meta import DiskCovering.N29.Lower.B17.Central.AnnularTourData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Fin.NatCast
noncomputable section

def step (x e : ShellSlot) : Option ShellSlot :=
  if x=e then some (e+1) else if x=e+1 then some e else none

def travel (x : ShellSlot) : List ShellSlot→Option ShellSlot
  | []=>some x
  | e::l=>(step x e).bind (fun y=>travel y l)

def forward (u : ShellSlot) (n : Nat) := (List.range n).map fun j=>u+(j:ShellSlot)
def backward (u : ShellSlot) (n : Nat) := (List.range n).map fun j=>u-1-(j:ShellSlot)
def fits (S : Finset ShellSlot) (u v : ShellSlot) (l : List ShellSlot) : Prop :=
  travel u l=some v ∧ ∀ e,l.count e=(if e∈S then 1 else 0)
instance (S : Finset ShellSlot) (u v) (l) : Decidable (fits S u v l) := by unfold fits;infer_instance

def chosen (S : Finset ShellSlot) (u v : ShellSlot) :=
  let mask:=∑ j∈S,2^j.val
  if positivePaths.contains (100*mask+10*u.val+v.val) then forward u S.card else backward u S.card

private def good (S : Finset ShellSlot) (u v : ShellSlot) : Prop :=
  (∀ x,degree S x+bits u v x=0 ∨ degree S x+bits u v x=2) →
    fits S u v (chosen S u v)
private instance (S : Finset ShellSlot) (u v : ShellSlot) : Decidable (good S u v) := by unfold good;infer_instance
private theorem paths : ∀ S : Finset ShellSlot,∀ u v : ShellSlot,good S u v := by native_decide

structure LocalReplay (S : Finset Slot) (F : Frame) where
  word : Slot→List ShellSlot
  path : ∀ i,travel (side S F (i-1)) (word i)=some (side S F i)
  count : ∀ i j,(word i).count j=(if F.port j=i then 1 else 0)

theorem local_replay (S : Finset Slot) (F : Frame) (bal : Balanced S F) : Nonempty (LocalReplay S F) := by
  have loc (i : Slot) : ∃ l,fits (fiber F i) (side S F (i-1)) (side S F i) l := by
    exact ⟨_,paths (fiber F i) (side S F (i-1)) (side S F i) (bal i)⟩
  choose w hw using loc
  exact ⟨⟨w,fun i=>(hw i).1,fun i j=>by simpa [fiber] using (hw i).2 j⟩⟩

theorem travel_append (x : ShellSlot) (a b : List ShellSlot) :
    travel x (a++b)=(travel x a).bind (fun y=>travel y b) := by
  induction a generalizing x with
  | nil=>rfl
  | cons e t ih=>cases h : step x e <;> simp [travel,h,ih]

def chain (w : Slot→List ShellSlot) : Nat→List ShellSlot
  | 0=>[]
  | n+1=>chain w n++w ((n:Slot)+1)

theorem partial_end {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (n : Nat) :
    travel (side S F 0) (chain T.word n)=some (side S F (n:Slot)) := by
  induction n with
  | zero=>simp [chain,travel]
  | succ n ih=>
    rw [chain,travel_append,ih]
    have h : (n:Slot)+1-1=(n:Slot):=by abel
    simpa only [h,Option.bind_some,Nat.cast_succ] using T.path ((n:Slot)+1)

private theorem counts (w : Slot→List ShellSlot) (n : Nat) (j : ShellSlot) :
    (chain w n).count j=∑ i∈Finset.range n,(w ((i:Slot)+1)).count j := by
  induction n with
  | zero=>simp [chain]
  | succ n ih=>rw [chain,List.count_append,ih,Finset.sum_range_succ]

theorem inventory {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (e : ShellSlot) :
    (chain T.word 17).count e=1 := by
  rw [counts,←Fin.sum_univ_eq_sum_range (fun i : Nat=>(T.word ((i:Slot)+1)).count e) 17]
  have each (i : Slot) : (i.val:Slot)=i:=Fin.ext (by simp)
  simp only [each,T.count]
  calc
    _ = ∑ i : Slot,if F.port e=i then 1 else 0 :=
      Equiv.sum_comp (Equiv.addRight (1:Slot)) (fun i=>if F.port e=i then (1:Nat) else 0)
    _ = _ := by simp

def walks : Nat→ShellSlot→Finset ShellSlot→List (List ShellSlot)
  | 0,_,_=>[[]]
  | n+1,x,c=>(List.finRange 10).flatMap fun e=>
      if e∉c then [] else match step x e with
        | none=>[]
        | some y=>(walks n y (c.erase e)).map (e::·)

theorem complete {u v : ShellSlot} (l : List ShellSlot) (c : Finset ShellSlot)
    (h : travel u l=some v) (cap : ∀ i, l.count i ≤ (if i∈c then 1 else 0)) : l∈walks l.length u c := by
  induction l generalizing u c with
  | nil=>simp [walks]
  | cons e t ih=>
    have pos : e∈c:=by by_contra nh;have p:=cap e;simp [nh] at p
    have rest (i : ShellSlot) : t.count i ≤ (if i∈c.erase e then 1 else 0) := by
      have p:=cap i;by_cases ie : i=e
      · subst i;simp [pos] at p ⊢;omega
      · simpa [List.count_cons,ie,Ne.symm ie] using p
    cases s : step u e with
    | none=>simp [travel,s] at h
    | some y=>
      have got : travel y t=some v:=by simpa [travel,s] using h
      simp only [List.length_cons,walks,List.mem_flatMap]
      refine ⟨e,List.mem_finRange _,?_⟩
      simp only [ite_eq_right (not_not.mpr pos),s,List.mem_map]
      exact ⟨t,ih _ got rest,rfl⟩

private theorem both : ∀ u : ShellSlot,∀ l∈walks 10 u Finset.univ,l=forward u 10 ∨ l=backward u 10 := by native_decide

private theorem counted (l : List ShellSlot) : (∑ j : ShellSlot,l.count j)=l.length := by
  induction l with
  | nil=>simp
  | cons a l ih=>simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq,add_comm]

/-- Each actual seam is traversed once on the same shell circle.
The only remaining global order choice is its reflection. -/
theorem tour (S : Finset Slot) (F : Frame) (h : Balanced S F) :
    ∃ T : LocalReplay S F,chain T.word 17=forward (side S F 0) 10 ∨ chain T.word 17=backward (side S F 0) 10 := by
  obtain ⟨T⟩:=local_replay S F h
  let l:=chain T.word 17
  have size : l.length=10:=by rw [←counted];simp [l,inventory]
  have cap (j : ShellSlot) : l.count j ≤ (if j∈(Finset.univ:Finset ShellSlot) then 1 else 0):=by simp [l,inventory]
  have choose:=complete l Finset.univ (partial_end T 17) cap
  rw [size] at choose
  exact ⟨T,both _ _ choose⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
