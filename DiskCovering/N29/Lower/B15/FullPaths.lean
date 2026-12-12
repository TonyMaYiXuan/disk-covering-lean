module

public import DiskCovering.N29.Lower.B15.FullTenRows
meta import DiskCovering.N29.Lower.B15.FullTenRows

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open scoped Classical BigOperators Fin.NatCast
variable {m : ℕ} [NeZero m]

def step (x e : Fin m) : Option (Fin m) := if x=e then some (e+1) else if x=e+1 then some e else none
def travel (x : Fin m) : List (Fin m)→Option (Fin m)
  | [] => some x
  | e::l => (step x e).bind (fun y => travel y l)
def point (x : Fin m) (b : Bool) (n : ℕ) := if b then x-(n:Fin m) else x+(n:Fin m)
def edge (x : Fin m) (b : Bool) (n : ℕ) := if b then x-(n:Fin m)-1 else x+(n:Fin m)
def walk (x : Fin m) (b : Bool) (n : ℕ) := (List.range n).map (edge x b)
def bits (u v j : Fin m) := (if u=j then 1 else 0)+(if v=j then 1 else 0 : ℕ)
def incidence (s : Finset (Fin m)) (j : Fin m) := (s.filter (fun e => j=e ∨ j=e+1)).card
def witness (s : Finset (Fin m)) (u v : Fin m) (b : Bool) :=
  let l := walk u b s.card
  decide (travel u l=some v ∧ ∀ j,l.count j=if j∈s then 1 else 0)
def localCheck (m : ℕ) [NeZero m] := ∀ (s : Finset (Fin m)) (u v : Fin m),
  (∀ j,(bits u v j+incidence s j)%2=0) → witness s u v false=true ∨ witness s u v true=true
instance (m : ℕ) [NeZero m] : Decidable (localCheck m) := by unfold localCheck;infer_instance
set_option maxHeartbeats 0 in
theorem small_rings : localCheck 10 ∧ localCheck 11 ∧ localCheck 12 := by native_decide

theorem local_paths (size : m=10 ∨ m=11 ∨ m=12) (s : Finset (Fin m)) (u v : Fin m)
    (hyp : ∀ j,(bits u v j+incidence s j)%2=0) :
    ∃ l : List (Fin m),travel u l=some v ∧ ∀ e,l.count e=if e∈s then 1 else 0 := by
  have tested : localCheck m := by
    rcases size with h|h|h
    · subst m;exact small_rings.1
    · subst m;exact small_rings.2.1
    · subst m;exact small_rings.2.2
  rcases tested s u v hyp with yes|yes
  · exact ⟨_,of_decide_eq_true yes⟩
  · exact ⟨_,of_decide_eq_true yes⟩

def fiber (T : Frame m) (i : O) := Finset.univ.filter (fun e => T.port e=i)
structure Local (T : Frame m) where
  tokens : O→List (Fin m)
  path : ∀ i,travel (T.side (i-1)) (tokens i)=some (T.side i)
  paid : ∀ i e,(tokens i).count e=if T.port e=i then 1 else 0

theorem «local» (size : m=10 ∨ m=11 ∨ m=12) (T : Frame m) (even : Balanced T) : Nonempty (Local T) := by
  have make (i : O) : ∃ l : List (Fin m),travel (T.side (i-1)) l=some (T.side i) ∧
      ∀ e,l.count e=if e∈fiber T i then 1 else 0 := by
    apply local_paths size
    intro j
    have eq : (({i-1,i}:Finset O).filter (fun a => T.side a=j)).card=bits (T.side (i-1)) (T.side i) j := by
      have ne := (by decide : ∀ i : O,i-1≠i) i
      by_cases h : T.side (i-1)=j <;> by_cases g : T.side i=j <;>
        simp [bits,Finset.filter_insert,Finset.filter_singleton,h,g,ne]
    have inner : ((fiber T i).filter (fun e => j=e ∨ j=e+1))=
        Finset.univ.filter (fun e => T.port e=i ∧ (j=e ∨ j=e+1)) := by ext e;simp [fiber]
    simpa only [incidence,inner,eq] using even j i
  choose words step counts using make
  exact ⟨⟨words,step,fun i e => by simpa [fiber] using counts i e⟩⟩

theorem travel_append (x : Fin m) (l r : List (Fin m)) :
    travel x (l++r)=(travel x l).bind (fun y => travel y r) := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append,travel]
    cases h : step x a with
    | none => rfl
    | some y => exact ih y

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
