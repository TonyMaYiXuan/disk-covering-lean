module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRemaining
open DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas

variable {k : ℕ} [NeZero k]

/-- A hole is represented by the first index outside the finite price bank.
Every other entry has to pass the same original real-matrix verifier. -/
def live (n : Nat) : List (List Nat)→List (Nat×Anchor)→List (List Nat)
  | w::ws,(a,_)::ds=>if a=n then w::live n ws ds else live n ws ds
  | _,_=>[]

def run (fs : Cells) (F : List Leaves.K9.LeafNineTariff.Triangle) (b j : ℚ) (bank : Array Role) :
    List (List Nat)→List (Nat×Anchor)→Bool
  | [],[]=>true
  | v::vs,(a,d)::ds=>(if a=bank.size then true else
      decide (Fits k v F fs) && bank[a]?.any (fun r=>accept k v F b j r d)) && run fs F b j bank vs ds
  | _,_=>false

theorem brings (fs : Cells) (F : List Leaves.K9.LeafNineTariff.Triangle) (b j : ℚ) (bank : Array Role)
    {words : List (List Nat)} {entries : List (Nat×Anchor)}
    (ok : run (k:=k) fs F b j bank words entries=true) {w : List Nat} (member : w∈words) :
    w∈live bank.size words entries ∨ (Fits k w F fs ∧ ∃r d,accept k w F b j r d=true):=by
  induction words generalizing entries with
  | nil=>simp at member
  | cons head tail ih=>
    cases entries with
    | nil=>simp [run] at ok
    | cons entry rest=>
      obtain ⟨a,d⟩:=entry
      obtain ⟨one,more⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp member with eq|sub
      · subst w
        by_cases hole:a=bank.size
        · exact Or.inl (by simp [live,hole])
        · right
          rw [ite_eq_right hole] at one
          obtain ⟨g,yes⟩:=Bool.and_eq_true_iff.mp one
          refine ⟨of_decide_eq_true g,?_⟩
          cases addr:bank[a]? with
          | none=>simp [addr] at yes
          | some r=>exact ⟨r,d,by simpa [addr] using yes⟩
      · rcases ih more sub with h|q
        · left;by_cases hole:a=bank.size <;> simp [live,hole,h]
        · exact Or.inr q

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRemaining
