module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream
open Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart

variable {k : ℕ} [NeZero k]
def run (fs : Cells) (F : List Leaves.K9.LeafNineTariff.Triangle) (b j : ℚ) (bank : Array Role) :
    List (List Nat)→List (Nat×Anchor)→Bool
  | [],[]=>true
  | v::vs,(a,d)::ds=>(decide (Fits k v F fs) && bank[a]?.any (fun r=>accept k v F b j r d)) &&
      run fs F b j bank vs ds
  | _,_=>false

theorem brings (fs : Cells) (F : List Leaves.K9.LeafNineTariff.Triangle) (b j : ℚ) (bank : Array Role)
    {words : List (List Nat)} {entries : List (Nat×Anchor)}
    (ok : run (k:=k) fs F b j bank words entries=true) {w : List Nat} (member : w∈words) :
    Fits k w F fs ∧ ∃r d,accept k w F b j r d=true:=by
  induction words generalizing entries with
  | nil=>simp at member
  | cons head tail ih=>
    cases entries with
    | nil=>simp [run] at ok
    | cons entry rest=>
      obtain ⟨i,d⟩:=entry
      obtain ⟨one,more⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp member with e|after
      · subst w
        obtain ⟨geom,pay⟩:=Bool.and_eq_true_iff.mp one
        refine ⟨of_decide_eq_true geom,?_⟩
        rcases use:bank[i]? with _|r
        · simp [use] at pay
        · exact ⟨r,d,by simpa [use] using pay⟩
      · exact ih more after

end DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream
