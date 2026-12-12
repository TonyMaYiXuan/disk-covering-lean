module

public import DiskCovering.N29.Lower.B17.K10.WordCycles

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.ChordWalk

def legal (G : Rods) (u h k : Nat) :=
  if k=2 then decide (h=1) else (decide (k=4 ∨ k=6 ∨ k=8) && admissible h k) &&
    decide ((u+h)%17∈reach G (u%17) k)
def walk (G : Rods) : List (Nat×Nat) → Nat → Bool
  | [],_=>true
  | (d,k)::xs,u=>legal G u d k && walk G xs (u+d)

def test (w : Central.Classification.SeventeenCentral.SourceRods.Word) (id : Nat) :=
  let a:=(id/2)%17
  match B17Unit22.ChordData.seeds[id/34]? with
  | none=>false
  | some r=>
    let xs:=if id%2=0 then r else r.reverse
    auditSeed xs && walk (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) xs a

attribute [local irreducible] cache in
private theorem legal_move (G : Rods) {u h k : Nat} (pass : legal G u h k=true) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move.valid (cache G) ⟨Fin.ofNat 17 u,h,k⟩=true := by
  by_cases two:k=2
  · simpa [legal,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move.valid,two] using pass
  unfold legal at pass
  rw [ite_eq_right two] at pass
  obtain ⟨first,path⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨kind,adm⟩:=Bool.and_eq_true_iff.mp first
  have target : (u+h)%17∈reach G (u%17) k:=of_decide_eq_true path
  have eq:(u%17+h)%17=(u+h)%17:=Nat.mod_add_mod _ _ _
  have move : (⟨Fin.ofNat 17 u,h,k⟩:Move).stop=(u+h)%17:=eq
  unfold DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move.valid
  rw [ite_eq_right two,move]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨adm,?_⟩
  apply decide_eq_true
  have bound:u%17<17:=Nat.mod_lt _ (by decide)
  have row : (cache G).getD (u%17) #[] =
      #[reach G (u%17) 4,reach G (u%17) 6,reach G (u%17) 8] := by
    rw [cache,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left bound,Option.getD_some]
    rfl
  change (u+h)%17∈((cache G).getD (u%17) #[]).getD (k/2-2) ∅
  rw [row]
  rcases of_decide_eq_true kind with rfl | rfl | rfl <;> exact target

attribute [local irreducible] cache legal in
private theorem walks (G : Rods) (xs : List (Nat×Nat)) (start : Nat) (h : walk G xs start=true) :
    fits (cache G) xs start=true:=by
  induction xs generalizing start with
  | nil=>rfl
  | cons hd xs ih=>
    obtain ⟨d,k⟩:=hd
    obtain ⟨leg,rest⟩:=Bool.and_eq_true_iff.mp h
    have one := legal_move G (u:=start) (h:=d) (k:=k) leg
    exact Bool.and_eq_true_iff.mpr ⟨one,ih (start+d) rest⟩

attribute [local irreducible] cache B17Unit22.ChordData.seeds in
theorem sound {w : Central.Classification.SeventeenCentral.SourceRods.Word} (id : Nat) (ok : test w id=true) : named w=true:=by
  obtain ⟨xs,atSeed⟩ : ∃ xs,B17Unit22.ChordData.seeds[id/34]?=some xs := by
    cases e:B17Unit22.ChordData.seeds[id/34]? with
    | none=>simp [test,e] at ok
    | some s=>exact ⟨s,rfl⟩
  let G:=Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
  let a : Fin 17 := Fin.ofNat 17 (id/2)
  let r:=if id%2=0 then xs else xs.reverse
  have val : a.val=(id/2)%17 := rfl
  have checked : (auditSeed r && walk G r a.val)=true := by
    simpa only [test,atSeed,r,G,val] using ok
  obtain ⟨signed,travel⟩:=Bool.and_eq_true_iff.mp checked
  have found : declared (cache G) r=true:=Bool.and_eq_true_iff.mpr
    ⟨signed,List.any_eq_true.mpr ⟨a,List.mem_finRange a,walks G r a.val travel⟩⟩
  have l : xs∈B17Unit22.ChordData.seeds.toList:=by simpa using Array.mem_of_getElem? atSeed
  apply List.any_eq_true.mpr
  refine ⟨xs,l,?_⟩
  by_cases forward:id%2=0
  · exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa [r,forward,G] using found))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (by simpa [r,forward,G] using found))

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed
