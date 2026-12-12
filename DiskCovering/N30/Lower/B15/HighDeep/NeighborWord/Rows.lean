module

public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Enumeration
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
open Fin.NatCast

abbrev Label := Mode×List Mask×Fin 11
structure Receipt where
  m : Mode
  w : List Mask
  tip : Fin 11
  seed : Fin 16
  turn : Fin 22
  rename : ℕ

def Receipt.label (r : Receipt) : Label := (r.m,r.w,r.tip)

def packet (m : Mode) (tip : Fin 11) (s : Fin 16) (j : Fin 22) (c : ℕ) (text : String) : Receipt :=
  let data:=(Exact.Certificate.CompactStream.decode m.n text).getD #[]
  ⟨m,data.toList.map (fun z=>(z.toNat:Mask)),tip,s,j,c⟩

def correct (r : Receipt) : Bool :=
  decide (Function.Injective (DiskCovering.N30.Lower.B15.HighDeep.Seeds.perm r.rename)) &&
  (DiskCovering.N30.Lower.B15.HighDeep.Seeds.boundFaces r.seed r.turn).all (fun f=>f.all (fun a=>f.all (fun b=>
    decide (a=b) || adjacent r.m (readAt r.m r.w) r.tip (DiskCovering.N30.Lower.B15.HighDeep.Seeds.perm r.rename) a b)))

def tipIndex (m : Mode) (t : Fin 11) : Fin 11 := if m=.ear then t else 0

theorem tip_eq (m : Mode) (w : Word m) (tip : Fin 11) (p : Fin 4→Fin 4) (a b : ℕ) :
    adjacent m w (tipIndex m tip) p a b=adjacent m w tip p a b := by
  cases m <;> simp [tipIndex,adjacent]

theorem checked {r : Receipt} (h : correct r=true) :
    Function.Injective (DiskCovering.N30.Lower.B15.HighDeep.Seeds.perm r.rename) ∧ ∀ f∈DiskCovering.N30.Lower.B15.HighDeep.Seeds.boundFaces r.seed r.turn,
      ∀ a∈f,∀ b∈f,a≠b → adjacent r.m (readAt r.m r.w) r.tip (DiskCovering.N30.Lower.B15.HighDeep.Seeds.perm r.rename) a b=true := by
  obtain ⟨inj,faces⟩:=Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true inj,?_⟩
  intro f hf a ha b hb ab
  have row:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp faces f hf) a ha) b hb
  simpa [ab] using row

end DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
