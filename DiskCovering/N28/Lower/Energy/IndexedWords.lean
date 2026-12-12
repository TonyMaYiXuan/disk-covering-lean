module

public import DiskCovering.N28.Lower.Energy.BandWords

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.IndexedWords
open DiskCovering.N28.Lower.Energy.Area.BandWords

def digits : List Nat := [0,1,2,3]

/-- A word index carries exactly one orientation, one price-bank bit, and one array offset. -/
def orient (j : Nat) : Move := ⟨j/12%2=1,j%12⟩

def indexOK {α : Type} [DecidableEq α] (act : Move → List Nat → List Nat) (code : List Nat → α) (entries residual : Array α) (w : List Nat) (j : Nat) : Bool :=
  let key := code (act (orient j) w)
  decide ((orient j).turn<w.length ∧
    (if j/24%2=0 then entries else residual)[j/48]? = some key)

def testBy {α : Type} [DecidableEq α] (act : Move → List Nat → List Nat) (code : List Nat → α) (entries residual : Array α) (ws : List (List Nat)) (qs : List Nat) : Bool :=
  ws.length=qs.length && (ws.zip qs).all (fun p => indexOK act code entries residual p.1 p.2)

theorem routeBy {α : Type} [DecidableEq α] {act : Move → List Nat → List Nat} {code : List Nat → α} {xs rs : List α} {ws : List (List Nat)} {qs : List Nat}
    {w : List Nat} (hw : w ∈ ws) (ht : testBy act code xs.toArray rs.toArray ws qs=true) :
    ∃ a : Move,a.turn<w.length ∧
      (code (act a w) ∈ xs ∨ code (act a w) ∈ rs) := by
  have h := Bool.and_eq_true_iff.mp ht
  have hlen : ws.length=qs.length := of_decide_eq_true h.1
  have hall := h.2
  clear h ht
  induction ws generalizing qs with
  | nil => simp at hw
  | cons v vs ih =>
    cases qs with
    | nil => simp at hlen
    | cons j tail =>
      have valid : indexOK act code xs.toArray rs.toArray v j=true ∧
          (vs.zip tail).all (fun p => indexOK act code xs.toArray rs.toArray p.1 p.2)=true := by
        simpa only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true_iff] using hall
      rcases List.mem_cons.mp hw with e|e
      · subst v
        have hv : (orient j).turn<w.length ∧
            (if j/24%2=0 then xs.toArray else rs.toArray)[j/48]? =
              some (code (act (orient j) w)) := of_decide_eq_true valid.1
        refine ⟨orient j,hv.1,?_⟩
        have hm := hv.2
        split at hm
        · exact Or.inl (List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using hm))
        · exact Or.inr (List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using hm))
      · exact ih e (by simpa using hlen) valid.2

abbrev test {α : Type} [DecidableEq α] (code : List Nat → α) (entries residual : Array α)
    (ws : List (List Nat)) (qs : List Nat) := testBy BandWords.Move.word code entries residual ws qs

theorem route {α : Type} [DecidableEq α] {code : List Nat → α} {xs rs : List α}
    {ws : List (List Nat)} {qs : List Nat} {w : List Nat} (hw : w ∈ ws)
    (ht : test code xs.toArray rs.toArray ws qs=true) :
    ∃ a : Move,a.turn<w.length ∧ (code (a.word w) ∈ xs ∨ code (a.word w) ∈ rs) :=
  routeBy hw ht

end DiskCovering.N28.Lower.Energy.Area.IndexedWords
