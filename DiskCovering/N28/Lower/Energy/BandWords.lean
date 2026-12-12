module

public import DiskCovering.Exact.Certificate.CompactData
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.BandWords

def words (digits : List Nat) : Nat → Nat → List (List Nat)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => digits.flatMap fun a =>
    if a≤s then (words digits n (s-a)).map (a::·) else []

theorem complete (digits w : List Nat) (h : ∀ i ∈ w,i ∈ digits) :
    w ∈ words digits w.length w.sum := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    have htail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have ha := h a List.mem_cons_self
    simp only [List.length_cons,List.sum_cons,words,List.mem_flatMap]
    refine ⟨a,ha,?_⟩
    rw [ite_eq_left (show a≤a+w.sum by omega),Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨w,htail,rfl⟩

structure Move where
  flip : Bool
  turn : Nat
  deriving Inhabited

def Move.word (r : Move) (w : List Nat) : List Nat :=
  let x := if r.flip then w.reverse else w
  x.drop r.turn ++ x.take r.turn

def moves (p : Exact.Certificate.CompactData.Payload) : List Move :=
  (Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList (fun cursor => do
    let (flip, cursor) ← Exact.Certificate.CompactData.readNat cursor
    let (turn, cursor) ← Exact.Certificate.CompactData.readNat cursor
    if flip ≤ 1 then some (⟨flip = 1, turn⟩, cursor) else none))).getD []

def ascii (s : String) : Nat := s.toList.foldl (fun n c => 256*n+c.toNat) 0
def appendDigits (s : String) (w : List Nat) : Nat := w.foldl (fun n d => 256*n+48+d) (ascii s)
def positions (g : List Nat) : List Nat := (g.scanl (·+·) 0).take g.length
def markedKey (g : List Nat) : Nat := ascii (String.intercalate "," ((positions g).map toString))

theorem select {domain : List (List Nat)} {rs : List Move} {allows : List Nat → Bool}
    (sizes : domain.length=rs.length)
    (all : (domain.zip rs).all (fun p => p.2.turn < p.1.length && allows (p.2.word p.1))=true)
    {w : List Nat} (hw : w ∈ domain) :
    ∃ r : Move, r.turn < w.length ∧ allows (r.word w) = true := by
  induction domain generalizing rs with
  | nil => simp at hw
  | cons a as ih =>
    cases rs with
    | nil => simp at sizes
    | cons r tail =>
      have h : (r.turn<a.length && allows (r.word a))=true ∧
          (as.zip tail).all (fun p => p.2.turn<p.1.length && allows (p.2.word p.1))=true := by
        simpa only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true_iff] using all
      rcases List.mem_cons.mp hw with e|e
      · subst w
        have hr := Bool.and_eq_true_iff.mp h.1
        exact ⟨r,of_decide_eq_true hr.1,hr.2⟩
      · exact ih (by simpa using sizes) h.2 e

end DiskCovering.N28.Lower.Energy.Area.BandWords
