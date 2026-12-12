module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod

@[expose] public section

namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout
open DiskCovering.Geometry.Basic (length)
open Rings.RingRows Rings.RingMesh Rings.RingArea
abbrev Triangle := Fin 13 × Fin 13 × Fin 13
abbrev Wire := Nat × Nat

def triangleRow (t : Triangle) : Row 11 := .core t.1 t.2.1 t.2.2
def triangleSet (t : Triangle) : Finset (Fin 13) := {t.1,t.2.1,t.2.2}

/-- In a two-step jump the first elementary slot belongs to the ear;
the next slot belongs to the face across its chord. -/
def outer (w : Code 11) (i : Fin 11) : List (Row 11) :=
  (List.range (widthAt w i)).flatMap fun a=>
    match w.ear with
    | some (j,t) => if i=j ∧ a=t.val then [.ear j t,.outer i a] else [.outer i a]
    | none => [.outer i a]

def select (w : Code 11) (fs : List Triangle) : List (Row 11) :=
  ((List.finRange 11).map Row.rim ++ (List.finRange 11).flatMap (outer w)) ++ fs.map triangleRow

def atRow (w : Code 11) (fs : List Triangle) (i : Fin 41) : Row 11 :=
  (select w fs).getD i.val (.rim 0)
def cells (w : Code 11) (fs : List Triangle) (i : Fin 41) := (atRow w fs i).corners w
def valid (ts : Finset (Finset (Fin 13))) (w : Code 11) (fs : List Triangle) :=
  decide ((select w fs).length=41) && (List.finRange 41).all (fun i=>(atRow w fs i).good w ts)

theorem outer_good (ts : Finset (Finset (Fin 13))) (w : Code 11) (j : Fin 11)
    {r : Row 11} (hr : r∈outer w j) : r.good w ts=true := by
  obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp hr
  have bound:=List.mem_range.mp ha
  cases he:w.ear with
  | none =>
    simp only [he,List.mem_singleton] at hm
    subst r
    exact decide_eq_true bound
  | some mark =>
    obtain ⟨v,b⟩:=mark
    simp only [he] at hm
    split at hm
    next h =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl
      · exact decide_eq_true he
      · exact decide_eq_true bound
    next h =>
      simp only [List.mem_singleton] at hm
      subst r
      exact decide_eq_true bound

theorem always_good {ts : Finset (Finset (Fin 13))} (w : Code 11) (fs : List Triangle)
    (reads : ∀t∈fs,triangleSet t∈ts) (i : Fin 41) : (atRow w fs i).good w ts=true := by
  have allGood (a : Row 11) (ha:a∈select w fs) : a.good w ts=true := by
    simp only [select,List.mem_append,List.mem_map,List.mem_flatMap] at ha
    rcases ha with (⟨_,_,rfl⟩|⟨j,_,m⟩)|⟨t,mem,rfl⟩
    · rfl
    · exact outer_good ts w j m
    · exact decide_eq_true (reads t mem)
  by_cases h:i.val<(select w fs).length
  · simp only [atRow,List.getD_eq_getElem _ _ h]
    exact allGood _ (List.getElem_mem h)
  · simp only [atRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none];rfl

def rods (w : Code 11) (fs : List Triangle) : List Wire :=
  ((List.finRange 17).flatMap fun i=>[(i.val,17+i.val),(i.val,17+(i+1).val)]) ++
  (List.finRange 41).flatMap (fun j=>(List.finRange 3).map fun t=>(47+j.val,17+(cells w fs j t).val))

def state (w : Code 11) (fs : List Triangle) (unit : Nat) (weights : Array Nat)
    (diagUnit : Nat) (diag : Array Int) : Packet := ⟨cells w fs,unit,weights,diagUnit,diag⟩

noncomputable section
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
theorem original {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30) (one : ears M.diagram=1)
    (p : Motion 11) (inside : Fin 13→Fin M.diagram.m) (ts : Finset (Finset (Fin 13)))
    (core : ts.image (Finset.image inside)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram))
    (shell : ∀j : Fin 11,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code 11) (mesh : Mesh M P hk hb p w) (fs : List Triangle) (actual : valid ts w fs=true)
    (unit : Nat) (weights : Array Nat) (diagUnit : Nat) (diag : Array Int)
    (paid : DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod.check (state w fs unit weights diagUnit diag) Ears.EarPartition.target=true) : False := by
  exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod.physical M P hk hb p inside hm one ts core shell w mesh _ paid (atRow w fs)
    (fun i=>List.all_eq_true.mp (Bool.and_eq_true_iff.mp actual).2 i (by simp)) (fun _ _=>rfl)
end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout
