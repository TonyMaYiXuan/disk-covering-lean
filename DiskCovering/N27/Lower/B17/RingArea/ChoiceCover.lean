module

public import DiskCovering.N27.Lower.B17.RingArea.ActualChoices
meta import DiskCovering.N27.Lower.B17.RingArea.ActualChoices
public import DiskCovering.N27.Lower.B17.RingArea.SectorWords
meta import DiskCovering.N27.Lower.B17.RingArea.SectorWords

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Choice
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent

abbrev Demand := List (Nat×Nat)

def residual (j : Nat) (state : Finset Nat) (xs : Demand) : Option Demand :=
  if xs.all (fun u => decide (u.1=j → request u.2∈state)) then
    some (xs.filter (fun u => decide (u.1≠j)))
  else none

def states1 := pool 1
def states2 := pool 2
def states3 := pool 3
def states4 := pool 4
def states5 := pool 5

def states : Nat → Finset (Finset Nat)
  | 0 => ∅
  | 1 => states1
  | 2 => states2
  | 3 => states3
  | 4 => states4
  | 5 => states5
  | n+6 => pool (n+6)

private theorem states_actual (d : Nat) (hd : 0<d) : states d=pool d := by
  cases d with
  | zero => omega
  | succ d =>
    rcases d with _|d
    · rfl
    rcases d with _|d
    · rfl
    rcases d with _|d
    · rfl
    rcases d with _|d
    · rfl
    rcases d with _|d <;> rfl

def search (w : List Nat) : List Nat → List Demand → Bool
  | [],xs => decide ([]∈xs)
  | j::js,xs => decide ([]∈xs) ||
      (states (w.getD j 0)).checkAll (fun g => search w js (xs.filterMap (residual j g)))

def plain (w : List Nat) : Clause :=
  ⟨w,(extra w true).filter (fun u => !unitFan w u)⟩

def originals : Checked :=
  ⟨(sectorWords true).map plain,by
    intro c hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    intro R C P ho he hfaces
    change w=P.word at he
    apply excludes_sectors P ho true (he ▸ hw)
    intro j hj t ht _ hd
    have hit : (j,t)∈extra P.word true := List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
      by simp only [spokes,Bool.true_or,ite_true]; exact List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩⟩
    have diff : unitFan P.word (j,t)=false := by
      apply decide_eq_false
      intro hu
      have heq : P.word.getD j 0 = 1 := hu.2.1
      omega
    apply hfaces (j,t)
    change (j,t)∈(extra w true).filter _
    rw [he]
    exact List.mem_filter.mpr ⟨hit,by simp [diff]⟩⟩

def catalog := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent.join [DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.TangentRows.certified,originals]

def leaves (w : List Nat) : List Demand :=
  ((catalog.val.filter (fun c => c.word==w)).map Tangent.Clause.demands)

private theorem search_sound {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (js : List Nat) (xs : List Demand)
    (hj : ∀j∈js,j<P.word.length ∧ 0<P.word.getD j 0)
    (h : search P.word js xs=true) : ∃ ys∈xs, ∀u∈ys, HasSpoke P u.1 u.2 := by
  induction js generalizing xs with
  | nil => exact ⟨[],of_decide_eq_true h,by simp⟩
  | cons j js ih =>
    obtain empty|full := Bool.or_eq_true_iff.mp h
    · exact ⟨[],of_decide_eq_true empty,by simp⟩
    · obtain ⟨inWord,positive⟩ := hj j (by simp)
      obtain ⟨g,hg,actual⟩ := real_choice P hc j inWord positive
      have high : g∈states (P.word.getD j 0) := by rwa [states_actual _ positive]
      have next := (Finset.checkAll_eq_true _ _).mp full g high
      obtain ⟨rs,hr,done⟩ := ih _ (fun i hi => hj i (by simp [hi])) next
      obtain ⟨ys,hys,cut⟩ := List.mem_filterMap.mp hr
      unfold residual at cut
      split at cut
      next paid =>
        have eqv := Option.some.inj cut
        refine ⟨ys,hys,?_⟩
        intro u hu
        by_cases eqj : u.1=j
        · rw [eqj]
          exact actual u.2 ((of_decide_eq_true (List.all_eq_true.mp paid u hu)) eqj)
        · exact done u (eqv ▸ List.mem_filter.mpr ⟨hu,decide_eq_true eqj⟩)
      next => simp at cut

def covers (w : List Nat) := search w (positiveSectors w) (leaves w)

theorem eliminated {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (h : covers P.word=true) : False := by
  obtain ⟨ys,hys,done⟩ := search_sound P hc (positiveSectors P.word) (leaves P.word)
    (fun _ h => let z := List.mem_filter.mp h
                ⟨List.mem_range.mp z.1,of_decide_eq_true z.2⟩) h
  obtain ⟨c,hc',he⟩ := List.mem_map.mp hys
  obtain ⟨hmem,cw⟩ := List.mem_filter.mp hc'
  exact catalog.property c hmem P hc (by simpa using cw) (fun u hu => done u (he ▸ hu))

def closed : List (List Nat) :=
  [[1,2,2,2,1,2,2,5],[1,2,2,3,2,1,2,4],[0,2,1,2,2,3,2,3,2],[0,2,1,4,3,1,2,2,2]]

private theorem checked : closed.all covers=true := by native_decide

theorem excluded {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (h : P.word∈closed) : False :=
  eliminated P hc (List.all_eq_true.mp checked P.word h)

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Choice
