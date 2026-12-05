module

public import DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus

@[expose] public section

/-! The two original B15 outer-state grammars.  At k=11 the unique
possible ear is the only parameter.  At k=10 one actual auxiliary site
(label 25) replaces a contiguous length-two or length-three part of one
owner fan; label 26 remains the unique deep site in both grammars. -/

namespace DiskCovering.N27.Classification.B15OneDeepOuter
open B15HighAnnulus Exact FiniteDirectedCycles
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure State (k : ℕ) where
  ear : EarChoice
  root : Fin k
  offset : ℕ
  length : ℕ
  deriving DecidableEq, Repr

def chain {k : ℕ} (w : Word k) (e : EarChoice) (j : Fin k) : List (Fin 15) :=
  ((List.range (w j+1)).map (fun t =>
    (⟨((support w j).val+t)%15,Nat.mod_lt _ (by decide)⟩ : Fin 15))).filter
      (fun a => decide (e≠some a))

def pairs {α : Type*} : List α → List (α×α)
  | [] => []
  | [_] => []
  | a::b::xs => (a,b)::pairs (b::xs)

def fanFaces {k : ℕ} (w : Word k) (s : State k) (j : Fin k) : List (Finset ℕ) :=
  ((pairs (chain w s.ear j)).zipIdx).filterMap (fun pt =>
    if k=10 ∧ j=s.root ∧ s.offset≤pt.2 ∧ pt.2<s.offset+s.length then none
    else some {15+(finRotate k j).val,pt.1.1.val,pt.1.2.val})

def pocketBoundary {k : ℕ} (w : Word k) (s : State k) : List ℕ :=
  (15+(finRotate k s.root).val)::
    ((chain w s.ear s.root).drop s.offset |>.take (s.length+1)).map Fin.val

def pocketFaces {k : ℕ} (w : Word k) (s : State k) : List (Finset ℕ) :=
  if k=10 then
    let boundary := pocketBoundary w s
    (pairs (boundary++boundary.take 1)).map (fun p => {p.1,p.2,25})
  else []

def outerFaces {k : ℕ} (w : Word k) (s : State k) : Finset (Finset ℕ) :=
  supportFaces w ∪
    ((List.finRange k).flatMap (fanFaces w s)).toFinset ∪
    (pocketFaces w s).toFinset ∪ earFaces s.ear

def ears : List EarChoice := none::(List.finRange 15).map some

def states {k : ℕ} (hk : 0<k) (w : Word k) : List (State k) :=
  ((ears.filter (fun e => decide (GoodSupport (present e) w))).flatMap (fun e =>
    if k=11 then [{ear:=e,root:=⟨0,hk⟩,offset:=0,length:=0}]
    else if k=10 then (List.finRange k).flatMap (fun j =>
      [2,3].flatMap (fun gap =>
        (List.range ((chain w e j).length-gap)).map (fun offset =>
          {ear:=e,root:=j,offset:=offset,length:=gap})))
    else []))

def elevenState (e : EarChoice) : State 11 := ⟨e,0,0,0⟩

theorem elevenState_mem (w : Word 11) (e : EarChoice)
    (he : GoodSupport (present e) w) : elevenState e∈states (by decide) w := by
  have hear : e∈ears := by
    cases e with
    | none => simp [ears]
    | some a => simp [ears,List.mem_finRange]
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_filter.mpr ⟨hear,decide_eq_true he⟩,?_⟩
  simp [elevenState]

def elevenFormat (w : Word 11) : Bool :=
  B15HighAnnulus.format (by decide) w && decide (∀ e : EarChoice,
    GoodSupport (present e) w →
    outerFaces w (elevenState e)=B15HighAnnulus.annulus (by decide) w e)

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} {w : Word 11}
variable (D : ActualBoundaryDiagram C (support w))
variable (r : BoundaryDihedral.Data 15 11)
variable (hr : D.relabel=BoundaryDihedral.toBoundary (of_decide_eq_true (rfl : decide ((15 : Nat) ≤ 17) = true))
  (of_decide_eq_true (rfl : decide ((3 : Nat) ≤ 15) = true)) (of_decide_eq_true (rfl : decide ((11 : Nat) ≤ 17) = true)) r)

include hr in
theorem eleven_actual (ha : C.outsideBlock.card=0) (hformat : elevenFormat w=true)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
    (hs : ∀ j,vertex (shellLabel (Nat.le_refl 11) j)=D.shell j) :
    ∃ s∈states (Nat.zero_lt_succ 10) w,
      BoundarySourceRealization.FacesRealized C vertex (outerFaces w s) := by
  obtain ⟨e,he,hear⟩ := B15HighAnnulus.actual_choice D (by decide) r hr
  have hg := B15HighAnnulus.good_support D e he
  refine ⟨elevenState e,elevenState_mem w e hg,?_⟩
  have h := (Bool.and_eq_true_iff.mp hformat).2
  rw [(of_decide_eq_true h) e hg]
  exact B15HighAnnulus.annulus_realized D (by decide) (by decide) e he
    (Bool.and_eq_true_iff.mp hformat).1 vertex ho hs ha hear

end
end DiskCovering.N27.Classification.B15OneDeepOuter
