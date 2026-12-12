module

public import DiskCovering.N25.Lower.B16.Wheel.ActualEnergy

@[expose] public section

/-! An arbitrary shell dihedral map acts on the actual supporting edge
labels as well as on the shell vertices. Positive costs are never reevaluated
on its images. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Frame

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open scoped BigOperators

abbrev Word := Fin 8 → Nat

def rim (m : CyclicMap 8) (j : Fin 8) : Fin 8 := ⟨m.index j.val,m.index_lt _⟩
def edge (m : CyclicMap 8) (j : Fin 8) := if m.reversed then rim m (nextShell j) else rim m j
def step (m : CyclicMap 8) (w : Word) : Word := fun j => w (rim m j)
def orientation (m : CyclicMap 8) (rev : Bool) := if m.reversed then !rev else rev

def compose (a b : CyclicMap 8) : CyclicMap 8 :=
  ⟨rim a b.shift,if a.reversed then !b.reversed else b.reversed⟩

theorem rim_compose (a b : CyclicMap 8) (i : Fin 8) :
    rim (compose a b) i=rim a (rim b i) := by
  apply Fin.ext
  have := a.shift.isLt
  have := b.shift.isLt
  have := i.isLt
  cases ra : a.reversed <;> cases rb : b.reversed <;>
    simp [compose,rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,ra,rb] <;> omega

def wordCode (w : Word) : Nat := ∑ i,w i*6^(7-i.val)
def Minimal (w : Word) : Prop := ∀ m : CyclicMap 8,wordCode w≤wordCode (step m w)

theorem least (w : Word) : ∃ m : CyclicMap 8,Minimal (step m w) := by
  classical
  let frame := fun p : Fin 8 × Bool => (⟨p.1,p.2⟩ : CyclicMap 8)
  let c := fun p => wordCode (step (frame p) w)
  obtain ⟨p,_,bound⟩ := (Finset.univ : Finset (Fin 8 × Bool)).exists_min_image c Finset.univ_nonempty
  refine ⟨frame p,fun m => ?_⟩
  have eqn : step m (step (frame p) w)=step (compose (frame p) m) w := by
    funext i
    simp only [step,rim_compose]
  rw [eqn]
  let g := compose (frame p) m
  exact bound (g.shift,g.reversed) (Finset.mem_univ _)

theorem prev_next (i : Fin 8) : previousShell (nextShell i)=i := by
  apply Fin.ext
  have := i.isLt
  change ((i.val+1)%8+7)%8=i.val
  omega

theorem next_prev (i : Fin 8) : nextShell (previousShell i)=i := by
  apply Fin.ext
  have := i.isLt
  change ((i.val+7)%8+1)%8=i.val
  omega

theorem forward (m : CyclicMap 8) (i : Fin 8) (hr : m.reversed=false) :
    nextShell (rim m i)=rim m (nextShell i) := by
  apply Fin.ext
  have := i.isLt
  have := m.shift.isLt
  simp [rim,nextShell,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr]; omega

theorem backward (m : CyclicMap 8) (i : Fin 8) (hr : m.reversed=true) :
    nextShell (rim m (nextShell i))=rim m i := by
  apply Fin.ext
  have := i.isLt
  have := m.shift.isLt
  simp [rim,nextShell,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr]; omega

def coreIndex (m : CyclicMap 8) (j : Fin 9) : Fin 9 :=
  if hj : j.val<8 then Classification.B16CoreModel.shellVertex (rim m ⟨j.val,hj⟩) else j

private theorem core_injective (m : CyclicMap 8) : Function.Injective (coreIndex m) := by
  intro i j e
  have hv := congrArg Fin.val e
  have := i.isLt
  have := j.isLt
  have := m.shift.isLt
  apply Fin.ext
  by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8 <;> cases hr : m.reversed
  · simp only [coreIndex, dite_eq_left hi, dite_eq_left hj, Classification.B16CoreModel.shellVertex, rim, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr,
      Bool.false_eq_true, ite_false, Fin.val_mk] at hv
    omega
  · simp only [coreIndex, dite_eq_left hi, dite_eq_left hj, Classification.B16CoreModel.shellVertex, rim, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr,
      ite_true, Fin.val_mk] at hv
    omega
  · simp only [coreIndex, dite_eq_left hi, dite_eq_right hj, Classification.B16CoreModel.shellVertex, rim, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr,
      Bool.false_eq_true, ite_false, Fin.val_mk] at hv
    omega
  · simp only [coreIndex, dite_eq_left hi, dite_eq_right hj, Classification.B16CoreModel.shellVertex, rim, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr,
      ite_true, Fin.val_mk] at hv
    omega
  · simp only [coreIndex, dite_eq_right hi, dite_eq_left hj, Classification.B16CoreModel.shellVertex, rim, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr,
      Bool.false_eq_true, ite_false, Fin.val_mk] at hv
    omega
  · simp only [coreIndex, dite_eq_right hi, dite_eq_left hj, Classification.B16CoreModel.shellVertex, rim, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr,
      ite_true, Fin.val_mk] at hv
    omega
  · simp only [coreIndex, dite_eq_right hi, dite_eq_right hj] at hv
    omega
  · simp only [coreIndex, dite_eq_right hi, dite_eq_right hj] at hv
    omega

noncomputable def core (m : CyclicMap 8) : Fin 9 ≃ Fin 9 :=
  Equiv.ofBijective (coreIndex m) (by exact ⟨core_injective m, Finite.surjective_of_injective (core_injective m)⟩)

def «prefix» (w : Word) : Nat → Nat
  | 0 => 0
  | k+1 => «prefix» w k+w ⟨k%8,by omega⟩

def ownerAt (rev : Bool) (initial : Fin 16) (k : Nat) : Fin 16 :=
  ⟨if rev then (initial.val+16-k%16)%16 else (initial.val+k)%16,by split <;> omega⟩

def start (w : Word) (i : Fin 8) : Fin 25 := DiskCovering.N25.Lower.B16.Wheel.Energy.first («prefix» w i.val)
def finish (w : Word) (i : Fin 8) : Fin 25 := DiskCovering.N25.Lower.B16.Wheel.Energy.first («prefix» w (i.val+1))
def shell (i : Fin 8) : Fin 25 := ⟨16+i.val,by have := i.isLt; omega⟩

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB) (m : CyclicMap 8)

noncomputable def initial := support C hB (edge m (previousShell 0))

noncomputable def phase := phaseAt (initial C hB m) (orientation m A.reverse)

theorem raw (j : Fin 8) :
    support C hB j=moveOwner A.reverse (support C hB (previousShell j)) (A.steps j) := by
  have h := A.advance j
  change support C hB (previousShell (nextShell j))=_ at h
  rwa [prev_next] at h

theorem forward_prior (j : Fin 8) (hr : m.reversed=false) :
    edge m (previousShell j)=previousShell (rim m j) := by
  apply Fin.ext
  have := j.isLt
  have := m.shift.isLt
  simp [edge,previousShell,rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr]; omega

theorem backward_end (j : Fin 8) (hr : m.reversed=true) :
    edge m j=previousShell (rim m j) := by
  apply Fin.ext
  have := j.isLt
  have := m.shift.isLt
  simp [edge,previousShell,rim,nextShell,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr]; omega

theorem advance (i : Fin 8) : support C hB (edge m i)=
    ownerAt (orientation m A.reverse) (support C hB (edge m (previousShell i))) ((step m A.steps) i) := by
  let j := rim m i
  have before := raw C hB A j
  have n := A.short j
  have l := (support C hB (previousShell j)).isLt
  have r := (support C hB j).isLt
  cases re : m.reversed
  · rw [forward_prior m i re]
    change support C hB (edge m i)=ownerAt (orientation m A.reverse) (support C hB (previousShell j)) (A.steps j)
    rw [show edge m i=j by simp [edge,re,j],before]
    apply Fin.ext
    cases v : A.reverse
    all_goals simp [moveOwner,ownerAt,orientation,re]
    omega
  · rw [backward_end m i re]
    have e : edge m (previousShell i)=j := by simp [edge,re,next_prev,j]
    rw [e]
    change support C hB (previousShell j)=ownerAt (orientation m A.reverse) (support C hB j) (A.steps j)
    apply Fin.ext
    have h := congrArg Fin.val before
    cases v : A.reverse <;> simp [moveOwner,ownerAt,orientation,re,v] at h ⊢ <;> omega

theorem prefix_label (k : Nat) :
    ownerAt (orientation m A.reverse) (initial C hB m) («prefix» (step m A.steps) k)=
      support C hB (edge m (previousShell ⟨k%8,by omega⟩)) := by
  induction k with
  | zero =>
    apply Fin.ext
    have := (initial C hB m).isLt
    cases v : orientation m A.reverse <;> simp [«prefix»,ownerAt,initial]
  | succ k ih =>
    let i : Fin 8 := ⟨k%8,by omega⟩
    have h := advance C hB A m i
    have en : previousShell ⟨(k+1)%8,by omega⟩=i := by
      apply Fin.ext
      change ((k+1)%8+7)%8=k%8
      omega
    rw [en,h,←ih]
    apply Fin.ext
    have := (initial C hB m).isLt
    cases v : orientation m A.reverse <;> simp [«prefix»,ownerAt,i] <;> omega

noncomputable def label := actualSites C hB (phase C hB A m) (core m)

theorem label_number (k : Nat) :
    label C hB A m (DiskCovering.N25.Lower.B16.Wheel.Energy.first k)=C.boundary.owner
      (index16 C hB (ownerAt (orientation m A.reverse) (initial C hB m) k)) := by
  let rev := orientation m A.reverse
  let o := initial C hB m
  let v : Fin 16 := ⟨k%16,by omega⟩
  have hc : ownerCode (phaseAt o rev) v=ownerAt rev o k := by
    apply Fin.ext
    have := o.isLt
    cases r : rev
    all_goals simp [ownerCode,phaseAt,ownerAt,v,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index]
    omega
  change actualSiteRaw C hB (phaseAt o rev) (core m) (DiskCovering.N25.Lower.B16.Wheel.Energy.first k)=_
  have hf : (DiskCovering.N25.Lower.B16.Wheel.Energy.first k).val < 16 := Nat.mod_lt _ (by decide)
  rw [actualSiteRaw, dite_eq_left hf]
  have hfin : (⟨(DiskCovering.N25.Lower.B16.Wheel.Energy.first k).val, hf⟩ : Fin 16) = v := Fin.ext rfl
  rw [hfin, hc]

theorem label_start (i : Fin 8) :
    label C hB A m (start (step m A.steps) i)=
      C.centralBoundary.support (sourceIndex C hB (edge m (previousShell i))) := by
  rw [start,label_number,prefix_label]
  rw [show (⟨i.val%8,by omega⟩ : Fin 8) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  change C.boundary.owner (C.centralSupporter _ _)=_
  rw [C.centralSupporter_owner]

theorem label_finish (i : Fin 8) :
    label C hB A m (finish (step m A.steps) i)=C.centralBoundary.support (sourceIndex C hB (edge m i)) := by
  rw [finish,label_number,prefix_label]
  have e : previousShell (⟨(i.val+1)%8,by omega⟩ : Fin 8)=i := prev_next i
  rw [e]
  change C.boundary.owner (C.centralSupporter _ _)=_
  rw [C.centralSupporter_owner]

theorem label_shell (i : Fin 8) : label C hB A m (Frame.shell i)=
    C.centralBoundary.vertex (sourceIndex C hB (rim m i)) := by
  change actualSiteRaw C hB (phase C hB A m) (core m) (Frame.shell i)=_
  rw [actualSiteRaw,dite_eq_right (show ¬(Frame.shell i).val<16 by dsimp [Frame.shell]; omega)]
  have ci : core m (⟨(Frame.shell i).val-16,by have := (Frame.shell i).isLt; omega⟩:Fin 9)=Classification.B16CoreModel.shellVertex (rim m i) := by
    change coreIndex m _=_
    simp [coreIndex,Frame.shell,i.isLt]
  rw [ci,Classification.B16CoreActual.label_shell]
  rfl

theorem label_hub : label C hB A m 24=C.originSite.val := by
  change actualSiteRaw C hB (phase C hB A m) (core m) 24=_
  erw [actualSiteRaw,dite_eq_right (by decide : ¬(24:Fin 25).val<16)]
  exact Classification.B16CoreActual.label_hub C C.centralBoundary hB

end DiskCovering.N25.Lower.B16.Wheel.Frame
