module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandOffsets

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.B15.Annulus hiding full
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)
variable (hB : M.diagram.B=15)

def phase (i : Fin P.size) : Fin 15:=Fin.cast hB (index M P i)

theorem phase_walk (a : Fin M.diagram.B) (j : ℕ) :
    Fin.cast hB (path M.diagram a j)=Fin.cast hB a+(j:Fin 15) := by
  apply Fin.ext
  change (((finRotate M.diagram.B)^[j] a).val)=_
  rw [finRotate_iterate_val,Fin.val_add]
  simp only [hB,Fin.val_cast,Fin.coe_natCast_eq_mod,Nat.add_mod_mod]

theorem phase_step (i : Fin P.size) :
    phase M P hB i=phase M P hB (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)+(width M P full i:Fin 15) := by
  dsimp only [phase]
  rw [←phase_walk,(run M P full i hB).1]

def startAt (r : Bool) (i : Fin P.size) : Fin 15 :=
  phase M P hB (if r then i else DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)

def endAt (r : Bool) (i : Fin P.size) : Fin 15 :=
  phase M P hB (if r then DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i else i)

def travel (r : Bool) (a t : Fin 15) := if r then a-t else a+t

theorem travel_zero (r : Bool) (a : Fin 15) : travel r a 0=a := by cases r <;> simp [travel]
theorem travel_add (r : Bool) (a u v : Fin 15) : travel r a (u+v)=travel r (travel r a u) v := by
  cases r <;> simp [travel] <;> abel

theorem exit_step (r : Bool) (i : Fin P.size) :
    travel r (startAt M P hB r i) (width M P full i:Fin 15)=endAt M P hB r i := by
  have h:=phase_step M P full hB i
  cases r <;> simp only [travel,endAt,startAt,Bool.false_eq_true,ite_false,ite_true]
  · exact h.symm
  · rw [h];abel

def base (b : ℕ) (r : Bool) := startAt M P hB r (shifted M P b r 0)
def seat (b : ℕ) (r : Bool) (j : ℕ) := travel r (base M P hB b r) (j:Fin 15)

theorem next_start (b j : ℕ) (r : Bool) :
    endAt M P hB r (shifted M P b r j)=startAt M P hB r (shifted M P b r (j+1)) := by
  have h:=shifted_step M P b r j
  cases r <;> simp only [startAt,endAt,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · rw [h];exact congrArg _ ((finRotate P.size).symm_apply_apply _).symm
  · rw [←h];exact congrArg _ ((finRotate P.size).symm_apply_apply _)

theorem count_succ (w : List ℕ) {j : ℕ} (hj : j<w.length) :
    countBefore w (j+1)=countBefore w j+w[j] := by
  dsimp only [countBefore]
  rw [List.take_succ_eq_append_getElem hj,List.sum_append,List.sum_singleton]

theorem entry_seat {w : List ℕ} {b : ℕ} {r : Bool} (H : Window M P full w b r)
    (j : ℕ) (hj : j≤w.length) :
    seat M P hB b r (countBefore w j)=startAt M P hB r (shifted M P b r j) := by
  induction j with
  | zero => simp [countBefore,seat,base,travel_zero]
  | succ j ih =>
    rw [count_succ w (by omega),seat,Nat.cast_add,travel_add,
      show travel r (base M P hB b r) (countBefore w j:Fin 15)=seat M P hB b r (countBefore w j) from rfl,
      ih (by omega),H.2.2 j (by omega),exit_step,next_start]

theorem after_seat {w : List ℕ} {b : ℕ} {r : Bool} (H : Window M P full w b r)
    (j : ℕ) (hj : j<w.length) :
    seat M P hB b r (countBefore w j+w[j])=endAt M P hB r (shifted M P b r j) := by
  rw [←count_succ w hj,entry_seat M P full hB H _ (by omega),←next_start]

theorem within_seat {w : List ℕ} {b : ℕ} {r : Bool} (H : Window M P full w b r)
    (j t : ℕ) (hj : j<w.length) (ht : t<w[j]) :
    let i:=shifted M P b r j
    let s:=seat M P hB b r (countBefore w j+t+(if r then 1 else 0))
    let k:=if r then w[j]-(t+1) else t
    s=Fin.cast hB (path M.diagram (index M P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)) k) := by
  let i:=shifted M P b r j
  have enter:=entry_seat M P full hB H j hj.le
  have advance:=phase_step M P full hB i
  have count : w[j]=width M P full i:=H.2.2 j hj
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
  · change travel false (base M P hB b false) ((countBefore w j+t:ℕ):Fin 15)=_
    rw [Nat.cast_add,travel_add,show travel false (base M P hB b false) (countBefore w j:Fin 15)=_ from enter,phase_walk]
    rfl
  · have ar : (w[j]-(t+1):ℕ)+(t+1)=w[j]:=Nat.sub_add_cancel (by omega)
    have cast:=congrArg (fun q:ℕ=>(q:Fin 15)) ar
    simp only [Nat.cast_add,Nat.cast_one] at cast
    change travel true (base M P hB b true) ((countBefore w j+t+1:ℕ):Fin 15)=_
    rw [show countBefore w j+t+1=countBefore w j+(t+1) by omega,Nat.cast_add,travel_add,
      show travel true (base M P hB b true) (countBefore w j:Fin 15)=_ from enter,phase_walk]
    change phase M P hB i-((t+1:ℕ):Fin 15)=phase M P hB (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)+_
    rw [advance,←count]
    rw [show ((t+1:ℕ):Fin 15)=(t:Fin 15)+1 by push_cast; rfl]
    rw [←cast];abel

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
