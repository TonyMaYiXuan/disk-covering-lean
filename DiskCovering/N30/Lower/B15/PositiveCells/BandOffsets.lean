module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence
public import Mathlib.Data.List.Rotate

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N30.Lower.B15.Annulus
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def shifted (b : ℕ) (rev : Bool) (j : ℕ) : Fin P.size :=
  let v:=shellAt M P (j+b)
  if rev then v.rev else v

theorem shifted_step (b : ℕ) (rev : Bool) (j : ℕ) :
    if rev then finRotate P.size (shifted M P b rev (j+1))=shifted M P b rev j
    else shifted M P b rev (j+1)=finRotate P.size (shifted M P b rev j) := by
  cases rev with
  | false =>
    simpa [shifted,show j+1+b=(j+b)+1 by omega] using shell_step M P (j+b)
  | true =>
    simp only [shifted,ite_true,show j+1+b=(j+b)+1 by omega,shell_step]
    let k:=shellAt M P (j+b)
    change finRotate P.size (finRotate P.size k).rev=k.rev
    apply Fin.ext
    rw [finRotate_val,Fin.val_rev,finRotate_val,Fin.val_rev]
    have bound:=k.isLt
    have size:=P.size_ge_three
    by_cases last : k.val+1=P.size
    · rw [last,Nat.mod_self]; simp only [show P.size-1+1=P.size by omega,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : k.val+1<P.size),Nat.mod_eq_of_lt (by omega)]
      omega

theorem shifted_period (b : ℕ) (rev : Bool) (j : ℕ) :
    shifted M P b rev (j+P.size)=shifted M P b rev j := by
  have h : shellAt M P (j+P.size+b)=shellAt M P (j+b):=by
    apply Fin.ext
    change (j+P.size+b)%P.size=(j+b)%P.size
    rw [show j+P.size+b=(j+b)+P.size by omega,Nat.add_mod_right]
  simp only [shifted,h]

theorem shifted_inj (b : ℕ) (rev : Bool) {u v : ℕ} (hu : u<P.size) (hv : v<P.size)
    (eq : shifted M P b rev u=shifted M P b rev v) : u=v := by
  have plain : shellAt M P (u+b)=shellAt M P (v+b):=by
    cases rev <;> simpa [shifted] using eq
  have eqm : (u+b)%P.size=(v+b)%P.size:=by
    simpa [shellAt] using congrArg Fin.val plain
  have pos : 0<P.size:=by have :=P.size_ge_three;omega
  have modr : (u+b%P.size)%P.size=(v+b%P.size)%P.size:=by
    rw [Nat.add_mod_mod,Nat.add_mod_mod];exact eqm
  have hr : b%P.size<P.size:=Nat.mod_lt b pos
  have eval (w : ℕ) (hw : w<P.size) : (w+b%P.size)%P.size=
      if w+b%P.size<P.size then w+b%P.size else w+b%P.size-P.size:=by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show w+b%P.size=(w+b%P.size-P.size)+P.size by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [eval u hu,eval v hv] at modr
  split_ifs at modr <;> omega

variable (full : originalBlock M.root=interiorSites M.diagram.center)

def Window (w : List ℕ) (b : ℕ) (rev : Bool) : Prop :=
  w.length≤P.size ∧ (DiskCovering.N30.Lower.B15.Annulus.full w=true → w.length=P.size) ∧
    ∀ j (hj : j<w.length),w[j]=width M P full (shifted M P b rev j)

theorem window_of_fits {w : List ℕ} {b : ℕ} {rev : Bool} (hit : Fits (word M P full) w b rev) :
    Window M P full w b rev := by
  let raw:=word M P full
  let v:=if rev then raw.reverse else raw
  have len : raw.length=P.size:=by simp [raw,word]
  have length : v.length=P.size:=by cases rev <;> simp [v,len]
  obtain ⟨small,whole,eq⟩:=hit
  have sb : b≤v.length:=by rw [length];exact (small.trans_eq len).le
  have cut : ((v.rotate b).take w.length)=w:=by simpa only [List.rotate_eq_drop_append_take sb] using eq
  have lens:=congrArg List.length cut
  rw [List.length_take,List.length_rotate,length] at lens
  have short : w.length≤P.size:=by omega
  refine ⟨short,fun h=>(whole h).trans len,?_⟩
  intro j hj
  have before : j<((v.rotate b).take w.length).length:=cut.symm ▸ hj
  have step : w[j]=(v.rotate b)[j]'(by simpa [length] using (hj.trans_le short)):=by
    have q:=congrArg (fun l : List ℕ=>(l[j]?).getD 0) cut
    simpa only [List.getElem?_eq_getElem before,List.getElem?_eq_getElem hj,
      Option.getD_some,List.getElem_take] using q.symm
  rw [step,List.getElem_rotate]
  cases rev with
  | false =>
    simp [v,raw,word,widths,shifted,shellAt]
  | true =>
    have pos : 0<P.size:=by have :=P.size_ge_three;omega
    have bound : (j+b)%P.size<P.size:=Nat.mod_lt _ pos
    have eq : P.size-1-(j+b)%P.size=P.size-((j+b)%P.size+1):=by omega
    simp [v,raw,word,widths,shifted,shellAt,List.getElem_reverse,eq,
      Nat.mod_eq_of_lt (by omega : P.size-((j+b)%P.size+1)<P.size),Fin.rev]

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
