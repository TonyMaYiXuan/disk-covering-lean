module

public import DiskCovering.N30.Lower.B17.Rings.RingRows
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
meta import DiskCovering.N30.Lower.B17.Rings.RingRows

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Rings.RingTurns
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification Classification.OwnerRealizations DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Rings.RingRows
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock

def phaseIndex (s : Fin 17) (rev : Bool) (i : Fin 17) := if rev then s-i else s+i
def seam (s : Fin 17) (rev : Bool) (i : Fin 17) : ℤ :=
  if rev then (if s<phaseIndex s true i then 1 else 0)
  else (if phaseIndex s false i<s then 1 else 0)

private theorem winding : ∀s i : Fin 17,
    (seam s false (i+1)-seam s false i+(if i+1 < i then 1 else 0)=
      (if phaseIndex s false (i+1)<phaseIndex s false i then 1 else 0)) ∧
    (seam s true (i+1)-seam s true i+(if i+1 < i then 1 else 0)=
      (if phaseIndex s true i<phaseIndex s true (i+1) then 1 else 0)) := by native_decide

noncomputable section
def lift (u : Fin 17→ℝ) (s : Fin 17) (rev : Bool) (i : Fin 17) :=
  (if rev then -u (phaseIndex s true i) else u (phaseIndex s false i)) + (seam s rev i : ℝ)

theorem lift_gap (u : Fin 17→ℝ) (s i : Fin 17) (b : Bool) :
    gap (lift u s b) i=gap u (if b then phaseIndex s true (i+1) else phaseIndex s false i) := by
  cases b
  · have h:=congrArg (fun x : ℤ=>(x:ℝ)) (winding s i).1
    push_cast at h
    have next:phaseIndex s false (i+1)=phaseIndex s false i+1:=by simp [phaseIndex,add_assoc]
    simp only [gap,lift,Bool.false_eq_true,ite_false,next] at h ⊢
    split_ifs at h ⊢ <;> linarith
  · have h:=congrArg (fun x : ℤ=>(x:ℝ)) (winding s i).2
    push_cast at h
    have next:phaseIndex s true (i+1)+1=phaseIndex s true i:=by simp [phaseIndex];abel
    simp only [gap,lift,ite_true,next] at h ⊢
    split_ifs at h ⊢ <;> linarith

theorem physical {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
    (p : DiskCovering.N30.Lower.B17.Rings.RingMesh.Motion k) : ∃x : Fin 17→ℝ,
      (∀i,pinPoint M P hk hb p i=boundaryPoint (x i)) ∧ ∀i,0≤gap x i ∧ gap x i≤7/100 := by
  let D:=M.diagram
  let a:=DiskCovering.N30.Lower.B17.Rings.RingMesh.entry M P hk hb p 0
  let s:=if p.back then a-1 else a
  let u:=turn D hb
  let x:=lift u s p.back
  have pins (i : Fin 17) : DiskCovering.N30.Lower.B17.Rings.RingMesh.pinIndex M P hk hb p i=(phaseIndex s p.back i).cast hb.symm := by
    apply congrArg (Fin.cast hb.symm)
    cases b:p.back <;> simp only [DiskCovering.N30.Lower.B17.Rings.RingMesh.shift,s,a,b,Bool.false_eq_true,ite_true,ite_false,phaseIndex]
    abel
  refine ⟨x,?_,?_⟩
  · intro i
    rw [pinPoint,pins]
    change DiskCovering.N30.Lower.B17.Rings.RingRows.mirror p.back (Real.cos (2*Real.pi*u (phaseIndex s p.back i)),Real.sin (2*Real.pi*u (phaseIndex s p.back i)))=_
    cases b:p.back <;> simp only [x,lift,b,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      unfold seam
      simp only [Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> simp [DiskCovering.N30.Lower.B17.Rings.RingRows.mirror,boundaryPoint,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · intro i
    rw [show gap x i=gap u _ from lift_gap u s i p.back]
    have h:=gap_bounds D hb (by decide) (D.rho_lt.trans radius_lt_upperRadius)
      (if p.back then phaseIndex s true (i+1) else phaseIndex s false i)
    refine ⟨h.1,h.2.trans ?_⟩
    norm_num [Classification.OwnerWindows.maxTurn]
end
end DiskCovering.N30.Lower.B17.Rings.RingTurns
