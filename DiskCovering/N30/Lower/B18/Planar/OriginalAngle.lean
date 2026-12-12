module

public import DiskCovering.N30.Lower.B18.Four.Circle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.OriginalAngle
open Root (radius radius_lt_upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.OwnerRealizations Geometry.UnitDiskVoronoi

def shift (s : Fin 18) (back : Bool) (j : Fin 18) : Fin 18 := if back then s-j else s+j
def mirror (back : Bool) (p : Point) : Point := if back then (p.1,-p.2) else p

theorem mirror_dist (back : Bool) (p q : Point) :
    sqDist (mirror back p) (mirror back q) = sqDist p q := by
  cases back with
  | false => rfl
  | true =>
    dsimp [mirror,sqDist]
    ring

noncomputable section
def seam (s : Fin 18) (back : Bool) (j : Fin 18) : ℤ :=
  if back then (if s<shift s true j then 1 else 0)
  else (if shift s false j<s then 1 else 0)

def lift (u : Fin 18→ℝ) (s : Fin 18) (back : Bool) (i : Fin 18) :=
  (if back then -u (shift s true i) else u (shift s false i)) + (seam s back i : ℝ)

private theorem wrap_forward (s i : Fin 18) :
    seam s false (i+1)-seam s false i+(if i+1 < i then 1 else 0) =
      (if shift s false (i+1)<shift s false i then 1 else 0) := by
  unfold seam shift
  simp only [Bool.false_eq_true,ite_false]
  have := s.isLt; have := i.isLt
  simp only [Fin.lt_def,Fin.val_add,Fin.val_one]
  split_ifs <;> omega

private theorem wrap_back (s i : Fin 18) :
    seam s true (i+1)-seam s true i+(if i+1 < i then 1 else 0) =
      (if shift s true i<shift s true (i+1) then 1 else 0) := by
  unfold seam shift
  simp only [ite_true]
  have := s.isLt; have := i.isLt
  simp only [Fin.lt_def,Fin.val_add,Fin.val_sub,Fin.val_one]
  split_ifs <;> omega

theorem lift_gap (u : Fin 18→ℝ) (s i : Fin 18) (b : Bool) :
    gap (lift u s b) i=gap u (if b then shift s true (i+1) else shift s false i) := by
  cases b
  · have wrapR := congrArg (fun v : ℤ => (v : ℝ)) (wrap_forward s i)
    push_cast at wrapR
    have step : shift s false (i+1)=shift s false i+1 := by unfold shift;simp [add_assoc]
    simp only [gap,lift,Bool.false_eq_true,ite_false,step] at wrapR ⊢
    split_ifs at wrapR ⊢ <;> linarith
  · have wrapR := congrArg (fun v : ℤ => (v : ℝ)) (wrap_back s i)
    push_cast at wrapR
    have step : shift s true (i+1)+1=shift s true i := by simp [shift]; abel
    simp only [gap,lift,ite_true,step] at wrapR ⊢
    split_ifs at wrapR ⊢ <;> linarith

theorem ordered_max {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B = 18)
    (s : Fin 18) (back : Bool) : ∃ x : Fin 18 → ℝ,
    (∀ i, mirror back (D.boundary.switch ((shift s back i).cast hb.symm)) = boundaryPoint (x i)) ∧
    (∀ i, 0 ≤ Four.B18Actual.FourCircle.gaps x i) ∧ (∀ i, Four.B18Actual.FourCircle.gaps x i ≤ (Classification.OwnerWindows.maxTurn : ℝ)) := by
  let u := turn D hb
  let x := lift u s back
  have bounded (i : Fin 18) :
      0 ≤ Four.B18Actual.FourCircle.gaps x i ∧ Four.B18Actual.FourCircle.gaps x i ≤ (Classification.OwnerWindows.maxTurn : ℝ) := by
    have h := gap_bounds D hb (by decide) (D.rho_lt.trans radius_lt_upperRadius)
      (if back then shift s true (i+1) else shift s false i)
    have eq : Four.B18Actual.FourCircle.gaps x i = gap x i := by
      by_cases seam : i+1 < i <;> simp [Four.B18Actual.FourCircle.gaps,Four.B18Actual.FourCircle.wrap,gap,seam]
    rw [eq,show gap x i=gap u _ from lift_gap u s i back]
    exact h
  refine ⟨x, ?_, fun i => (bounded i).1, fun i => (bounded i).2⟩
  intro i
  change mirror back (Real.cos (2*Real.pi*u (shift s back i)),Real.sin (2*Real.pi*u (shift s back i))) = _
  cases eq : back <;> simp only [x,lift,eq,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    unfold seam
    simp only [Bool.false_eq_true,ite_false,ite_true]
    split_ifs <;> simp [mirror,boundaryPoint,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem ordered {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B = 18)
    (s : Fin 18) (back : Bool) : ∃ x : Fin 18 → ℝ,
    (∀ i, mirror back (D.boundary.switch ((shift s back i).cast hb.symm)) = boundaryPoint (x i)) ∧
    (∀ i, 0 ≤ Four.B18Actual.FourCircle.gaps x i) ∧ (∀ i, Four.B18Actual.FourCircle.gaps x i ≤ (Four.B18Actual.FourAngle.gapCap : ℝ)) := by
  obtain ⟨x,pins,nonnegative,sharper⟩:=ordered_max D hb s back
  exact ⟨x,pins,nonnegative,fun i=>(sharper i).trans (by norm_num [Classification.OwnerWindows.maxTurn,Four.B18Actual.FourAngle.gapCap])⟩

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.OriginalAngle
