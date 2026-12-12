module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Net
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Geometry.Radial.BoundaryPhase
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
meta import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Net
meta import DiskCovering.Energy.Analytic.GapSimplex
meta import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open Geometry.Basic (dot)
open Geometry.UnitDiskVoronoi
open scoped BigOperators

/-- Extremal deviations, measured in turns, with the phase chosen so their
mean vanishes. Column j spends the complete deficit on the j-th gap. -/
def drift (i j : Fin 16) : ℚ := 3/400*((((i.val+31-j.val)%16:ℕ):ℚ)-15/2)
def offset (b : Bool) : ℚ := if b then 3/16 else -(3/16)
noncomputable def coeff (p : Fin 16→ℝ) := Energy.Analytic.GapSimplex.coordinate (7/100) (3/25) (gap p)
noncomputable def dev (p : Fin 16→ℝ) (i : Fin 16) := ∑ j,coeff p j*(drift i j:ℝ)
noncomputable def baseTurn (i : Fin 16) : ℝ := (i.val:ℝ)/16
noncomputable def axis (i : Fin 16) (b : Bool) := boundaryPoint (baseTurn i+(offset b:ℝ))

theorem gap_total (p : Fin 16→ℝ) : ∑ i,gap p i=1 := by
  have wrap : ∀ i : Fin 16,(i+1 < i) ↔ i=15:=by decide +kernel
  simp_rw [gap,wrap]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have rotated : (∑ i : Fin 16, p (i + 1)) = ∑ i, p i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 16)) p
  rw [rotated]
  simp

theorem coeff_total (p : Fin 16→ℝ) : ∑ j,coeff p j=1 :=
  Energy.Analytic.GapSimplex.coordinate_sum _ _ _ _ (by norm_num) (by norm_num) (gap_total p)

theorem coeff_nonneg (p : Fin 16→ℝ) (h : ∀ i,gap p i≤7/100) (j : Fin 16) : 0≤coeff p j :=
  div_nonneg (sub_nonneg.mpr (h j)) (by norm_num)

private theorem step (p : Fin 16→ℝ) (i : Fin 16) :
    dev p (i+1)-dev p i=gap p i-1/16 := by
  have delta : ∀ i j : Fin 16,drift (i+1) j-drift i j=3/400-(if j=i then 3/25 else 0):=by native_decide
  have val (j : Fin 16) : (drift (i+1) j:ℝ)-(drift i j:ℝ)=3/400-(if j=i then 3/25 else 0):=by
    by_cases e:j=i
    · simpa [e] using (show ((drift (i+1) j-drift i j:ℚ):ℝ)=((3/400-(if j=i then 3/25 else 0):ℚ):ℝ) from congrArg (fun q:ℚ=>(q:ℝ)) (delta i j))
    · simpa [e] using (show ((drift (i+1) j-drift i j:ℚ):ℝ)=((3/400-(if j=i then 3/25 else 0):ℚ):ℝ) from congrArg (fun q:ℚ=>(q:ℝ)) (delta i j))
  unfold dev
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub,val,mul_sub,mul_ite,mul_zero]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,coeff_total]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,one_mul]
  unfold coeff Energy.Analytic.GapSimplex.coordinate
  ring

theorem phase (p : Fin 16→ℝ) : ∃ c : ℝ,∀ i,p i-c=baseTurn i+dev p i := by
  refine ⟨p 0-dev p 0,?_⟩
  intro i
  induction i using Fin.induction with
  | zero=>simp [baseTurn]
  | succ i ih=>
    have suc : i.castSucc+(1:Fin 16)=i.succ:=by
      apply Fin.ext
      change (i.val+1)%16=i.val+1
      apply Nat.mod_eq_of_lt; omega
    have ord : ¬i.succ < i.castSucc:=by change ¬i.val+1 < i.val; omega
    have diff:=step p i.castSucc
    simp only [gap,suc,ite_eq_right ord,add_zero] at diff
    change p i.castSucc-(p 0-dev p 0)=(i.val:ℝ)/16+dev p i.castSucc at ih
    change p i.succ-(p 0-dev p 0)=((i.val+1:ℕ):ℝ)/16+dev p i.succ
    push_cast
    linarith only [ih,diff]

/-- A shared simplex column prices all sixteen pins. Each of the two outward
directions is within 3/16+9/160 of its actual pin, inside the concave half-circle. -/
theorem angular (p : Fin 16→ℝ) (bounds : ∀ i,gap p i≤7/100) (i : Fin 16) (b : Bool) :
    (∑ j, coeff p j*Real.cos (2*Real.pi*((drift i j:ℝ)-(offset b:ℝ)))) ≤
      dot (boundaryPoint (baseTurn i+dev p i)) (axis i b) := by
  let a:=fun j=>2*Real.pi*((drift i j:ℝ)-(offset b:ℝ))
  have dom : ∀ i j : Fin 16,∀ b : Bool,-(1/4:ℚ)≤drift i j-offset b ∧ drift i j-offset b≤1/4:=by decide +kernel
  have H (j : Fin 16) : a j∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    obtain ⟨hl,hh⟩:=dom i j b
    have lo : -(1/4:ℝ)≤(drift i j:ℝ)-(offset b:ℝ):= by
      have castBound := (Rat.cast_le (K := ℝ)).mpr hl
      push_cast at castBound
      norm_num at castBound ⊢
      exact castBound
    have hi : (drift i j:ℝ)-(offset b:ℝ)≤1/4:= by
      have castBound := (Rat.cast_le (K := ℝ)).mpr hh
      push_cast at castBound
      norm_num at castBound ⊢
      exact castBound
    dsimp [a]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le]
    · linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  have J:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=Finset.univ)
    (fun j _=>coeff_nonneg p bounds j) (coeff_total p) (fun j _=>H j)
  simp only [smul_eq_mul] at J
  have avg : (∑ j,coeff p j*a j)=2*Real.pi*(dev p i-(offset b:ℝ)):=by
    simp_rw [a,show ∀ w u v : ℝ,w*(2*Real.pi*(u-v))=2*Real.pi*(w*u-w*v) from by intros; ring]
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_mul,coeff_total]
    simp [dev]
  rw [avg] at J
  rw [axis,boundaryPoint_dot,show baseTurn i+dev p i-(baseTurn i+(offset b:ℝ))=dev p i-(offset b:ℝ) by ring]
  exact J

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
