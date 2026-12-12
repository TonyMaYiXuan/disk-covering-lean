module

public import DiskCovering.N26.Lower.B16.Ring.Central
public import DiskCovering.N26.Lower.Residual.Sources.FileSixteenAttached
meta import DiskCovering.N26.Lower.B16.Ring.Central
meta import DiskCovering.N26.Lower.Residual.Sources.FileSixteenAttached

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Residual.Sources DiskCovering.Geometry.CentralPatch.CentralBarrier

def rows : List Tree := (DiskCovering.N26.Lower.Residual.Sources.FileSixteenAttached.blocks.map Subtype.val).flatten

def bounds (row : Tree) : Option (Nat × Nat) :=
  match fields row with
  | (.integer (.ofNat lo)) :: (.integer (.ofNat hi)) :: _ => some (lo,hi)
  | _ => none

def partition : Nat → List Tree → Bool
  | start, [] => start==8192
  | start, row::tail =>
    match bounds row with
    | none => false
    | some (lo,hi) => decide (lo=start ∧ lo<hi) && partition hi tail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : rows.length=57 ∧ partition 0 rows=true := by native_decide

private theorem covers (rs : List Tree) (start : Nat) (ok : partition start rs=true)
    (x : ℝ) (lo : (start:ℝ)≤x) (hi : x<8192) :
    ∃ row∈rs, ∃ a b : Nat, bounds row=some (a,b) ∧ (a:ℝ)≤x ∧ x<(b:ℝ) := by
  induction rs generalizing start with
  | nil =>
    have e : start=8192 := by simpa only [partition,beq_iff_eq] using ok
    rw [e] at lo
    norm_num at lo
    linarith only [lo,hi]
  | cons head tail ih =>
    cases h : bounds head with
    | none => simp [partition,h] at ok
    | some pair =>
      obtain ⟨a,b⟩ := pair
      have pass : decide (a=start ∧ a<b) && partition b tail=true := by
        rw [partition,h] at ok
        exact ok
      obtain ⟨ids,rest⟩ := Bool.and_eq_true_iff.mp pass
      have same : a=start := (of_decide_eq_true ids).1
      subst start
      by_cases left : x<(b:ℝ)
      · exact ⟨head,List.mem_cons_self,a,b,h,lo,left⟩
      · obtain ⟨row,mem,u,v,e,lower,upper⟩ := ih b rest (le_of_not_gt left)
        exact ⟨row,List.mem_cons_of_mem _ mem,u,v,e,lower,upper⟩

def located (row : Tree) (ecc : ℝ) : Prop := ∃ a b : Nat, bounds row=some (a,b) ∧
  (5-1/workingUpper)*(a:ℝ)/8192≤ecc ∧ ecc<(5-1/workingUpper)*(b:ℝ)/8192

/-- Select an actual row of the frozen attachment prices using the eccentricity
of the unique physical deep center. -/
theorem actual_slice {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    {i : Fin D.m} (only : deepSites D.center={i}) :
    ∃ row∈rows, located row (length (D.center i)/workingUpper) := by
  let e := 5-1/workingUpper
  let x := length (D.center i)/workingUpper
  have positive : 0<e := by norm_num [e,workingUpper]
  obtain ⟨lower,upper⟩ := singleton_eccentricity D cap only
  change 0≤x at lower
  change x<e at upper
  obtain ⟨r,hr,a,b,h,lo,hi⟩ := covers rows 0 checked.2 (8192*x/e)
    (by simpa only [Nat.cast_zero] using (div_nonneg (mul_nonneg (by norm_num) lower) positive.le : 0≤8192*x/e))
    ((div_lt_iff₀ positive).mpr (by linarith only [upper]))
  refine ⟨r,hr,a,b,h,?_,?_⟩
  · have scaled := (le_div_iff₀ positive).mp lo
    change e*(a:ℝ)/8192≤x
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8192)).mpr
    simpa only [mul_comm] using scaled
  · have scaled := (div_lt_iff₀ positive).mp hi
    change x<e*(b:ℝ)/8192
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<8192)).mpr
    simpa only [mul_comm] using scaled

end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
