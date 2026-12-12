module

public import DiskCovering.N26.Root.System
public import DiskCovering.Exact.Root.BoxCoordinateMeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DiskCovering.N26.Root

noncomputable section

def preconditioner : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-7387543481172721/15625000000000000,1366333298512991/31250000000000000,
       3355207756281219/125000000000000000;
      2087462551386221/3906250000000000,6710415512562449/250000000000000000,
       4813502295089187/62500000000000000;
      -47468091016127/781250000000000,0,0]

theorem preconditioner_injective : Function.Injective preconditioner.mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det preconditioner).mpr
  apply isUnit_iff_ne_zero.mpr
  norm_num [preconditioner, Matrix.det_fin_three]

def updateWith (F : Variables → Variables) (x : Variables) : Variables := x - preconditioner.mulVec (F x)
abbrev updateMap := updateWith system

theorem update_lipschitz (F : Variables → Variables)
    (hd : ∀ i j (x : Variables), x ∈ box →
      ∃ d : ℝ, |d| ≤ 1/100 ∧
        HasDerivAt (fun s => updateWith F (Function.update x j s) i) d (x j))
    (x : Variables) (hx : x ∈ box) (y : Variables) (hy : y ∈ box) (i : Fin 3) :
    |updateWith F x i - updateWith F y i| ≤ (3/100 : ℝ)*‖x-y‖ := by
  classical
  let lo : Variables := fun i => midpoint i - halfWidth
  let hi : Variables := fun i => midpoint i + halfWidth
  have hbox : ∀ x : Variables, x ∈ box ↔ Exact.Root.BoxCoordinateMeanValue.InBox lo hi x := by
    intro x
    change (∀ i, |x i - midpoint i| ≤ halfWidth) ↔ _
    constructor
    · intro h i
      have hh := abs_le.mp (h i)
      exact ⟨by dsimp [lo]; linarith [hh.1], by dsimp [hi]; linarith [hh.2]⟩
    · intro h i
      obtain ⟨ha,hb⟩ := h i
      dsimp [lo,hi] at ha hb
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  let s : Fin 3 → Variables → ℝ := fun j z =>
    if h : z ∈ box then Classical.choose (hd i j z h) else 0
  have ds (z : Variables) (hz : z ∈ box) (j : Fin 3) :
      |s j z| ≤ 1/100 ∧
        HasDerivAt (fun t => updateWith F (Function.update z j t) i) (s j z) (z j) := by
    simpa only [s, dite_eq_left hz] using (Classical.choose_spec (hd i j z hz))
  have estimate := Exact.Root.BoxCoordinateMeanValue.abs_sub_le (fun z => updateWith F z i) s
    (show (0 : ℝ) ≤ 1/100 by norm_num)
    (fun z hz j => (ds z ((hbox z).mpr hz) j).2)
    (fun z hz j => (ds z ((hbox z).mpr hz) j).1) ((hbox x).mp hx) ((hbox y).mp hy)
  convert estimate using 1 ; norm_num

/-- The numerical gates concern the residual of the actual system at its printed
center and coordinate derivatives of its actual preconditioned update. -/
theorem isolated_model (F : Variables → Variables) (same : ∀ x ∈ box, F x = system x)
    (hc : ∀ i, |preconditioner.mulVec (F midpoint) i| ≤ halfWidth/10)
    (hd : ∀ i j (x : Variables), x ∈ box →
      ∃ d : ℝ, |d| ≤ 1/100 ∧
        HasDerivAt (fun s => updateWith F (Function.update x j s) i) d (x j)) :
    ∃! x, IsRoot x := by
  obtain ⟨x,hx,hF,hu⟩ := Exact.Root.BoxContraction.exists_zero_and_unique F preconditioner
    midpoint halfWidth (halfWidth/10) (3/100)
    (by norm_num [halfWidth]) (by norm_num [halfWidth]) (by norm_num) (by norm_num)
    (by norm_num [halfWidth]) preconditioner_injective hc (update_lipschitz F hd)
  exact ⟨x,⟨hx,(same x hx).symm.trans hF⟩,fun y hy => hu y hy.1 ((same y hy.1).trans hy.2)⟩

end
end DiskCovering.N26.Root
