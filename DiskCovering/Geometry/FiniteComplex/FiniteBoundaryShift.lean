module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Rotation of a finite boundary labelling, preserving the unwrapped
turn and the closing owner arc.  This is a relabelling of actual points,
with no rotation or reflection symmetry premise on those points. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

variable {b : ℕ}

def owner (start : Fin b) (i : ℕ) : Fin b :=
  ⟨(start.val+i)%b,Nat.mod_lt _ (Nat.zero_lt_of_lt start.isLt)⟩

def anchorTurn (start : Fin b) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  if start.val+i<b then t (start.val+i+1)
  else t (start.val+i+1-b)+1

theorem owner_zero (start : Fin b) : owner start 0=start := by
  apply Fin.ext
  simp [owner,Nat.mod_eq_of_lt start.isLt]

theorem owner_next (start : Fin b) (i : ℕ) :
    owner start (i+1)=finRotate b (owner start i) := by
  apply Fin.ext
  rw [finRotate_val]
  simp only [owner,Fin.val_mk,Nat.mod_add_mod]
  congr 1

theorem owner_mod (start : Fin b) (i : ℕ) : owner start (i%b)=owner start i := by
  apply Fin.ext
  simp only [owner,Fin.val_mk,Nat.add_mod_mod]

theorem anchorTurn_period (start : Fin b) (t : ℕ → ℝ) :
    anchorTurn start t b=anchorTurn start t 0+1 := by
  have hs := start.isLt
  simp only [anchorTurn,Nat.add_zero,hs,ite_true,
    show ¬start.val+b<b by omega,ite_false,show start.val+b+1-b=start.val+1 by omega]

theorem anchorTurn_step (start : Fin b) (t : ℕ → ℝ)
    (hperiod : t b=t 0+1) (i : Fin b) :
    anchorTurn start t (i.val+1)-anchorTurn start t i.val =
      t ((owner start (i.val+1)).val+1)-t (owner start (i.val+1)).val := by
  have hs := start.isLt
  have hi := i.isLt
  have hb : 0<b := Nat.zero_lt_of_lt hs
  by_cases hsmall : start.val+i.val+1<b
  · have hold : start.val+i.val<b := by omega
    simp only [anchorTurn,show start.val+(i.val+1)=start.val+i.val+1 by omega,
      hsmall,hold,ite_true,owner,Fin.val_mk,Nat.mod_eq_of_lt hsmall]
  · by_cases heq : start.val+i.val+1=b
    · have hold : start.val+i.val<b := by omega
      have hsnew : start.val+(i.val+1)=b := by omega
      simp only [anchorTurn,hold,ite_true,hsnew,lt_self_iff_false,ite_false,
        show b+1-b=1 by omega,heq,hperiod,owner,Fin.val_mk,Nat.mod_self,zero_add]
      ring
    · have hlarge : b<start.val+i.val+1 := by omega
      have hold : ¬start.val+i.val<b := by omega
      have hnew : ¬start.val+(i.val+1)<b := by omega
      have hrest : start.val+i.val+1-b<b := by omega
      have hmod : (start.val+(i.val+1))%b=start.val+i.val+1-b := by
        rw [show start.val+(i.val+1)=start.val+i.val+1 by omega,
          Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hrest]
      simp only [anchorTurn,hold,hnew,ite_false,owner,Fin.val_mk,hmod]
      rw [show start.val+(i.val+1)+1-b=(start.val+i.val+1-b)+1 by omega]
      ring

theorem anchorTurn_point (start : Fin b) (t : ℕ → ℝ) (i : ℕ) (hi : i<b) :
    boundaryPoint (anchorTurn start t i)=boundaryPoint (t ((owner start i).val+1)) := by
  have hs := start.isLt
  by_cases hsmall : start.val+i<b
  · simp only [anchorTurn,hsmall,ite_true,owner,Fin.val_mk,Nat.mod_eq_of_lt hsmall]
  · have hrest : start.val+i-b<b := by omega
    have hmod : (start.val+i)%b=start.val+i-b := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hrest]
    simp only [anchorTurn,hsmall,ite_false,owner,Fin.val_mk,hmod,boundaryPoint_period_one]
    rw [show start.val+i+1-b=(start.val+i-b)+1 by omega]

theorem anchorTurn_ordered (start : Fin b) (t : ℕ → ℝ)
    (hperiod : t b=t 0+1)
    (hmono : ∀ i j,i≤j → j≤b → t i≤t j) :
    ∀ i j,i≤j → j≤b → anchorTurn start t i≤anchorTurn start t j := by
  have hstep (k : ℕ) (hk : k<b) :
      anchorTurn start t k≤anchorTurn start t (k+1) := by
    have he := anchorTurn_step start t hperiod ⟨k,hk⟩
    have hg := hmono (owner start (k+1)).val ((owner start (k+1)).val+1)
      (by omega) (by have := (owner start (k+1)).isLt; omega)
    linarith
  intro i j
  induction j with
  | zero =>
      intro hij hj
      have hi : i=0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      intro hij hj
      by_cases he : i=j+1
      · subst i; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep j (by omega))

end DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift
