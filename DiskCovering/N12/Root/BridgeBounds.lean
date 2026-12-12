module

public import DiskCovering.N12.Root.BridgeKKT
public import DiskCovering.N12.Root.PolynomialBox
meta import DiskCovering.N12.Root.BridgeKKT
meta import DiskCovering.N12.Root.PolynomialBox

@[expose] public section
/-! Rational forward boxes from the original KKT cube.  These certify the
actual recovery denominators and the branch signs, independently of the
polynomial identity checks. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root.RootBridge

def forwardBounds (i : Fin 4) : Exact.Interval.Bounds :=
  match i.val with
  | 0 => ⟨(1541065506575528247624118414609181862769/2000000000000000000000000000000000000000 : ℚ), (7705327532877641238120592073045909313849/10000000000000000000000000000000000000000 : ℚ)⟩
  | 1 => ⟨(10650272863830821729407271871086528441569/5000000000000000000000000000000000000000 : ℚ), (21300545727661643458814543742173056883143/10000000000000000000000000000000000000000 : ℚ)⟩
  | 2 => ⟨(3001238479610596798457163762525383849991/2000000000000000000000000000000000000000 : ℚ), (15006192398052983992285818812626919249959/10000000000000000000000000000000000000000 : ℚ)⟩
  | _ => ⟨(13846466249270810295172676246283981611671/5000000000000000000000000000000000000000 : ℚ), (5538586499708324118069070498513592644669/2000000000000000000000000000000000000000 : ℚ)⟩

noncomputable def forwardVector (x : Params) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => parameterA x
  | 1 => parameterB x
  | 2 => parameterQ x
  | _ => parameterR x

theorem forwardBounds_sound {x : Params} (hb : RootBox x) :
    ∀ i, Exact.Interval.Contains (forwardBounds i) (forwardVector x i) := by
  have hR : Exact.Interval.Contains (forwardBounds 3) (parameterR x) := by
    simpa only [parameterR, one_div] using
      Exact.Interval.inv (by native_decide : Exact.Interval.CheckInv (kktBounds 0) (forwardBounds 3)) (hb 0)
  have hA : Exact.Interval.Contains (forwardBounds 0) (parameterA x) := by
    have hraw := Exact.Interval.mulBounds_contains (hb 3) hR
    have h := Exact.Interval.subset
      (by native_decide : Exact.Interval.CheckSubset
        (Exact.Interval.mulBounds (kktBounds 3) (forwardBounds 3)) (forwardBounds 0)) hraw
    simpa only [parameterA,parameterR,div_eq_mul_inv,one_mul] using h
  have hB : Exact.Interval.Contains (forwardBounds 1) (parameterB x) := by
    have hraw := Exact.Interval.mulBounds_contains (hb 2) hR
    have h := Exact.Interval.subset
      (by native_decide : Exact.Interval.CheckSubset
        (Exact.Interval.mulBounds (kktBounds 2) (forwardBounds 3)) (forwardBounds 1)) hraw
    simpa only [parameterB,parameterR,div_eq_mul_inv,one_mul] using h
  have hQ : Exact.Interval.Contains (forwardBounds 2) (parameterQ x) := by
    have hraw := Exact.Interval.mulBounds_contains
      (Exact.Interval.mulBounds_contains (Exact.Interval.mulBounds_contains (hb 6) (hb 1)) (hb 5)) hR
    have h := Exact.Interval.subset
      (by native_decide : Exact.Interval.CheckSubset
        (Exact.Interval.mulBounds
          (Exact.Interval.mulBounds (Exact.Interval.mulBounds (kktBounds 6) (kktBounds 1)) (kktBounds 5))
          (forwardBounds 3)) (forwardBounds 2)) hraw
    simpa only [parameterQ,parameterR,div_eq_mul_inv,one_mul] using h
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hQ
  · exact hR

def recoveryLExpr : DiskCovering.N12.Root.PolynomialBox.Expr 4 :=
  (.constant (1) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 0)*(.variable 0)*(.variable 3)*(.variable 3) + (.constant (-2) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 0)*(.variable 0)*(.variable 3) + (.constant (3) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 0)*(.variable 3)*(.variable 3) + (.constant (-5) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 0)*(.variable 3) + (.constant (-1) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 0) + (.constant (-2) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (-3) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (4) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 3)*(.variable 3) + (.constant (3) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 0)*(.variable 3) + (.constant (-6) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (-11) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (6) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 3)*(.variable 3) + (.constant (17) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0)*(.variable 3) + (.constant (6) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 0) + (.constant (1) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (-1) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (-8) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 3)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (-6) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 3)*(.variable 3)*(.variable 3) + (.constant (7) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 3)*(.variable 3) + (.constant (11) : DiskCovering.N12.Root.PolynomialBox.Expr 4)*(.variable 3) + (.constant (4) : DiskCovering.N12.Root.PolynomialBox.Expr 4)

theorem recoveryLExpr_binding (p : Fin 4 → ℝ) :
    PolynomialBox.Expr.eval recoveryLExpr p = L (p 0) (p 1) (p 2) (p 3) := by
  norm_num [recoveryLExpr,PolynomialBox.Expr.eval,L]
  ring

def recoveryLCheck : Bool := decide
  ((PolynomialBox.Expr.range recoveryLExpr forwardBounds).hi < 0)

theorem recoveryL_checked : recoveryLCheck = true := by native_decide

theorem forward_L_negative {x : Params} (hb : RootBox x) :
    L (parameterA x) (parameterB x) (parameterQ x) (parameterR x) < 0 := by
  have h := PolynomialBox.Expr.range_sound recoveryLExpr forwardBounds (forwardBounds_sound hb)
  have hu : ((PolynomialBox.Expr.range recoveryLExpr forwardBounds).hi : ℝ) < 0 := by
    exact_mod_cast (Bool.of_decide_true recoveryL_checked)
  have hh := h.2.trans_lt hu
  rw [recoveryLExpr_binding] at hh
  exact hh

theorem forward_H1_positive {x : Params} (hb : RootBox x) :
    0 < H1 (parameterA x) (parameterB x) (parameterQ x) (parameterR x) := by
  rw [h1_formula]
  have hp := forward_parameters_positive hb
  exact mul_pos (mul_pos (mul_pos (by norm_num) hp.2.2.2) hp.2.1)
    (by linarith [hp.1,hp.2.2.2])

theorem forward_F_Fa {x : Params} (hx : KKT x) (hb : RootBox x) :
    F (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 ∧
    Fa (parameterA x) (parameterB x) (parameterQ x) (parameterR x) = 0 := by
  have hr := (rootBox_positive hb 0).ne'
  exact F_and_Fa_of_singular (forward_f1 hx hr) (forward_f2 hx hr) (forward_f3 hx hr)
    (forward_jacobian_zero hx hb) (forward_L_negative hb).ne (forward_H1_positive hb).ne'

theorem forward_recovery {x : Params} (hx : KKT x) (hb : RootBox x) :
    parameterB x = -M (parameterA x) (parameterB x) (parameterQ x) (parameterR x) /
      L (parameterA x) (parameterB x) (parameterQ x) (parameterR x) ∧
    parameterQ x = -H0 (parameterA x) (parameterB x) (parameterQ x) (parameterR x) /
      H1 (parameterA x) (parameterB x) (parameterQ x) (parameterR x) := by
  have hr := (rootBox_positive hb 0).ne'
  obtain ⟨hh,hk,_⟩ := incidence_implies_eliminants
    (forward_f1 hx hr) (forward_f2 hx hr) (forward_f3 hx hr)
  have hid := linear_eliminants (parameterA x) (parameterB x) (parameterQ x) (parameterR x)
  rw [hid.1] at hh
  rw [hid.2] at hk
  constructor
  · apply (eq_div_iff (forward_L_negative hb).ne).mpr
    nlinarith only [hk]
  · apply (eq_div_iff (forward_H1_positive hb).ne').mpr
    nlinarith only [hh]

end DiskCovering.N12.Root.RootBridge
