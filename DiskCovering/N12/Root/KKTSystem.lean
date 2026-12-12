module

public import DiskCovering.Basic
public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Tactic

@[expose] public section

/-! The actual fourteen-variable polynomial system in
the offline certificate generator.

The order is `r,u,v,w,c,s,z,P,Q,S,A,B,C,D`.  These definitions contain
equations, not a claim that their common zero exists. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root

abbrev Params := Fin 14 → ℝ

noncomputable def kktResidual (x : Params) (i : Fin 14) : ℝ :=
  let r := x 0; let u := x 1; let v := x 2; let w := x 3
  let c := x 4; let s := x 5; let z := x 6
  let P := x 7; let Q := x 8; let S := x 9
  let A := x 10; let B := x 11; let C := x 12; let D := x 13
  match i.val with
  | 0 => c^2 + s^2 - 1
  | 1 => u^2 - 2*u*c + 1 - r^2
  | 2 => v^2 - v*c^2 + v*s^2 - 2*v*z*c*s + 1 - r^2
  | 3 => w - u^2 + r^2 + r
  | 4 => v^2 - 2*r*v - w*v + w^2 + w*r
  | 5 => z^2 - 3
  | 6 => 2*A*u*c - 2*A*w - 2*A*r - B*r
  | 7 => C*r - 2*D*v + 2*D*r + D*w
  | 8 => P*c^2 - P*s^2 + 2*P*z*c*s - 2*P*v - C*r
  | 9 => Q - S - A*w - A*r
  | 10 => S*c - S*u + Q*c - Q*u + A*w*c + A*r*c - A*u
  | 11 => B*r - 2*D*w + D*v - D*r
  | 12 => Q*u*s - P*v*z*c^2/2 + P*v*z*s^2/2 + P*v*c*s
  | _ => 6*P + 6*Q + 6*S + 6*A + 6*D + 3*B + 3*C - 1

def KKT (x : Params) : Prop := ∀ i, kktResidual x i = 0

theorem kkt_geometric {x : Params} (h : KKT x) :
    x 4^2 + x 5^2 = 1 ∧
    x 1^2 - 2*x 1*x 4 + 1 - x 0^2 = 0 ∧
    x 2^2 - x 2*(x 4^2 - x 5^2 + 2*x 6*x 4*x 5) + 1 - x 0^2 = 0 ∧
    x 3 - x 1^2 + x 0^2 + x 0 = 0 ∧
    x 2^2 - (2*x 0 + x 3)*x 2 + x 3*(x 3 + x 0) = 0 ∧
    x 6^2 = 3 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  norm_num [kktResidual] at h0 h1 h2 h3 h4 h5
  refine ⟨by linarith, h1, ?_, h3, ?_, by linarith⟩
  · nlinarith only [h2]
  · nlinarith only [h4]

theorem kkt_weight_normalization {x : Params} (h : KKT x) :
    6*(x 7 + x 8 + x 9 + x 10 + x 13) + 3*(x 11 + x 12) = 1 := by
  have h13 := h 13
  norm_num [kktResidual] at h13
  linarith only [h13]

theorem kkt_coordinate_relation {x : Params} (h : KKT x) :
    2*x 1*x 4 = 1 + x 3 + x 0 := by
  have h1 := h 1; have h3 := h 3
  norm_num [kktResidual] at h1 h3
  linarith only [h1,h3]

end DiskCovering.N12.Root
