module

public import DiskCovering.N27.Root.BoxData
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The actual eight-variable stationary root for 27 disks

The formulas here are the real interpretation of the offline certificate generator.
Coordinates are ordered (u,v,p,s,r,l0,l1,l2), with radius at index 4.
`IsRoot` includes the retained dyadic isolating box and all eight equations.
The derivative in the stationarity equations is an actual real derivative;
it is not an unverified table of proposed derivatives.
-/
namespace DiskCovering.N27
noncomputable section

namespace Chart

abbrev Vector := Root.Vector

def weightedDot (a b : Point) : ℝ := a.1*b.1 + 3*a.2*b.2
def weightedNorm (a : Point) : ℝ := weightedDot a a

def unit (t : ℝ) : Point := ((1-3*t*t)/(1+3*t*t), 2*t/(1+3*t*t))

def D (z : Vector) : ℝ := z 0*z 0 + z 0 + 1
def E (z : Vector) : ℝ := 1 + 3*z 1*z 1
def F (z : Vector) : ℝ := z 0*(z 0+2)/D z
def J (z : Vector) : ℝ := (z 0+2)/D z
def G (z : Vector) : ℝ := (1-F z)/2 + (1-3*z 1*z 1)/E z
def H (z : Vector) : ℝ := (F z-1)/2 + 2*z 1/E z
def outer (z : Vector) : ℝ := -F z-G z+3*H z

def P (z : Vector) : Point := (J z+(unit (z 2)).1, (unit (z 2)).2)
def direction (z : Vector) : Point := (G z-(P z).1, (P z).2-H z)
def K (z : Vector) : Point := (-outer z/2, -outer z/2)
def den (z : Vector) : ℝ := 1+2*z 4*(unit (z 3)).1+z 4*z 4

def qnum (z : Vector) : Point :=
  (1+2*z 4*(unit (z 3)).1+
      z 4*z 4*((unit (z 3)).1*(unit (z 3)).1-3*(unit (z 3)).2*(unit (z 3)).2),
   -2*z 4*(unit (z 3)).2*(1+z 4*(unit (z 3)).1))

def qd (z : Vector) : ℝ := weightedDot (qnum z) (direction z)
def kq (z : Vector) : ℝ := weightedDot (K z) (qnum z)
def kd (z : Vector) : ℝ := weightedDot (K z) (direction z)

def f1 (z : Vector) : ℝ :=
  (J z-G z)^2+3*H z*H z+2*(J z-G z)*(unit (z 2)).1-6*H z*(unit (z 2)).2

def f2 (z : Vector) : ℝ :=
  1+2*z 4*((unit (z 3)).1-(P z).1)+
    z 4*z 4*(weightedNorm (P z)-2*weightedDot (unit (z 3)) (P z))

def f3 (z : Vector) : ℝ :=
  den z*(1+z 4*z 4*(outer z*outer z-4*kd z)+(z 4)^4*(outer z*outer z-1))+
    2*z 4*(qd z-kq z)+
    2*(z 4)^3*(kq z+(outer z*outer z-1-2*kd z)*qd z)

def levels (z : Vector) : Fin 3 → ℝ := ![f1 z, f2 z, f3 z]

def chartIndex (j : Fin 5) : Fin 8 := ⟨j.val, by omega⟩
def multiplierIndex (k : Fin 3) : Fin 8 := ⟨k.val+5, by omega⟩

def partialDerivative (z : Vector) (k : Fin 3) (j : Fin 5) : ℝ :=
  deriv (fun t => levels (Function.update z (chartIndex j) t) k) (z (chartIndex j))

def stationary (z : Vector) (j : Fin 5) : ℝ :=
  (∑ k : Fin 3, z (multiplierIndex k)*partialDerivative z k j) - if j = 4 then 1 else 0

def system (z : Vector) : Vector :=
  ![f1 z, f2 z, f3 z, stationary z 0, stationary z 1,
    stationary z 2, stationary z 3, stationary z 4]

theorem D_pos (z : Vector) : 0 < D z := by
  dsimp [D]
  nlinarith [sq_nonneg (2*z 0+1)]

theorem E_pos (z : Vector) : 0 < E z := by
  dsimp [E]
  nlinarith [sq_nonneg (z 1)]

theorem unit_den_pos (t : ℝ) : 0 < 1+3*t*t := by
  nlinarith [sq_nonneg t]

theorem unit_norm (t : ℝ) : weightedNorm (unit t) = 1 := by
  have ht := ne_of_gt (unit_den_pos t)
  dsimp [weightedNorm, weightedDot, unit]
  field_simp [ht]
  ring

theorem system_zero_iff (z : Vector) :
    system z = 0 ↔ (∀ k, levels z k = 0) ∧ (∀ j, stationary z j = 0) := by
  constructor
  · intro h
    constructor
    · intro k
      fin_cases k
      all_goals first | exact congrFun h 0 | exact congrFun h 1 | exact congrFun h 2
    · intro j
      fin_cases j
      all_goals first | exact congrFun h 3 | exact congrFun h 4 | exact congrFun h 5 | exact congrFun h 6 | exact congrFun h 7
  · rintro ⟨hl,hs⟩
    ext i
    fin_cases i
    all_goals first | exact hl 0 | exact hl 1 | exact hl 2 | exact hs 0 | exact hs 1 | exact hs 2 | exact hs 3 | exact hs 4

end Chart

namespace Root

def IsRoot (z : Vector) : Prop := InBox z ∧ Chart.system z = 0

theorem IsRoot.mem {z : Vector} (hz : IsRoot z) : InBox z := hz.1
theorem IsRoot.zero {z : Vector} (hz : IsRoot z) : Chart.system z = 0 := hz.2

theorem IsRoot.levels_zero {z : Vector} (hz : IsRoot z) (k : Fin 3) :
    Chart.levels z k = 0 := ((Chart.system_zero_iff z).mp hz.2).1 k

theorem IsRoot.stationary_zero {z : Vector} (hz : IsRoot z) (j : Fin 5) :
    Chart.stationary z j = 0 := ((Chart.system_zero_iff z).mp hz.2).2 j

end Root

def radiusAt (z : Root.Vector) : ℝ := z 4

theorem radiusAt_pos {z : Root.Vector} (hz : Root.IsRoot z) : 0 < radiusAt z :=
  Root.radius_pos_of_mem hz.1

theorem radiusAt_lt_upperRadius {z : Root.Vector} (hz : Root.IsRoot z) :
    radiusAt z < upperRadius := (Root.radius_bounds_of_mem hz.1).2

end
end DiskCovering.N27
