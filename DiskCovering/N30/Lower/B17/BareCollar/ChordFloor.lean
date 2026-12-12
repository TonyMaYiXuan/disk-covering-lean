module

public import DiskCovering.N30.Lower.B17.FourDeep.Anchor
public import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
meta import DiskCovering.N30.Lower.B17.FourDeep.Anchor

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar.ChordFloor
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross dot)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.OwnerWindows DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def lower : ℚ := 335754718762/10^11
def charge (x : ℝ) := Real.sin x/2+(1-Real.cos x)/4

private theorem convex : ConvexOn ℝ (Set.Icc 0 (11/25:ℝ)) charge:=by
  let a (x : ℝ):=Real.cos x/2+Real.sin x/4
  let b (x : ℝ):= -Real.sin x/2+Real.cos x/4
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=a) (f'':=b) (convex_Icc _ _)
  · unfold charge;fun_prop
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    have hd : HasDerivAt charge (Real.cos x / 2 + (0 - -Real.sin x) / 4) x :=
      ((Real.hasDerivAt_sin x).div_const 2).add
        (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).div_const 4)
    have slope : Real.cos x / 2 + (0 - -Real.sin x) / 4 = a x := by
      dsimp only [a]
      ring
    exact slope ▸ hd
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    exact ((Real.hasDerivAt_cos x).div_const 2).add ((Real.hasDerivAt_sin x).div_const 4)
  · intro x hx
    have dom : x∈Set.Icc (0:ℝ) (11/25):=interior_subset hx
    dsimp only [b]
    nlinarith only [Real.sin_le dom.1,Real.one_sub_sq_div_two_le_cos (x:=x),dom.2,
      pow_le_pow_left₀ dom.1 dom.2 2]

private theorem circle :
    Exact.Interval.RationalTrig50.checkSinPi (2/17) ⟨0.36124166618715,1⟩=true ∧
    Exact.Interval.RationalTrig50.checkCosPi (2/17) ⟨0,0.93247222940436⟩=true:=by native_decide

theorem price {k : ℕ} (n : k=17) (g : Fin k→ℝ) (closed : ∑i,g i=2*Real.pi)
    (domain : ∀i,g i∈Set.Icc 0 (11/25)) : (lower:ℝ)≤∑i,charge (g i):=by
  have j:=convex.map_sum_le (t:=Finset.univ) (p:=g) (w:=fun _=>1/17)
    (fun _ _=>by norm_num) (by simp [n]) (fun i _=>domain i)
  simp only [smul_eq_mul,←Finset.mul_sum,closed] at j
  have s:=(Exact.Interval.RationalTrig50.checkSinPi_sound circle.1).1
  have c:=(Exact.Interval.RationalTrig50.checkCosPi_sound circle.2).2
  have rewrite : (1/17:ℝ)*(2*Real.pi)=Real.pi*(2/17):=by ring
  rw [rewrite] at j
  norm_num [charge,lower] at s c j ⊢
  linarith only [s,c,j]

theorem physical {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17) (hU : D.rho<upperRadius) :
    (lower : ℝ) ≤ ∑ i : Fin D.B,
      (cross (D.boundary.switch i) (D.boundary.switch (D.boundary.next i)) / 2 +
        (1 - dot (D.boundary.switch i) (D.boundary.switch (D.boundary.next i))) / 4) := by
  let g (i : Fin D.B):=2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.boundary.next i)
  have row (i : Fin D.B) :
      cross (D.boundary.switch i) (D.boundary.switch (D.boundary.next i))=Real.sin (g i) ∧
      dot (D.boundary.switch i) (D.boundary.switch (D.boundary.next i))=Real.cos (g i):=by
    let j:=D.boundary.next i
    rw [D.boundary.switch_eq_next_start i]
    change cross (boundaryPoint (D.boundary.turns j.castSucc)) (boundaryPoint (D.boundary.turns j.succ))=Real.sin (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) j) ∧
      dot (boundaryPoint (D.boundary.turns j.castSucc)) (boundaryPoint (D.boundary.turns j.succ))=Real.cos (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)
    unfold cross dot boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
    rw [mul_sub,Real.sin_sub,Real.cos_sub]
    constructor <;> ring
  have closed : (∑i,g i)=2*Real.pi:=by
    simp only [g,←Finset.mul_sum]
    simp_rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]
    rw [Equiv.sum_comp,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),mul_one]
  have cap (i : Fin D.B) : g i∈Set.Icc 0 (11/25):=by
    have lo:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (D.boundary.next i)
    have hi:=mul_le_mul_of_nonneg_left (actual_gap D hU (D.boundary.next i)).le (show 0≤2*Real.pi by positivity)
    dsimp only [g]
    refine ⟨by positivity,?_⟩
    norm_num [maxTurn] at hi
    linarith only [hi,Real.pi_lt_d6]
  calc
    (lower:ℝ)≤∑i,charge (g i):=price hb g closed cap
    _=_:=Finset.sum_congr rfl (fun i _=>by rw [charge,(row i).1,(row i).2])

end
end DiskCovering.N30.Lower.B17.BareCollar.ChordFloor
