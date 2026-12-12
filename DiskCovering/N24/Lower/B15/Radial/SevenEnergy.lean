module

public import DiskCovering.N24.Lower.B15.Radial.SevenAnchorAngles
public import DiskCovering.N24.Lower.B15.Radial.SevenResponseData

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover radialProjectionAt radialProjectionAt_nonexpansive)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur DiskCovering.N24.Lower.B15.Radial.SevenResponseData
open scoped BigOperators Classical
noncomputable section

private theorem cast_net {E : Type} [Fintype E] (e : E → V × V) (w : E → ℕ) :
    realMatrix (net e w)=edgeNetwork e (fun i => (w i:ℝ)) := by
  funext i j
  simp only [realMatrix,net,edgeNetwork,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (e k).1 = (e k).2
  · simp only [ite_eq_left h, ite_eq_right (not_not_intro h), Nat.cast_zero]
  · simp only [ite_eq_right h, ite_eq_left h, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]

def responseEnergy (W : Port → Point) : ℝ :=
  (∑ q : Pair,(stiffness q:ℝ)*sqDist (W (pair q).1) (W (pair q).2))/(scale:ℝ)

/-- Ten pivot eliminations compare the total energy on the true twenty
rods with exactly the seventeen nonzero pair conductances. -/
theorem response_le {u : ℝ} (z : V → Point) (hr : ∀ e,sqDist (z (rod e).1) (z (rod e).2)≤u^2) :
    responseEnergy (fun i => z (anchor i))≤u^2 := by
  have ck := SevenResponseData.checked
  unfold SevenResponseData.check at ck
  cases h : runIndices order input with
  | none => simp [h] at ck
  | some W =>
    simp only [h] at ck
    have he : W=boundary := funext (fun i => funext (fun j => (of_decide_eq_true ck) i j))
    have bound := (runIndices_sound order input W well_formed h).2 z
    rw [he,input,boundary,cast_net,cast_net,networkEnergy_edgeNetwork,networkEnergy_edgeNetwork] at bound
    have hupper : weightedEnergy rod (fun e => (mass e:ℝ)) z≤(scale:ℝ)*u^2 := by
      unfold weightedEnergy
      calc
        _ ≤ ∑ e,(mass e:ℝ)*u^2 := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hr e) (Nat.cast_nonneg _))
        _ = _ := by rw [←Finset.sum_mul,←Nat.cast_sum,mass_sum]
    apply (div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).mpr
    simpa only [weightedEnergy,portPair,mul_comm (u^2) (scale:ℝ)] using bound.trans hupper

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

def SevenRods.position (Z : SevenRods D P) : V → Point :=
  let s := fun i => shell D P (Z.rim i)
  let w := fun i => witness D P (Z.rim i)
  (
  _root_.Matrix.vecCons (s 0) <|
  _root_.Matrix.vecCons (s 1) <|
  _root_.Matrix.vecCons (s 2) <|
  _root_.Matrix.vecCons (s 3) <|
  _root_.Matrix.vecCons (s 4) <|
  _root_.Matrix.vecCons (s 5) <|
  _root_.Matrix.vecCons (s 6) <|
  _root_.Matrix.vecCons (D.center Z.owner) <|
  _root_.Matrix.vecCons ((P.insideFace (Z.rim 6)).witness) <|
  _root_.Matrix.vecCons ((P.insideFace (Z.rim 2)).witness) <|
  _root_.Matrix.vecCons (w 0) <|
  _root_.Matrix.vecCons (w 1) <|
  _root_.Matrix.vecCons (w 2) <|
  _root_.Matrix.vecCons (w 3) <|
  _root_.Matrix.vecCons (w 4) <|
  _root_.Matrix.vecCons (w 5) <|
  _root_.Matrix.vecCons (w 6) <|
  _root_.Matrix.vecEmpty)

theorem SevenRods.position_anchor (Z : SevenRods D P) (i : Port) :
    Z.position D P (anchor i)=witness D P (Z.rim i) := by fin_cases i <;> rfl

theorem SevenRods.position_rod (Z : SevenRods D P) (e : Rod) :
    sqDist (Z.position D P (rod e).1) (Z.position D P (rod e).2) ≤ D.rho^2 := by
  obtain ⟨l0,l1,l2⟩ := Z.inner 6 (by decide)
  obtain ⟨r0,r1,r2⟩ := Z.inner 2 (by decide)
  fin_cases e
  · exact l0
  · exact l1
  · exact l2
  · exact r0
  · exact r1
  · exact r2
  · exact (Z.outer 0).1
  · exact (Z.outer 0).2
  · exact (Z.outer 1).1
  · exact (Z.outer 1).2
  · exact (Z.outer 2).1
  · exact (Z.outer 2).2
  · exact (Z.outer 3).1
  · exact (Z.outer 3).2
  · exact (Z.outer 4).1
  · exact (Z.outer 4).2
  · exact (Z.outer 5).1
  · exact (Z.outer 5).2
  · exact (Z.outer 6).1
  · exact (Z.outer 6).2

theorem SevenRods.energy (Z : SevenRods D P) :
    responseEnergy (fun i => witness D P (Z.rim i))≤D.rho^2 := by
  simpa only [Z.position_anchor D P] using response_le (Z.position D P) (Z.position_rod D P)

/-- Any common nonexpansive radial clipping on a positive circle preserves
every rod and the exact same seven-anchor Schur upper bound. -/
theorem SevenRods.projected_energy (Z : SevenRods D P) (L : ℝ) (hL : 0<L) :
    responseEnergy (fun i => radialProjectionAt L (witness D P (Z.rim i))) ≤ D.rho^2 := by
  have rods (e : Rod) := (radialProjectionAt_nonexpansive hL (Z.position D P (rod e).1)
    (Z.position D P (rod e).2)).trans (Z.position_rod D P e)
  simpa only [Z.position_anchor D P] using response_le (fun i => radialProjectionAt L (Z.position D P i)) rods

end
end DiskCovering.N24.Lower.B15.Radial
