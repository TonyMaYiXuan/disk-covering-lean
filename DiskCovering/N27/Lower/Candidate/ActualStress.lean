module

public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.Candidate.Stress.Bundle01
public import DiskCovering.N27.Lower.Candidate.Bundle01
public import DiskCovering.N27.Lower.Candidate.Blocks.Bundle00

@[expose] public section

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
namespace DiskCovering.N27.Lower.Candidate.ActualStress
open Root (radiusAt)
open Upper (centersAt)
open DiskCovering.Energy.Graph (divergence weightedForce)
open DiskCovering.Geometry.Basic (cross vsmul vsub)
open Stress.Upper.StressChart
open scoped BigOperators Matrix

def rodOrbit : Rod → Fin 17
  | .inl (i,j) => (![![12, 12], ![13, 14], ![15, 16], ![16, 15], ![14, 13], ![12, 12], ![13, 14], ![15, 16], ![16, 15], ![14, 13], ![12, 12], ![13, 14], ![15, 16], ![16, 15], ![14, 13]] : Anchor → Fin 2 → Fin 17) i j
  | .inr (f,j) => ((fun | 0 => ![0, 2, 1] | 1 => ![3, 4, 5] | 2 => ![0, 2, 1] | 3 => ![3, 5, 4] | 4 => ![6, 7, 7] | 5 => ![2, 0, 1] | 6 => ![3, 4, 5] | 7 => ![0, 2, 1] | 8 => ![3, 5, 4] | 9 => ![6, 7, 7] | 10 => ![2, 0, 1] | 11 => ![3, 4, 5] | 12 => ![0, 2, 1] | 13 => ![3, 5, 4] | 14 => ![6, 7, 7] | 15 => ![8, 8, 9] | 16 => ![8, 8, 9] | 17 => ![10, 11, 11] | 18 => ![8, 8, 9] | 19 => ![10, 11, 11] | _ => ![10, 11, 11]) : Face → Fin 3 → Fin 17) f j

def orbitCard : Fin 17 → ℕ := (fun | 0 => 6 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 6 | 6 => 3 | 7 => 6 | 8 => 6 | 9 => 3 | 10 => 3 | 11 => 6 | 12 => 6 | 13 => 6 | 14 => 6 | 15 => 6 | _ => 6)

noncomputable def distribute (q : Fin 17 → ℝ) (e : Rod) : ℝ := q (rodOrbit e)/(orbitCard (rodOrbit e) : ℝ)

noncomputable def weight (z : Root.Vector) (hz : Root.IsRoot z) : Rod → ℝ := distribute (orbitWeight z hz)

theorem orbitCard_pos (i : Fin 17) : (0 : ℝ) < orbitCard i := by
  fin_cases i <;> norm_num [orbitCard]

theorem distribute_sum (q : Fin 17 → ℝ) : ∑ e, distribute q e = ∑ i, q i := by
  simp only [distribute,rodOrbit,orbitCard,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    Fin.reduceSucc,Matrix.cons_val]
  norm_num
  ring

theorem positive (z : Root.Vector) (hz : Root.IsRoot z) (e : Rod) : 0 < weight z hz e :=
  div_pos (orbitWeight_positive z hz (rodOrbit e)) (orbitCard_pos (rodOrbit e))

theorem normalized (z : Root.Vector) (hz : Root.IsRoot z) : ∑ e, weight z hz e = 1 := by
  rw [weight,distribute_sum,orbitWeight_sum]

def weightBounds (e : Rod) : Exact.Interval.Bounds :=
  ⟨(orbitWeightBounds (rodOrbit e)).lo/(orbitCard (rodOrbit e) : ℚ),
   (orbitWeightBounds (rodOrbit e)).hi/(orbitCard (rodOrbit e) : ℚ)⟩

theorem weight_enclosed (z : Root.Vector) (hz : Root.IsRoot z) (e : Rod) :
    Exact.Interval.Contains (weightBounds e) (weight z hz e) := by
  have hc : Exact.Interval.CheckMul (orbitWeightBounds (rodOrbit e))
      ⟨1/(orbitCard (rodOrbit e) : ℚ),1/(orbitCard (rodOrbit e) : ℚ)⟩
      (weightBounds e) := by
    rcases e with ⟨i,j⟩ | ⟨f,j⟩
    · fin_cases i <;> fin_cases j <;> decide +kernel
    · fin_cases f <;> fin_cases j <;> decide +kernel
  have h := Exact.Interval.mul hc (orbitWeight_enclosed z hz (rodOrbit e))
    (Exact.Interval.constant (1/(orbitCard (rodOrbit e) : ℚ)))
  simpa [weight,distribute,div_eq_mul_inv] using h

noncomputable def fixedWeightedPositions (x : Ambient) : Vertex → Point
  | .inl i => (![(((1 : ℝ)*(1)),0), (((1 : ℝ)*(x 16)),((-1 : ℝ)*(x 17))), (((1 : ℝ)*(x 18)),((1 : ℝ)*(x 19))), ((((-1/2) : ℝ)*(x 18) + ((3/2) : ℝ)*(x 19)),(((1/2) : ℝ)*(x 18) + ((1/2) : ℝ)*(x 19))), ((((-1/2) : ℝ)*(x 16) + ((-3/2) : ℝ)*(x 17)),(((1/2) : ℝ)*(x 16) + ((-1/2) : ℝ)*(x 17))), ((((-1/2) : ℝ)*(1)),(((1/2) : ℝ)*(1))), ((((-1/2) : ℝ)*(x 16) + ((3/2) : ℝ)*(x 17)),(((1/2) : ℝ)*(x 16) + ((1/2) : ℝ)*(x 17))), ((((-1/2) : ℝ)*(x 18) + ((-3/2) : ℝ)*(x 19)),(((1/2) : ℝ)*(x 18) + ((-1/2) : ℝ)*(x 19))), ((((-1/2) : ℝ)*(x 18) + ((-3/2) : ℝ)*(x 19)),(((-1/2) : ℝ)*(x 18) + ((1/2) : ℝ)*(x 19))), ((((-1/2) : ℝ)*(x 16) + ((3/2) : ℝ)*(x 17)),(((-1/2) : ℝ)*(x 16) + ((-1/2) : ℝ)*(x 17))), ((((-1/2) : ℝ)*(1)),(((-1/2) : ℝ)*(1))), ((((-1/2) : ℝ)*(x 16) + ((-3/2) : ℝ)*(x 17)),(((-1/2) : ℝ)*(x 16) + ((1/2) : ℝ)*(x 17))), ((((-1/2) : ℝ)*(x 18) + ((3/2) : ℝ)*(x 19)),(((-1/2) : ℝ)*(x 18) + ((-1/2) : ℝ)*(x 19))), (((1 : ℝ)*(x 18)),((-1 : ℝ)*(x 19))), (((1 : ℝ)*(x 16)),((1 : ℝ)*(x 17)))] : Anchor → Point) i
  | .inr (.inl i) => ((fun | 0 => (((1 : ℝ)*(x 0)),((1 : ℝ)*(x 1))) | 1 => (((1 : ℝ)*(x 0)),((-1 : ℝ)*(x 1))) | 2 => (((1 : ℝ)*(x 2)),((1 : ℝ)*(x 3))) | 3 => ((((-1/2) : ℝ)*(x 4)),(((-1/2) : ℝ)*(x 4))) | 4 => ((((-1/2) : ℝ)*(x 2) + ((3/2) : ℝ)*(x 3)),(((1/2) : ℝ)*(x 2) + ((1/2) : ℝ)*(x 3))) | 5 => ((((-1/2) : ℝ)*(x 0) + ((-3/2) : ℝ)*(x 1)),(((1/2) : ℝ)*(x 0) + ((-1/2) : ℝ)*(x 1))) | 6 => ((((-1/2) : ℝ)*(x 0) + ((3/2) : ℝ)*(x 1)),(((1/2) : ℝ)*(x 0) + ((1/2) : ℝ)*(x 1))) | 7 => ((((-1/2) : ℝ)*(x 2) + ((-3/2) : ℝ)*(x 3)),(((1/2) : ℝ)*(x 2) + ((-1/2) : ℝ)*(x 3))) | 8 => (((1 : ℝ)*(x 4)),0) | 9 => ((((-1/2) : ℝ)*(x 2) + ((-3/2) : ℝ)*(x 3)),(((-1/2) : ℝ)*(x 2) + ((1/2) : ℝ)*(x 3))) | 10 => ((((-1/2) : ℝ)*(x 0) + ((3/2) : ℝ)*(x 1)),(((-1/2) : ℝ)*(x 0) + ((-1/2) : ℝ)*(x 1))) | 11 => ((((-1/2) : ℝ)*(x 0) + ((-3/2) : ℝ)*(x 1)),(((-1/2) : ℝ)*(x 0) + ((1/2) : ℝ)*(x 1))) | 12 => ((((-1/2) : ℝ)*(x 2) + ((3/2) : ℝ)*(x 3)),(((-1/2) : ℝ)*(x 2) + ((-1/2) : ℝ)*(x 3))) | 13 => ((((-1/2) : ℝ)*(x 4)),(((1/2) : ℝ)*(x 4))) | 14 => (((1 : ℝ)*(x 2)),((-1 : ℝ)*(x 3))) | 15 => ((((-1/2) : ℝ)*(x 5)),(((1/2) : ℝ)*(x 5))) | 16 => ((((-1/2) : ℝ)*(x 5)),(((-1/2) : ℝ)*(x 5))) | 17 => (((1 : ℝ)*(x 5)),0) | 18 => (((1 : ℝ)*(x 6)),((1 : ℝ)*(x 7))) | 19 => (((1 : ℝ)*(x 8)),0) | 20 => (((1 : ℝ)*(x 6)),((-1 : ℝ)*(x 7))) | 21 => ((((-1/2) : ℝ)*(x 6) + ((-3/2) : ℝ)*(x 7)),(((1/2) : ℝ)*(x 6) + ((-1/2) : ℝ)*(x 7))) | 22 => ((((-1/2) : ℝ)*(x 8)),(((1/2) : ℝ)*(x 8))) | 23 => ((((-1/2) : ℝ)*(x 6) + ((3/2) : ℝ)*(x 7)),(((1/2) : ℝ)*(x 6) + ((1/2) : ℝ)*(x 7))) | 24 => ((((-1/2) : ℝ)*(x 6) + ((3/2) : ℝ)*(x 7)),(((-1/2) : ℝ)*(x 6) + ((-1/2) : ℝ)*(x 7))) | 25 => ((((-1/2) : ℝ)*(x 8)),(((-1/2) : ℝ)*(x 8))) | _ => ((((-1/2) : ℝ)*(x 6) + ((-3/2) : ℝ)*(x 7)),(((-1/2) : ℝ)*(x 6) + ((1/2) : ℝ)*(x 7)))) : Center → Point) i
  | .inr (.inr f) => ((fun | 0 => (((1 : ℝ)*(x 9)),((1 : ℝ)*(x 10))) | 1 => (((1 : ℝ)*(x 11)),((1 : ℝ)*(x 12))) | 2 => (((1 : ℝ)*(x 9)),((-1 : ℝ)*(x 10))) | 3 => (((1 : ℝ)*(x 11)),((-1 : ℝ)*(x 12))) | 4 => ((((-1/2) : ℝ)*(x 13)),(((-1/2) : ℝ)*(x 13))) | 5 => ((((-1/2) : ℝ)*(x 9) + ((-3/2) : ℝ)*(x 10)),(((1/2) : ℝ)*(x 9) + ((-1/2) : ℝ)*(x 10))) | 6 => ((((-1/2) : ℝ)*(x 11) + ((-3/2) : ℝ)*(x 12)),(((1/2) : ℝ)*(x 11) + ((-1/2) : ℝ)*(x 12))) | 7 => ((((-1/2) : ℝ)*(x 9) + ((3/2) : ℝ)*(x 10)),(((1/2) : ℝ)*(x 9) + ((1/2) : ℝ)*(x 10))) | 8 => ((((-1/2) : ℝ)*(x 11) + ((3/2) : ℝ)*(x 12)),(((1/2) : ℝ)*(x 11) + ((1/2) : ℝ)*(x 12))) | 9 => (((1 : ℝ)*(x 13)),0) | 10 => ((((-1/2) : ℝ)*(x 9) + ((3/2) : ℝ)*(x 10)),(((-1/2) : ℝ)*(x 9) + ((-1/2) : ℝ)*(x 10))) | 11 => ((((-1/2) : ℝ)*(x 11) + ((3/2) : ℝ)*(x 12)),(((-1/2) : ℝ)*(x 11) + ((-1/2) : ℝ)*(x 12))) | 12 => ((((-1/2) : ℝ)*(x 9) + ((-3/2) : ℝ)*(x 10)),(((-1/2) : ℝ)*(x 9) + ((1/2) : ℝ)*(x 10))) | 13 => ((((-1/2) : ℝ)*(x 11) + ((-3/2) : ℝ)*(x 12)),(((-1/2) : ℝ)*(x 11) + ((1/2) : ℝ)*(x 12))) | 14 => ((((-1/2) : ℝ)*(x 13)),(((1/2) : ℝ)*(x 13))) | 15 => (((1 : ℝ)*(x 14)),0) | 16 => ((((-1/2) : ℝ)*(x 14)),(((-1/2) : ℝ)*(x 14))) | 17 => ((((1/2) : ℝ)*(x 15)),(((-1/2) : ℝ)*(x 15))) | 18 => ((((-1/2) : ℝ)*(x 14)),(((1/2) : ℝ)*(x 14))) | 19 => ((((1/2) : ℝ)*(x 15)),(((1/2) : ℝ)*(x 15))) | _ => (((-1 : ℝ)*(x 15)),0)) : Face → Point) f

noncomputable def fixedPositions (x : Ambient) (v : Vertex) : Point := Upper.Configuration.toPlane (fixedWeightedPositions x v)

theorem root_position (z : Root.Vector) :
    fixedPositions (chartMap z) = (rootRealization z).position := by
  funext v
  rcases v with i | (i | f)
  · fin_cases i <;> apply Prod.ext <;>
      simp [fixedPositions,fixedWeightedPositions,Upper.Configuration.toPlane,
        chartMap,rootRealization,DiskCovering.N27.Lower.Candidate.Realization.position,Upper.anchorsAt,
        Upper.weightedAnchors,Upper.anchorSeed,Upper.act]
  · fin_cases i <;> apply Prod.ext <;>
      simp [fixedPositions,fixedWeightedPositions,Upper.Configuration.toPlane,
        chartMap,rootRealization,DiskCovering.N27.Lower.Candidate.Realization.position,centersAt,
        Upper.Configuration.weightedCenters]
  · fin_cases f <;> apply Prod.ext <;>
      simp [fixedPositions,fixedWeightedPositions,Upper.Configuration.toPlane,
        chartMap,rootRealization,DiskCovering.N27.Lower.Candidate.Realization.position,Upper.witnessesAt,
        Upper.weightedWitnesses,Upper.representativeWitness,Upper.act,upperFace] <;> ring

noncomputable def rodGradient (x : Ambient) (q : Fin 17 → ℝ) (j : Fin 20) : ℝ :=
  ∑ i : Fin 17, q i*gradient x ⟨i.val,by omega⟩ ⟨j.val,by omega⟩

/-- Resolve each gradient column once before using it in vertex force identities. -/
private theorem rodGradient_values (x : Ambient) (q : Fin 17 → ℝ) :
    rodGradient x q = (fun | 0 => q 0 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0))) + (q 3 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0))) + (q 12 * (((-2 : ℝ)*((-1 : ℝ)*x 0 + (1 : ℝ)))) + q 13 * (((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0))))) | 1 => q 0 * (((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1))) + (q 3 * (((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1))) + (q 12 * (((-6 : ℝ)*((-1 : ℝ)*x 1))) + q 13 * (((-6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1))))) | 2 => q 2 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2))) + (q 14 * (((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2))) + q 15 * (((-2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2)))) | 3 => q 2 * (((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3))) + (q 14 * (((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3))) + q 15 * (((-6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3)))) | 4 => q 6 * (((1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4))) + q 16 * (((1 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4))) | 5 => q 8 * (((1 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 5))) + q 10 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5))) | 6 => q 1 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6))) + (q 4 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6))) + (q 7 * (((-2 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6))) + q 11 * (((-2 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6))))) | 7 => q 1 * (((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7))) + (q 4 * (((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7))) + (q 7 * (((6 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7))) + q 11 * (((-6 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7))))) | 8 => q 5 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8))) + q 9 * (((-2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8))) | 9 => q 0 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0))) + (q 1 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6))) + q 2 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2)))) | 10 => q 0 * (((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1))) + (q 1 * (((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7))) + q 2 * (((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3)))) | 11 => q 3 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0))) + (q 4 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6))) + q 5 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8)))) | 12 => q 3 * (((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1))) + (q 4 * (((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7))) + q 5 * (((6 : ℝ)*((1 : ℝ)*x 12)))) | 13 => q 6 * (((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4))) + q 7 * (((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7))) | 14 => q 8 * (((2 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5))) + q 9 * (((2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8))) | 15 => q 10 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5))) + q 11 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7))) | 16 => q 13 * (((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0))) + q 14 * (((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2))) | 17 => q 13 * (((6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1))) + q 14 * (((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3))) | 18 => q 15 * (((2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2))) + q 16 * (((2 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4))) | _ => q 15 * (((6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3))) + q 16 * (((6 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4)))) := by
  funext j
  fin_cases j
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0))) + (q 1 * (0) + (q 2 * (0) +
      (q 3 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0))) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) + (q 7 * (0) +
      (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (((-2 : ℝ)*((-1 : ℝ)*x 0 + (1 : ℝ)))) +
      (q 13 * (((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0))) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) +
      (0)))))))))))))))))) =
      q 0 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0))) + (q 3 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0))) + (q 12 * (((-2 : ℝ)*((-1 : ℝ)*x 0 + (1 : ℝ)))) + q 13 * (((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0)))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1))) + (q 1 * (0) + (q 2 * (0) +
      (q 3 * (((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1))) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) + (q 7 * (0) +
      (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (((-6 : ℝ)*((-1 : ℝ)*x 1))) +
      (q 13 * (((-6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1))) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) +
      (0)))))))))))))))))) =
      q 0 * (((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1))) + (q 3 * (((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1))) + (q 12 * (((-6 : ℝ)*((-1 : ℝ)*x 1))) + q 13 * (((-6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1)))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2))) + (q 3 * (0) +
      (q 4 * (0) + (q 5 * (0) + (q 6 * (0) + (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) +
      (q 11 * (0) + (q 12 * (0) + (q 13 * (0) + (q 14 * (((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2))) +
      (q 15 * (((-2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2))) + (q 16 * (0) + (0)))))))))))))))))) =
      q 2 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2))) + (q 14 * (((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2))) + q 15 * (((-2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3))) + (q 3 * (0) +
      (q 4 * (0) + (q 5 * (0) + (q 6 * (0) + (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) +
      (q 11 * (0) + (q 12 * (0) + (q 13 * (0) + (q 14 * (((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3))) +
      (q 15 * (((-6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3))) + (q 16 * (0) + (0)))))))))))))))))) =
      q 2 * (((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3))) + (q 14 * (((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3))) + q 15 * (((-6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) +
      (q 6 * (((1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) +
      (3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4))) + (q 7 * (0) + (q 8 * (0) + (q 9 * (0) +
      (q 10 * (0) + (q 11 * (0) + (q 12 * (0) + (q 13 * (0) + (q 14 * (0) + (q 15 * (0) +
      (q 16 * (((1 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4))) +
      (0)))))))))))))))))) =
      q 6 * (((1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4))) + q 16 * (((1 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (((1 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 5))) +
      (q 9 * (0) + (q 10 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) +
      (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5))) + (q 11 * (0) + (q 12 * (0) + (q 13 * (0) +
      (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 8 * (((1 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 5))) + q 10 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6))) + (q 2 * (0) + (q 3 * (0) +
      (q 4 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6))) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (((-2 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6))) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) +
      (q 11 * (((-2 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6))) + (q 12 * (0) + (q 13 * (0) + (q 14 * (0) +
      (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 1 * (((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6))) + (q 4 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6))) + (q 7 * (((-2 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6))) + q 11 * (((-2 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6)))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7))) + (q 2 * (0) + (q 3 * (0) +
      (q 4 * (((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7))) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (((6 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7))) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) +
      (q 11 * (((-6 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7))) + (q 12 * (0) + (q 13 * (0) + (q 14 * (0) +
      (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 1 * (((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7))) + (q 4 * (((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7))) + (q 7 * (((6 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7))) + q 11 * (((-6 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7)))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) +
      (q 5 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8))) + (q 6 * (0) + (q 7 * (0) + (q 8 * (0) +
      (q 9 * (((-2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8))) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) +
      (q 13 * (0) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 5 * (((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8))) + q 9 * (((-2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0))) + (q 1 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6))) +
      (q 2 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2))) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) + (q 13 * (0) +
      (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 0 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0))) + (q 1 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6))) + q 2 * (((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2))))
    simp only [mul_zero, add_zero]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1))) +
      (q 1 * (((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7))) + (q 2 * (((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3))) +
      (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) + (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) +
      (q 11 * (0) + (q 12 * (0) + (q 13 * (0) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) +
      (0)))))))))))))))))) =
      q 0 * (((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1))) + (q 1 * (((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7))) + q 2 * (((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3))))
    simp only [mul_zero, add_zero]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0))) +
      (q 4 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6))) + (q 5 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8))) +
      (q 6 * (0) + (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) +
      (q 13 * (0) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 3 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0))) + (q 4 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6))) + q 5 * (((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1))) +
      (q 4 * (((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7))) + (q 5 * (((6 : ℝ)*((1 : ℝ)*x 12))) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) + (q 13 * (0) +
      (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 3 * (((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1))) + (q 4 * (((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7))) + q 5 * (((6 : ℝ)*((1 : ℝ)*x 12))))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) +
      (q 6 * (((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) +
      (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4))) +
      (q 7 * (((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6) +
      (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7))) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) +
      (q 12 * (0) + (q 13 * (0) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 6 * (((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4))) + q 7 * (((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (((2 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5))) +
      (q 9 * (((2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8))) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) +
      (q 13 * (0) + (q 14 * (0) + (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 8 * (((2 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5))) + q 9 * (((2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) +
      (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5))) +
      (q 11 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6) +
      (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7))) + (q 12 * (0) + (q 13 * (0) + (q 14 * (0) +
      (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 10 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5))) + q 11 * (((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) +
      (q 13 * (((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0))) + (q 14 * (((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2))) +
      (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 13 * (((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0))) + q 14 * (((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) +
      (q 13 * (((6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1))) + (q 14 * (((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3))) +
      (q 15 * (0) + (q 16 * (0) + (0)))))))))))))))))) =
      q 13 * (((6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1))) + q 14 * (((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) + (q 13 * (0) +
      (q 14 * (0) + (q 15 * (((2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2))) +
      (q 16 * (((2 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4))) + (0)))))))))))))))))) =
      q 15 * (((2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2))) + q 16 * (((2 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4)))
    simp only [mul_zero, add_zero, zero_add]
  · simp only [rodGradient, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (q 0 * (0) + (q 1 * (0) + (q 2 * (0) + (q 3 * (0) + (q 4 * (0) + (q 5 * (0) + (q 6 * (0) +
      (q 7 * (0) + (q 8 * (0) + (q 9 * (0) + (q 10 * (0) + (q 11 * (0) + (q 12 * (0) + (q 13 * (0) +
      (q 14 * (0) + (q 15 * (((6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3))) +
      (q 16 * (((6 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4))) + (0)))))))))))))))))) =
      q 15 * (((6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3))) + q 16 * (((6 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4)))
    simp only [mul_zero, add_zero, zero_add]

noncomputable def force (p : Vertex → Point) (w : Rod → ℝ) (v : Vertex) : Point :=
  divergence (fun e => (endpoints e).1) (fun e => (endpoints e).2)
    (weightedForce endpoints w p) v

noncomputable def decodeFree (d : Fin 16 → ℝ) : Center ⊕ Face → Point
  | .inl i => ((fun | 0 => ((((1/12) : ℝ)*(d 0)),(((1/36) : ℝ)*(d 1))) | 1 => ((((1/12) : ℝ)*(d 0)),(((-1/36) : ℝ)*(d 1))) | 2 => ((((1/12) : ℝ)*(d 2)),(((1/36) : ℝ)*(d 3))) | 3 => ((((-1/12) : ℝ)*(d 4)),(((-1/12) : ℝ)*(d 4))) | 4 => ((((-1/24) : ℝ)*(d 2) + ((1/24) : ℝ)*(d 3)),(((1/24) : ℝ)*(d 2) + ((1/72) : ℝ)*(d 3))) | 5 => ((((-1/24) : ℝ)*(d 0) + ((-1/24) : ℝ)*(d 1)),(((1/24) : ℝ)*(d 0) + ((-1/72) : ℝ)*(d 1))) | 6 => ((((-1/24) : ℝ)*(d 0) + ((1/24) : ℝ)*(d 1)),(((1/24) : ℝ)*(d 0) + ((1/72) : ℝ)*(d 1))) | 7 => ((((-1/24) : ℝ)*(d 2) + ((-1/24) : ℝ)*(d 3)),(((1/24) : ℝ)*(d 2) + ((-1/72) : ℝ)*(d 3))) | 8 => ((((1/6) : ℝ)*(d 4)),0) | 9 => ((((-1/24) : ℝ)*(d 2) + ((-1/24) : ℝ)*(d 3)),(((-1/24) : ℝ)*(d 2) + ((1/72) : ℝ)*(d 3))) | 10 => ((((-1/24) : ℝ)*(d 0) + ((1/24) : ℝ)*(d 1)),(((-1/24) : ℝ)*(d 0) + ((-1/72) : ℝ)*(d 1))) | 11 => ((((-1/24) : ℝ)*(d 0) + ((-1/24) : ℝ)*(d 1)),(((-1/24) : ℝ)*(d 0) + ((1/72) : ℝ)*(d 1))) | 12 => ((((-1/24) : ℝ)*(d 2) + ((1/24) : ℝ)*(d 3)),(((-1/24) : ℝ)*(d 2) + ((-1/72) : ℝ)*(d 3))) | 13 => ((((-1/12) : ℝ)*(d 4)),(((1/12) : ℝ)*(d 4))) | 14 => ((((1/12) : ℝ)*(d 2)),(((-1/36) : ℝ)*(d 3))) | 15 => ((((-1/12) : ℝ)*(d 5)),(((1/12) : ℝ)*(d 5))) | 16 => ((((-1/12) : ℝ)*(d 5)),(((-1/12) : ℝ)*(d 5))) | 17 => ((((1/6) : ℝ)*(d 5)),0) | 18 => ((((1/12) : ℝ)*(d 6)),(((1/36) : ℝ)*(d 7))) | 19 => ((((1/6) : ℝ)*(d 8)),0) | 20 => ((((1/12) : ℝ)*(d 6)),(((-1/36) : ℝ)*(d 7))) | 21 => ((((-1/24) : ℝ)*(d 6) + ((-1/24) : ℝ)*(d 7)),(((1/24) : ℝ)*(d 6) + ((-1/72) : ℝ)*(d 7))) | 22 => ((((-1/12) : ℝ)*(d 8)),(((1/12) : ℝ)*(d 8))) | 23 => ((((-1/24) : ℝ)*(d 6) + ((1/24) : ℝ)*(d 7)),(((1/24) : ℝ)*(d 6) + ((1/72) : ℝ)*(d 7))) | 24 => ((((-1/24) : ℝ)*(d 6) + ((1/24) : ℝ)*(d 7)),(((-1/24) : ℝ)*(d 6) + ((-1/72) : ℝ)*(d 7))) | 25 => ((((-1/12) : ℝ)*(d 8)),(((-1/12) : ℝ)*(d 8))) | _ => ((((-1/24) : ℝ)*(d 6) + ((-1/24) : ℝ)*(d 7)),(((-1/24) : ℝ)*(d 6) + ((1/72) : ℝ)*(d 7)))) : Center → Point) i
  | .inr f => ((fun | 0 => ((((1/12) : ℝ)*(d 9)),(((1/36) : ℝ)*(d 10))) | 1 => ((((1/12) : ℝ)*(d 11)),(((1/36) : ℝ)*(d 12))) | 2 => ((((1/12) : ℝ)*(d 9)),(((-1/36) : ℝ)*(d 10))) | 3 => ((((1/12) : ℝ)*(d 11)),(((-1/36) : ℝ)*(d 12))) | 4 => ((((-1/12) : ℝ)*(d 13)),(((-1/12) : ℝ)*(d 13))) | 5 => ((((-1/24) : ℝ)*(d 9) + ((-1/24) : ℝ)*(d 10)),(((1/24) : ℝ)*(d 9) + ((-1/72) : ℝ)*(d 10))) | 6 => ((((-1/24) : ℝ)*(d 11) + ((-1/24) : ℝ)*(d 12)),(((1/24) : ℝ)*(d 11) + ((-1/72) : ℝ)*(d 12))) | 7 => ((((-1/24) : ℝ)*(d 9) + ((1/24) : ℝ)*(d 10)),(((1/24) : ℝ)*(d 9) + ((1/72) : ℝ)*(d 10))) | 8 => ((((-1/24) : ℝ)*(d 11) + ((1/24) : ℝ)*(d 12)),(((1/24) : ℝ)*(d 11) + ((1/72) : ℝ)*(d 12))) | 9 => ((((1/6) : ℝ)*(d 13)),0) | 10 => ((((-1/24) : ℝ)*(d 9) + ((1/24) : ℝ)*(d 10)),(((-1/24) : ℝ)*(d 9) + ((-1/72) : ℝ)*(d 10))) | 11 => ((((-1/24) : ℝ)*(d 11) + ((1/24) : ℝ)*(d 12)),(((-1/24) : ℝ)*(d 11) + ((-1/72) : ℝ)*(d 12))) | 12 => ((((-1/24) : ℝ)*(d 9) + ((-1/24) : ℝ)*(d 10)),(((-1/24) : ℝ)*(d 9) + ((1/72) : ℝ)*(d 10))) | 13 => ((((-1/24) : ℝ)*(d 11) + ((-1/24) : ℝ)*(d 12)),(((-1/24) : ℝ)*(d 11) + ((1/72) : ℝ)*(d 12))) | 14 => ((((-1/12) : ℝ)*(d 13)),(((1/12) : ℝ)*(d 13))) | 15 => ((((1/6) : ℝ)*(d 14)),0) | 16 => ((((-1/12) : ℝ)*(d 14)),(((-1/12) : ℝ)*(d 14))) | 17 => ((((1/12) : ℝ)*(d 15)),(((-1/12) : ℝ)*(d 15))) | 18 => ((((-1/12) : ℝ)*(d 14)),(((1/12) : ℝ)*(d 14))) | 19 => ((((1/12) : ℝ)*(d 15)),(((1/12) : ℝ)*(d 15))) | _ => ((((-1/6) : ℝ)*(d 15)),0)) : Face → Point) f

local macro "prove_free_force " incidence:term : tactic =>
  `(tactic|
    apply Prod.ext <;>
    simp only [force, divergence, Fin.reduceFinMk] <;>
    rw [($incidence)] <;>
    simp only [weightedForce, fixedPositions, fixedWeightedPositions, Upper.Configuration.toPlane,
      distribute, rodOrbit, orbitCard, decodeFree, rodGradient_values, endpoints,
      boundaryCenter, owner, nextOwner, faceCorner, vsmul, vsub,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceFinMk, Fin.reduceSucc,
      Matrix.cons_val] <;>
    norm_num <;> ring)

theorem free_force_identity (x : Ambient) (q : Fin 17 → ℝ) (v : Center ⊕ Face) :
    force (fixedPositions x) (distribute q) (.inr v) =
      Upper.Configuration.toPlane (decodeFree
        (fun j => rodGradient x q ⟨j.val,by omega⟩) v) := by
  rcases v with i | f
  · fin_cases i
    · prove_free_force Blocks.PhysicalIncidence.at15
    · prove_free_force Blocks.PhysicalIncidence.at16
    · prove_free_force Blocks.PhysicalIncidence.at17
    · prove_free_force Blocks.PhysicalIncidence.at18
    · prove_free_force Blocks.PhysicalIncidence.at19
    · prove_free_force Blocks.PhysicalIncidence.at20
    · prove_free_force Blocks.PhysicalIncidence.at21
    · prove_free_force Blocks.PhysicalIncidence.at22
    · prove_free_force Blocks.PhysicalIncidence.at23
    · prove_free_force Blocks.PhysicalIncidence.at24
    · prove_free_force Blocks.PhysicalIncidence.at25
    · prove_free_force Blocks.PhysicalIncidence.at26
    · prove_free_force Blocks.PhysicalIncidence.at27
    · prove_free_force Blocks.PhysicalIncidence.at28
    · prove_free_force Blocks.PhysicalIncidence.at29
    · prove_free_force Blocks.PhysicalIncidence.at30
    · prove_free_force Blocks.PhysicalIncidence.at31
    · prove_free_force Blocks.PhysicalIncidence.at32
    · prove_free_force Blocks.PhysicalIncidence.at33
    · prove_free_force Blocks.PhysicalIncidence.at34
    · prove_free_force Blocks.PhysicalIncidence.at35
    · prove_free_force Blocks.PhysicalIncidence.at36
    · prove_free_force Blocks.PhysicalIncidence.at37
    · prove_free_force Blocks.PhysicalIncidence.at38
    · prove_free_force Blocks.PhysicalIncidence.at39
    · prove_free_force Blocks.PhysicalIncidence.at40
    · prove_free_force Blocks.PhysicalIncidence.at41
  · fin_cases f
    · prove_free_force Blocks.PhysicalIncidence.at42
    · prove_free_force Blocks.PhysicalIncidence.at43
    · prove_free_force Blocks.PhysicalIncidence.at44
    · prove_free_force Blocks.PhysicalIncidence.at45
    · prove_free_force Blocks.PhysicalIncidence.at46
    · prove_free_force Blocks.PhysicalIncidence.at47
    · prove_free_force Blocks.PhysicalIncidence.at48
    · prove_free_force Blocks.PhysicalIncidence.at49
    · prove_free_force Blocks.PhysicalIncidence.at50
    · prove_free_force Blocks.PhysicalIncidence.at51
    · prove_free_force Blocks.PhysicalIncidence.at52
    · prove_free_force Blocks.PhysicalIncidence.at53
    · prove_free_force Blocks.PhysicalIncidence.at54
    · prove_free_force Blocks.PhysicalIncidence.at55
    · prove_free_force Blocks.PhysicalIncidence.at56
    · prove_free_force Blocks.PhysicalIncidence.at57
    · prove_free_force Blocks.PhysicalIncidence.at58
    · prove_free_force Blocks.PhysicalIncidence.at59
    · prove_free_force Blocks.PhysicalIncidence.at60
    · prove_free_force Blocks.PhysicalIncidence.at61
    · prove_free_force Blocks.PhysicalIncidence.at62

noncomputable def seedTangent (x : Ambient) (q : Fin 17 → ℝ) : Fin 3 → ℝ := ![
  0,x 16*rodGradient x q 17-3*x 17*rodGradient x q 16,
  x 18*rodGradient x q 19-3*x 19*rodGradient x q 18]

noncomputable def decodedTangent (x : Ambient) (q : Fin 17 → ℝ) : Anchor → ℝ := ![0, -seedTangent x q 1/36, seedTangent x q 2/36, -seedTangent x q 2/36, seedTangent x q 1/36, 0, -seedTangent x q 1/36, seedTangent x q 2/36, -seedTangent x q 2/36, seedTangent x q 1/36, 0, -seedTangent x q 1/36, seedTangent x q 2/36, -seedTangent x q 2/36, seedTangent x q 1/36]

local macro "prove_anchor_tangent " incidence:term : tactic =>
  `(tactic|
    simp only [cross, force, divergence, Fin.reduceFinMk] <;>
    simp only [($incidence)] <;>
    simp only [weightedForce, fixedPositions, fixedWeightedPositions, Upper.Configuration.toPlane,
      distribute, rodOrbit, orbitCard, decodedTangent, seedTangent, rodGradient_values, endpoints,
      boundaryCenter, owner, nextOwner, faceCorner, vsmul, vsub,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceFinMk, Fin.reduceSucc,
      Matrix.cons_val] <;>
    norm_num <;> ring)

theorem anchor_tangent_identity (x : Ambient) (q : Fin 17 → ℝ) (i : Anchor) :
    cross (fixedPositions x (.inl i))
      (force (fixedPositions x) (distribute q) (.inl i)) =
        Real.sqrt 3*decodedTangent x q i := by
  fin_cases i
  · prove_anchor_tangent Blocks.PhysicalIncidence.at0
  · prove_anchor_tangent Blocks.PhysicalIncidence.at1
  · prove_anchor_tangent Blocks.PhysicalIncidence.at2
  · prove_anchor_tangent Blocks.PhysicalIncidence.at3
  · prove_anchor_tangent Blocks.PhysicalIncidence.at4
  · prove_anchor_tangent Blocks.PhysicalIncidence.at5
  · prove_anchor_tangent Blocks.PhysicalIncidence.at6
  · prove_anchor_tangent Blocks.PhysicalIncidence.at7
  · prove_anchor_tangent Blocks.PhysicalIncidence.at8
  · prove_anchor_tangent Blocks.PhysicalIncidence.at9
  · prove_anchor_tangent Blocks.PhysicalIncidence.at10
  · prove_anchor_tangent Blocks.PhysicalIncidence.at11
  · prove_anchor_tangent Blocks.PhysicalIncidence.at12
  · prove_anchor_tangent Blocks.PhysicalIncidence.at13
  · prove_anchor_tangent Blocks.PhysicalIncidence.at14

theorem rodGradient_from_balance (z : Root.Vector) (hz : Root.IsRoot z) (j : Fin 20) :
    rodGradient (chartMap z) (orbitWeight z hz) j =
      2*z 4*multipliers z hz 17*gradient (chartMap z) 17 ⟨j.val,by omega⟩ +
      2*z 4*multipliers z hz 18*gradient (chartMap z) 18 ⟨j.val,by omega⟩ := by
  have hj : j.castSucc ≠ (20 : Fin 21) := by
    intro h
    have hval : j.val = 20 := congrArg Fin.val h
    omega
  let entry : Equation → ℝ := fun i => gradient (chartMap z) i j.castSucc * multipliers z hz i
  have hs : ∑ i, entry i = 0 := by
    simpa only [entry, Matrix.mulVec, Matrix.transpose_apply, dotProduct, objective, hj, ite_false]
      using congrFun (multipliers_balance z hz) j.castSucc
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hs
  change (∑ i : Fin 17, entry i.castSucc.castSucc) + entry 17 + entry 18 = 0 at hs
  have htail : (∑ i : Fin 17, entry i.castSucc.castSucc) = -entry 17 - entry 18 := by
    linarith only [hs]
  calc
    _ = (-2*z 4) * ∑ i : Fin 17, entry i.castSucc.castSucc := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (-2*z 4*multipliers z hz i.castSucc.castSucc) *
        gradient (chartMap z) i.castSucc.castSucc j.castSucc =
          (-2*z 4) * (gradient (chartMap z) i.castSucc.castSucc j.castSucc *
            multipliers z hz i.castSucc.castSucc)
      ring
    _ = _ := by
      rw [htail]
      change (-2*z 4) * (-entry 17 - entry 18) =
        2*z 4*multipliers z hz 17*gradient (chartMap z) 17 j.castSucc +
        2*z 4*multipliers z hz 18*gradient (chartMap z) 18 j.castSucc
      dsimp only [entry]
      ring

theorem free_rodGradient_zero (z : Root.Vector) (hz : Root.IsRoot z) (j : Fin 16) :
    rodGradient (chartMap z) (orbitWeight z hz) ⟨j.val,by omega⟩ = 0 := by
  rw [rodGradient_from_balance]
  fin_cases j <;> norm_num [gradient,Fin.reduceFinMk]

theorem seedTangent_zero (z : Root.Vector) (hz : Root.IsRoot z) (j : Fin 3) :
    seedTangent (chartMap z) (orbitWeight z hz) j = 0 := by
  fin_cases j
  · rfl
  · change (chartMap z) 16*rodGradient (chartMap z) (orbitWeight z hz) 17 -
      3*(chartMap z) 17*rodGradient (chartMap z) (orbitWeight z hz) 16 = 0
    rw [rodGradient_from_balance,rodGradient_from_balance]
    norm_num [gradient,Fin.reduceFinMk]
    ring
  · change (chartMap z) 18*rodGradient (chartMap z) (orbitWeight z hz) 19 -
      3*(chartMap z) 19*rodGradient (chartMap z) (orbitWeight z hz) 18 = 0
    rw [rodGradient_from_balance,rodGradient_from_balance]
    norm_num [gradient,Fin.reduceFinMk]
    ring

/-- All 48 actual free nodes satisfy the exact two-coordinate equilibrium
equations.  Witnesses and centers remain shared between their incident rods. -/
theorem free_balance (z : Root.Vector) (hz : Root.IsRoot z) (v : Center ⊕ Face) :
    force (rootRealization z).position (weight z hz) (.inr v) = (0,0) := by
  rw [← root_position z]
  change force (fixedPositions (chartMap z)) (distribute (orbitWeight z hz)) (.inr v) = _
  rw [free_force_identity]
  have he : (fun j : Fin 16 => rodGradient (chartMap z) (orbitWeight z hz)
      ⟨j.val,by omega⟩) = 0 := funext (free_rodGradient_zero z hz)
  rw [he]
  rcases v with i | f
  · fin_cases i <;> norm_num [decodeFree,Upper.Configuration.toPlane,Fin.reduceFinMk]
  · fin_cases f <;> norm_num [decodeFree,Upper.Configuration.toPlane,Fin.reduceFinMk]

/-- Exact tangential equilibrium at every actual circular anchor. -/
theorem anchor_tangential_balance (z : Root.Vector) (hz : Root.IsRoot z) (i : Anchor) :
    cross ((rootRealization z).anchors i)
      (force (rootRealization z).position (weight z hz) (.inl i)) = 0 := by
  change cross ((rootRealization z).position (.inl i))
    (force (rootRealization z).position (weight z hz) (.inl i)) = 0
  rw [← root_position z]
  change cross (fixedPositions (chartMap z) (.inl i))
    (force (fixedPositions (chartMap z)) (distribute (orbitWeight z hz)) (.inl i)) = 0
  rw [anchor_tangent_identity]
  have he : decodedTangent (chartMap z) (orbitWeight z hz) i = 0 := by
    fin_cases i <;> simp [decodedTangent,seedTangent_zero]
  rw [he,mul_zero]

theorem root_energy (z : Root.Vector) (hz : Root.IsRoot z) :
    (rootRealization z).energy (weight z hz) = (radiusAt z)^2 :=
  DiskCovering.N27.Lower.Candidate.root_energy hz _ (normalized z hz)

end DiskCovering.N27.Lower.Candidate.ActualStress
