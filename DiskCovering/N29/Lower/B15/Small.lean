module

public import DiskCovering.N29.Lower.B15.Star
public import DiskCovering.N29.Lower.B15.Matrix
public import Mathlib.Analysis.Convex.Jensen
meta import DiskCovering.N29.Lower.B15.Star
meta import DiskCovering.N29.Lower.B15.Matrix

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenSmall
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels PairLabels Recurs Rim arcGap arcTurnCap cycleNext diskEdges ownerShell positiveOwners switchPoint)
open Geometry.Basic (cross dot sqDist_eq sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Set
open scoped BigOperators
noncomputable section

def h (x : ℝ) := Real.sin x+(1-Real.cos x)/2

theorem convex : ConvexOn ℝ (Icc (0:ℝ) (449/1000)) h := by
  let v (x : ℝ) := Real.cos x+Real.sin x/2
  let a (x : ℝ) := -Real.sin x+Real.cos x/2
  have der (x:ℝ) : HasDerivAt h (v x) x := by
    have hd := (Real.hasDerivAt_sin x).add
      (((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).div_const 2)
    have hf : (Real.sin + fun y => ((fun _ : ℝ => (1 : ℝ)) - Real.cos) y / 2) = h := by
      funext y
      rfl
    rw [hf] at hd
    simpa [v] using hd
  have der2 (x:ℝ) : HasDerivAt v (a x) x := by
    have hd := (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).div_const 2)
    have hf : (Real.cos + fun y => Real.sin y / 2) = v := by
      funext y
      rfl
    rw [hf] at hd
    exact hd
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (by fun_prop [h])
    (fun x _ => (der x).hasDerivWithinAt) (fun x _ => (der2 x).hasDerivWithinAt)
  intro x hx
  have bound : x∈Icc (0:ℝ) (449/1000) := interior_subset hx
  have xx := pow_le_pow_left₀ bound.1 bound.2 2
  dsimp [a]
  nlinarith only [Real.sin_le bound.1, @Real.one_sub_sq_div_two_le_cos x,xx,bound.2]

theorem jensen (g : Fin 15 → ℝ) (hg : ∀ i,g i∈Icc (0:ℝ) (449/1000))
    (hs : ∑ i,g i=2*Real.pi) : (67494/10000:ℝ) ≤ ∑ i,h (g i) := by
  have H := convex.map_sum_le (w:=fun _ : Fin 15 => (1/15:ℝ)) (t:=Finset.univ)
    (fun _ _ => by norm_num) (by norm_num) (fun i _ => hg i)
  simp only [smul_eq_mul,← Finset.mul_sum,hs] at H
  have S := (Exact.Interval.RationalTrig.sinTurnBounds_sound (1/15) (4067366/10000000) 1 (by native_decide)).1
  have C := (Exact.Interval.RationalTrig.cosTurnBounds_sound (1/15) (-1) (9135455/10000000) (by native_decide)).2
  norm_num at S C
  rw [show (1/15:ℝ)*(2*Real.pi)=2*Real.pi*(1/15) by ring,h] at H
  linarith

theorem rotate_cost (v : Point) (unit : sqNorm v=1) (a : ℝ) :
    cross v (rotatePoint a v)+sqDist v (rotatePoint a v)/4=h (2*Real.pi*a) := by
  let θ := 2*Real.pi*a
  have det : cross v (rotatePoint a v)=Real.sin θ*sqNorm v := by
    dsimp [θ,cross,rotatePoint,sqNorm]; ring
  have gram : dot v (rotatePoint a v)=Real.cos θ*sqNorm v := by
    dsimp [θ,dot,rotatePoint,sqNorm]; ring
  rw [det,sqDist_eq,gram,sqNorm_rotatePoint,unit]
  dsimp [h,θ]; ring

theorem exclude {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (freq : Recurs d mark r K) (hc : covers n d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=28) (ho : (positiveOwners d).card=15)
    (hS : 10≤(ownerShell Q (positiveOwners d) (diskEdges K.1)).card) : False := by
  classical
  have upper := DiskCovering.N29.Lower.B15.Classification.FifteenStar.original A hn ho hS
  have harcs := freq.strict_arcs hc hu
  rw [ho] at harcs
  obtain ⟨o, t, listed, arc⟩ := harcs
  let q := switchPoint t
  let O := fun i => d (o i)
  let g (i : Fin 15) := 2*Real.pi*arcGap t (cycleNext i)
  have gp (i) : g i∈Icc (0:ℝ) (449/1000) := by
    have cap := mul_le_mul_of_nonneg_left (arc.gap_capped (cycleNext i)).le (by positivity : 0≤2*Real.pi)
    have p := Real.pi_lt_d4
    norm_num [arcTurnCap] at cap
    exact ⟨mul_nonneg (by positivity) (arc.gap_positive _).le,by dsimp [g]; linarith⟩
  have rot : ∀ i : Fin 15, cycleNext i = i+1 := by decide +kernel
  have gs : (∑ i,g i)=2*Real.pi := by
    simp only [g,←Finset.mul_sum,rot]
    rw [show (∑ i : Fin 15,arcGap t (i+1))=∑ i,arcGap t i from
      Equiv.sum_comp (Equiv.addRight (1:Fin 15)) (arcGap t),arc.degree_one,mul_one]
  have sw (i : Fin 15) : q (cycleNext i)=rotatePoint (arcGap t (cycleNext i)) (q i) := by
    dsimp only [q]; rw [arc.closed_arcs.switch_next (cycleNext i),arc.closed_arcs.switch_next i]
    exact arc.closed_arcs.arc_transport _
  have unit (i) : sqNorm (q i)=1 := boundaryPoint_sqNorm _
  have J := jensen g gp gs
  have cost (i : Fin 15) : cross (q i) (q (cycleNext i))+sqDist (q i) (q (cycleNext i))/4 = h (g i) := by
    rw [sw]; exact rotate_cost _ (unit i) _
  simp_rw [←cost] at J
  rw [Finset.sum_add_distrib,←Finset.sum_div] at J
  have areas : (∑ i,cross (O i) (O (cycleNext i))) ≤ (100851/1000:ℝ)*r^2 := by
    rw [←listed.2.2,PairLabels,Finset.sum_image] at upper
    · exact upper
    · intro i _ j _ he
      exact listed.1 (congrArg Prod.fst he)
  have rods : (∑ i, (sqDist (q i) (O i) + sqDist (q i) (O (cycleNext i))))≤30*r^2 := by
    calc
      _ ≤ ∑ _i : Fin 15,2*r^2 := by
        apply Finset.sum_le_sum; intro i _
        obtain ⟨left,right⟩ := arc.closed_arcs.switch_cells i
        linarith only [cell_distance_le hc left,cell_distance_le hc right]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have matrix := DiskCovering.N29.Lower.B15.Classification.FifteenMatrix.joint q O
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,unit,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at matrix
  rw [Finset.sum_add_distrib] at rods
  have power := pow_le_pow_left₀ hc.1 hu 2
  norm_num [Root.cap] at power
  linarith only [matrix,rods,areas,power,J]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenSmall
