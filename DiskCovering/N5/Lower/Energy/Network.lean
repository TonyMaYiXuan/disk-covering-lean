module

public import DiskCovering.Geometry.Basic.Planar
import Mathlib.Tactic

@[expose] public section

/-! Three weighted stars at the retained disks meet at the actual middle-face
point. Eliminating their centers and the middle point leaves an energy on
five boundary joins. The two short ear chords contribute their own weights. -/

namespace DiskCovering.N5.Lower.Energy.Network
open Geometry.Basic (vadd vsmul vsub)

open scoped BigOperators

noncomputable section

structure Stress where
  rightOuter : ℝ
  rightInner : ℝ
  leftOuter : ℝ
  leftInner : ℝ
  ear : ℝ

def positive (S : Stress) : Prop :=
  0 < S.rightOuter ∧ 0 < S.rightInner ∧ 0 < S.leftOuter ∧
    0 < S.leftInner ∧ 0 < S.ear

def sideSum (S : Stress) : ℝ := 1 + S.rightOuter + S.rightInner

def middleSum (S : Stress) : ℝ := 2 * S.leftOuter + S.leftInner

def mu (S : Stress) : Fin 5 → ℝ :=
  let a := 2 * S.rightInner / sideSum S
  let b := S.rightOuter * S.rightInner / sideSum S
  let c := S.leftOuter * S.leftInner / middleSum S
  ![a,b,c,c,b]

def hubSum (S : Stress) : ℝ := ∑ i, mu S i

def vertices : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def directWeights (S : Stress) : Fin 10 → ℝ :=
  let a := S.rightOuter / sideSum S
  let b := S.leftOuter^2 / middleSum S
  ![a,0,0,a,S.ear,0,0,b,0,S.ear]

def pairWeights (S : Stress) (k : Fin 10) : ℝ :=
  directWeights S k + mu S (vertices k).1 * mu S (vertices k).2 / hubSum S

def reducedEnergy (S : Stress) (p : Fin 5 → Point) : ℝ :=
  ∑ k : Fin 10, pairWeights S k * sqDist (p (vertices k).1) (p (vertices k).2)

def rodEnergy (S : Stress) (p : Fin 5 → Point) (c₀ c₂ c₄ q : Point) : ℝ :=
  sqDist (p 0) c₀ + S.rightOuter * sqDist (p 1) c₀ + S.rightInner * sqDist q c₀ +
  S.leftOuter * sqDist (p 2) c₂ + S.leftOuter * sqDist (p 3) c₂ +
  S.leftInner * sqDist q c₂ + S.rightOuter * sqDist (p 4) c₄ +
  sqDist (p 0) c₄ + S.rightInner * sqDist q c₄ +
  S.ear * sqDist (p 1) (p 2) + S.ear * sqDist (p 3) (p 4)

def mean {n : ℕ} (w : Fin n → ℝ) (p : Fin n → Point) : Point :=
  ((∑ i, w i * (p i).1) / ∑ i, w i, (∑ i, w i * (p i).2) / ∑ i, w i)

def mean₀ (S : Stress) (p : Fin 5 → Point) (q : Point) : Point :=
  mean ![1, S.rightOuter, S.rightInner] ![p 0, p 1, q]

def mean₂ (S : Stress) (p : Fin 5 → Point) (q : Point) : Point :=
  mean ![S.leftOuter, S.leftOuter, S.leftInner] ![p 2, p 3, q]

def mean₄ (S : Stress) (p : Fin 5 → Point) (q : Point) : Point :=
  mean ![1, S.rightOuter, S.rightInner] ![p 0, p 4, q]

def hubMean (S : Stress) (p : Fin 5 → Point) : Point := mean (mu S) p

theorem sideSum_pos {S : Stress} (h : positive S) : 0 < sideSum S := by
  unfold positive at h
  unfold sideSum
  linarith [h.1, h.2.1]

theorem middleSum_pos {S : Stress} (h : positive S) : 0 < middleSum S := by
  unfold positive at h
  unfold middleSum
  linarith [h.2.2.1, h.2.2.2.1]

theorem mu_pos {S : Stress} (h : positive S) (i : Fin 5) : 0 < mu S i := by
  have ha := sideSum_pos h
  have hb := middleSum_pos h
  obtain ⟨hwo, hwi, hlo, hli, _⟩ := h
  fin_cases i <;> simp [mu] <;> positivity

theorem hubSum_pos {S : Stress} (h : positive S) : 0 < hubSum S :=
  Finset.sum_pos (fun i _ => mu_pos h i) Finset.univ_nonempty

theorem pairWeights_nonneg {S : Stress} (h : positive S) (k : Fin 10) :
    0 ≤ pairWeights S k := by
  have ha := sideSum_pos h
  have hb := middleSum_pos h
  have hc := hubSum_pos h
  have he := h.2.2.2.2
  have hw := h.1
  have H : 0 ≤ directWeights S k := by
    fin_cases k <;> simp [directWeights] <;> positivity
  exact add_nonneg H (div_nonneg
    (mul_nonneg (mu_pos h _).le (mu_pos h _).le) hc.le)

private theorem star_completion (a b d : ℝ) (hd : a+b+d ≠ 0)
    (A B Z C : Point) :
    a*sqDist A C + b*sqDist B C + d*sqDist Z C =
      (a*b/(a+b+d))*sqDist A B + (a*d/(a+b+d))*sqDist A Z +
      (b*d/(a+b+d))*sqDist B Z +
      (a+b+d)*sqDist C (mean ![a,b,d] ![A,B,Z]) := by
  simp [mean, sqDist, Fin.sum_univ_three]
  field_simp
  ring

set_option maxRecDepth 3000 in
private theorem hub_completion (S : Stress) (h : positive S) (p : Fin 5 → Point) (q : Point) :
    (∑ i : Fin 5, mu S i * sqDist (p i) q) =
      (∑ k : Fin 10, (mu S (vertices k).1 * mu S (vertices k).2 / hubSum S) *
        sqDist (p (vertices k).1) (p (vertices k).2)) +
      hubSum S * sqDist q (hubMean S p) := by
  have hne := (hubSum_pos h).ne'
  have hh : hubSum S = mu S 0 + mu S 1 + mu S 2 + mu S 3 + mu S 4 := by
    simp [hubSum, Fin.sum_univ_five]
  simp only [hh, add_assoc] at hne
  simp [hubMean, mean, Fin.sum_univ_succ, vertices, sqDist, hh, add_assoc]
  field_simp [hne]
  ring

theorem energy_completion (S : Stress) (h : positive S)
    (p : Fin 5 → Point) (c₀ c₂ c₄ q : Point) :
    rodEnergy S p c₀ c₂ c₄ q = reducedEnergy S p +
      (sideSum S * sqDist c₀ (mean₀ S p q) +
       middleSum S * sqDist c₂ (mean₂ S p q) +
       sideSum S * sqDist c₄ (mean₄ S p q) +
       hubSum S * sqDist q (hubMean S p)) := by
  have hs : 1 + S.rightOuter + S.rightInner ≠ 0 := (sideSum_pos h).ne'
  have hm : S.leftOuter + S.leftOuter + S.leftInner ≠ 0 := by
    have hh := middleSum_pos h
    unfold middleSum at hh
    linarith
  have h₀ := star_completion 1 S.rightOuter S.rightInner hs (p 0) (p 1) q c₀
  have h₂ := star_completion S.leftOuter S.leftOuter S.leftInner hm (p 2) (p 3) q c₂
  have h₄ := star_completion 1 S.rightOuter S.rightInner hs (p 0) (p 4) q c₄
  have hq := hub_completion S h p q
  rw [show S.leftOuter + S.leftOuter + S.leftInner = middleSum S by unfold middleSum; ring] at h₂
  simp only [one_mul] at h₀ h₂ h₄
  unfold rodEnergy reducedEnergy pairWeights
  simp [Fin.sum_univ_succ, mu, vertices, directWeights, add_mul, pow_two] at hq ⊢
  simp only [sideSum, mean₀, mean₂, mean₄] at hq ⊢
  linear_combination h₀ + h₂ + h₄ + hq

theorem reducedEnergy_le (S : Stress) (h : positive S)
    (p : Fin 5 → Point) (c₀ c₂ c₄ q : Point) :
    reducedEnergy S p ≤ rodEnergy S p c₀ c₂ c₄ q := by
  rw [energy_completion S h]
  apply le_add_of_nonneg_right
  have hs := sideSum_pos h
  have hm := middleSum_pos h
  have hq := hubSum_pos h
  unfold sqDist
  positivity

private theorem mean_pair {n : ℕ} (w : Fin n → ℝ) (p v : Fin n → Point) :
    vadd (mean w (fun i => vadd (p i) (v i))) (mean w (fun i => vsub (p i) (v i))) =
      vsmul 2 (mean w p) := by
  apply Prod.ext <;>
    simp [mean, vadd, vsub, vsmul, div_eq_mul_inv, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring

private theorem equidistant_of_twice_center (x p q : Point)
    (h : vadd p q = vsmul 2 x) : sqDist x p = sqDist x q := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [vadd, vsmul] at h₁ h₂
  unfold sqDist
  linear_combination (p.1-q.1)*h₁ + (p.2-q.2)*h₂

private theorem star_mean_pair (w : Fin 3 → ℝ) (p q z u v : Point) :
    vadd (mean w ![vadd p u, vadd q v, z]) (mean w ![vsub p u, vsub q v, z]) =
      vsmul 2 (mean w ![p,q,z]) := by
  have h := mean_pair w ![p,q,z] ![u,v,(0,0)]
  have hadd : (fun i : Fin 3 => vadd (![p,q,z] i) (![u,v,(0,0)] i)) =
      ![vadd p u,vadd q v,z] := by
    funext i
    fin_cases i <;> simp [vadd]
  have hsub : (fun i : Fin 3 => vsub (![p,q,z] i) (![u,v,(0,0)] i)) =
      ![vsub p u,vsub q v,z] := by
    funext i
    fin_cases i <;> simp [vsub]
  rwa [hadd, hsub] at h

/-- At an equilibrated realization the residual squares cancel in a
centered difference of the boundary positions. -/
theorem centered_differences (S : Stress) (hS : positive S) (p v : Fin 5 → Point)
    (c₀ c₂ c₄ q : Point) (h₀ : c₀ = mean₀ S p q) (h₂ : c₂ = mean₂ S p q)
    (h₄ : c₄ = mean₄ S p q) (hq : q = hubMean S p) :
    reducedEnergy S (fun i => vadd (p i) (v i)) -
      reducedEnergy S (fun i => vsub (p i) (v i)) =
    rodEnergy S (fun i => vadd (p i) (v i)) c₀ c₂ c₄ q -
      rodEnergy S (fun i => vsub (p i) (v i)) c₀ c₂ c₄ q := by
  let pPlus := fun i => vadd (p i) (v i)
  let pMinus := fun i => vsub (p i) (v i)
  change reducedEnergy S pPlus - reducedEnergy S pMinus =
    rodEnergy S pPlus c₀ c₂ c₄ q - rodEnergy S pMinus c₀ c₂ c₄ q
  have h₀' : sqDist c₀ (mean₀ S pPlus q) = sqDist c₀ (mean₀ S pMinus q) := by
    apply equidistant_of_twice_center
    rw [h₀]
    exact star_mean_pair _ _ _ _ _ _
  have h₂' : sqDist c₂ (mean₂ S pPlus q) = sqDist c₂ (mean₂ S pMinus q) := by
    apply equidistant_of_twice_center
    rw [h₂]
    exact star_mean_pair _ _ _ _ _ _
  have h₄' : sqDist c₄ (mean₄ S pPlus q) = sqDist c₄ (mean₄ S pMinus q) := by
    apply equidistant_of_twice_center
    rw [h₄]
    exact star_mean_pair _ _ _ _ _ _
  have hq' : sqDist q (hubMean S pPlus) = sqDist q (hubMean S pMinus) := by
    apply equidistant_of_twice_center
    rw [hq]
    exact mean_pair _ p v
  rw [energy_completion S hS, energy_completion S hS, h₀', h₂', h₄', hq']
  ring

end
end DiskCovering.N5.Lower.Energy.Network
