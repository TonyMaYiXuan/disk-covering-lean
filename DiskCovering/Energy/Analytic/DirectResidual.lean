module

public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! Direct transport from a fixed proposal to an arbitrary realization.
No minimizer, inverse Laplacian, or exact harmonic extension is used. -/

namespace DiskCovering.Energy.Analytic.DirectResidual
open DiskCovering.Energy.Graph (divergence scalarDivergence weightedEnergy weightedEnergy_expansion weightedEnergy_le weightedEnergy_nonneg weightedForce)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vadd vsmul vsub)
open scoped BigOperators
noncomputable section

def combination {I : Type*} [Fintype I] (a : I → ℝ) (q : I → Point) : Point :=
  (∑ i, a i*(q i).1, ∑ i, a i*(q i).2)

theorem length_vsmul (a : ℝ) (p : Point) :
    length (vsmul a p) = |a| *length p := by
  have hn := length_nonneg (vsmul a p)
  have hp := length_nonneg p
  have habs := abs_nonneg a
  have heq : length (vsmul a p)^2 = (|a| *length p)^2 := by
    rw [mul_pow, sq_abs, length_sq, length_sq]
    dsimp [sqNorm, vsmul]
    ring
  nlinarith [mul_nonneg habs hp]

theorem length_add (p q : Point) : length (vadd p q) ≤ length p + length q := by
  have h := length_vsub_triangle (vadd p q) q (0, 0)
  simpa [vsub, vadd] using h

theorem combination_length {I : Type*} [Fintype I]
    (a : I → ℝ) (q : I → Point) :
    length (combination a q) ≤ ∑ i, |a i| *length (q i) := by
  classical
  have hfinite (s : Finset I) :
      length ((∑ i ∈ s, a i*(q i).1), (∑ i ∈ s, a i*(q i).2)) ≤
        ∑ i ∈ s, |a i| *length (q i) := by
    induction s using Finset.induction_on with
    | empty => simp [length, sqNorm]
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change length (vadd (vsmul (a i) (q i))
          ((∑ j ∈ s, a j*(q j).1), (∑ j ∈ s, a j*(q j).2))) ≤ _
        exact (length_add _ _).trans (by rw [length_vsmul]; linarith)
  simpa [combination] using hfinite Finset.univ

theorem combination_unit_bound {I : Type*} [Fintype I]
    (a : I → ℝ) (q : I → Point) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = 1) (hq : ∀ i, length (q i) ≤ 1) :
    length (combination a q) ≤ 1 := by
  calc
    _ ≤ ∑ i, |a i| *length (q i) := combination_length a q
    _ = ∑ i, a i*length (q i) := by simp only [abs_of_nonneg (ha _)]
    _ ≤ ∑ i, a i*1 := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hq i) (ha i))
    _ = 1 := by simpa using hsum

theorem combination_residual_bound {I : Type*} [Fintype I]
    (a : I → ℝ) (q : I → Point) (hq : ∀ i, length (q i) ≤ 1) :
    length (combination a q) ≤ ∑ i, |a i| := by
  calc
    _ ≤ ∑ i, |a i| *length (q i) := combination_length a q
    _ ≤ ∑ i, |a i| *1 := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _))
    _ = _ := by simp

theorem scalarDivergence_combination {E V I : Type*}
    [Fintype E] [Fintype I] [DecidableEq V]
    (source target : E → V) (force : E → I → ℝ) (q : I → ℝ) (v : V) :
    scalarDivergence source target (fun e => ∑ i, force e i*q i) v =
      ∑ i, scalarDivergence source target (fun e => force e i) v*q i := by
  unfold scalarDivergence
  simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : source e = v <;> simp [h]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : target e = v <;> simp [h]

theorem proposal_residual_identity {E V I : Type*}
    [Fintype E] [Fintype I] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a : V → I → ℝ)
    (q : I → Point) (v : V) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w (fun u => combination (a u) q)) v =
      combination (fun i => scalarDivergence
        (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => w e*(a (edges e).1 i-a (edges e).2 i)) v) q := by
  have hfirst (e : E) : (weightedForce edges w (fun u => combination (a u) q) e).1 =
      ∑ i, (w e*(a (edges e).1 i-a (edges e).2 i))*(q i).1 := by
    dsimp [weightedForce, vsmul, vsub, combination]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsecond (e : E) : (weightedForce edges w (fun u => combination (a u) q) e).2 =
      ∑ i, (w e*(a (edges e).1 i-a (edges e).2 i))*(q i).2 := by
    dsimp [weightedForce, vsmul, vsub, combination]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Prod.ext
  · change scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => (weightedForce edges w (fun u => combination (a u) q) e).1) v = _
    rw [show (fun e => (weightedForce edges w (fun u => combination (a u) q) e).1) =
      (fun e => ∑ i, (w e*(a (edges e).1 i-a (edges e).2 i))*(q i).1) from funext hfirst]
    exact scalarDivergence_combination (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e i => w e*(a (edges e).1 i-a (edges e).2 i)) (fun i => (q i).1) v
  · change scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => (weightedForce edges w (fun u => combination (a u) q) e).2) v = _
    rw [show (fun e => (weightedForce edges w (fun u => combination (a u) q) e).2) =
      (fun e => ∑ i, (w e*(a (edges e).1 i-a (edges e).2 i))*(q i).2) from funext hsecond]
    exact scalarDivergence_combination (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e i => w e*(a (edges e).1 i-a (edges e).2 i)) (fun i => (q i).2) v

/-- Generic finite-label version of the actual rod-path bound. -/
theorem path_distance {V : Type*} (z : V → Point) (rho : ℝ)
    (path : List V) (s t : V) (hfirst : path.head? = some s)
    (hlast : path.getLast? = some t)
    (hrod : ∀ e ∈ path.zip path.tail, length (vsub (z e.1) (z e.2)) ≤ rho) :
    length (vsub (z s) (z t)) ≤ ((path.length-1 : ℕ) : ℝ)*rho := by
  induction path generalizing s t with
  | nil => simp at hfirst
  | cons a as ih =>
      have ha : a=s := by simpa using hfirst
      subst s
      cases as with
      | nil =>
          have ht : a=t := by simpa using hlast
          subst t
          simp [length, vsub, sqNorm]
      | cons b bs =>
          have htail : (b::bs).getLast? = some t := by simpa using hlast
          have hab := hrod (a,b) (by simp)
          have hrest := ih b t (by rfl) htail (by
            intro e he
            exact hrod e (by simpa using (List.mem_cons_of_mem (a,b) he)))
          have htri := length_vsub_triangle (z a) (z b) (z t)
          simp only [List.length_cons, Nat.add_sub_cancel] at hrest ⊢
          push_cast
          nlinarith

theorem dot_lower (p q : Point) :
    -(length p * length q) ≤ dot p q := by
  have h := dot_le_length_mul (vsmul (-1) p) q
  have hn : length (vsmul (-1) p) = length p := by
    unfold length
    congr 1
    dsimp [sqNorm, vsmul]
    ring
  rw [hn] at h
  dsimp [dot, vsmul] at h ⊢
  linarith

/-- A rowwise residual bound gives a lower bound on the energy of every
realization with the same anchors. Anchor rows require no balance bound. -/
theorem energy_lower {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (proposal actual : V → Point)
    (anchors : Finset V) (epsilon : V → ℝ) (D : ℝ)
    (hw : ∀ e, 0 ≤ w e)
    (heps : ∀ v, 0 ≤ epsilon v) (_hD : 0 ≤ D)
    (hanchor : ∀ v ∈ anchors, actual v = proposal v)
    (hresidual : ∀ v ∉ anchors,
      length (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w proposal) v) ≤ epsilon v)
    (hdisplacement : ∀ v ∉ anchors,
      length (vsub (actual v) (proposal v)) ≤ D) :
    weightedEnergy edges w proposal -
        2 * D * (∑ v ∈ (Finset.univ \ anchors), epsilon v) ≤
      weightedEnergy edges w actual := by
  let residual := divergence (fun e => (edges e).1) (fun e => (edges e).2)
    (weightedForce edges w proposal)
  have hlower (v : V) :
      -(if v ∈ anchors then 0 else D * epsilon v) ≤
        dot (residual v) (vsub (actual v) (proposal v)) := by
    by_cases ha : v ∈ anchors
    · simp [ha, hanchor v ha, vsub, dot]
    · have hprod : length (residual v) *
          length (vsub (actual v) (proposal v)) ≤ D * epsilon v := by
        calc
          _ ≤ epsilon v * D := mul_le_mul (hresidual v ha)
            (hdisplacement v ha) (length_nonneg _) (heps v)
          _ = _ := mul_comm _ _
      simp only [ha, ite_false]
      exact (neg_le_neg hprod).trans (dot_lower _ _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun v _ => hlower v)
  have hcost : (∑ v : V, if v ∈ anchors then 0 else D * epsilon v) =
      D * (∑ v ∈ (Finset.univ \ anchors), epsilon v) := by
    rw [Finset.mul_sum]
    have hs : (Finset.univ \ anchors) =
        (Finset.univ : Finset V).filter (fun v => v ∉ anchors) := by
      ext v
      simp
    rw [hs, Finset.sum_filter]
    simp
  rw [Finset.sum_neg_distrib, hcost] at hsum
  have hn := weightedEnergy_nonneg edges w
    (fun v => vsub (actual v) (proposal v)) hw
  rw [weightedEnergy_expansion edges w proposal actual]
  dsimp [residual] at hsum
  nlinarith

/-- A concrete selected-rod path supplies the actual-point bound.
The final node is an actual unit anchor, not a default decoder value. -/
theorem point_bound_of_path (point : ℕ → Point) (rho : ℝ)
    (path : List ℕ) (s t : ℕ)
    (hfirst : path.head? = some s) (hlast : path.getLast? = some t)
    (hrod : ∀ e ∈ path.zip path.tail,
      length (vsub (point e.1) (point e.2)) ≤ rho)
    (hunit : length (point t) ≤ 1) :
    length (point s) ≤ 1 + ((path.length - 1 : ℕ) : ℝ) * rho := by
  have hp := Geometry.FiniteComplex.FiniteRodArc.list_path_distance point rho path s t hfirst hlast hrod
  have ht := length_vsub_triangle (point s) (point t) (0, 0)
  simpa only [vsub, sub_zero] using (show
    length (vsub (point s) (0, 0)) ≤
      1 + ((path.length - 1 : ℕ) : ℝ) * rho by
        have hu : length (vsub (point t) (0, 0)) ≤ 1 := by
          simpa [vsub] using hunit
        linarith)

theorem displacement_bound {actual proposal : Point} {L rho : ℝ}
    (hactual : length actual ≤ 1 + L * rho)
    (hproposal : length proposal ≤ 1)
    (hL : 0 ≤ L) (hrho : rho ≤ 1/3) :
    length (vsub actual proposal) ≤ 2 + L/3 := by
  have ht := length_vsub_triangle actual (0, 0) proposal
  have hs : length (vsub (0, 0) proposal) = length proposal := by
    rw [length_vsub_swap]
    simp [vsub]
  rw [hs] at ht
  have ha : length (vsub actual (0, 0)) = length actual := by simp [vsub]
  rw [ha] at ht
  have hm := mul_le_mul_of_nonneg_left hrho hL
  nlinarith

/-- Close a branch after proving the proposal's whole-domain barrier.
The energy comparison refers to precisely the same edges and weights. -/
theorem excludes {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (proposal actual : V → Point)
    (anchors : Finset V) (epsilon : V → ℝ) (D rho target eta : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (heps : ∀ v, 0 ≤ epsilon v) (hD : 0 ≤ D)
    (hanchor : ∀ v ∈ anchors, actual v = proposal v)
    (hresidual : ∀ v ∉ anchors,
      length (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w proposal) v) ≤ epsilon v)
    (hdisplacement : ∀ v ∉ anchors,
      length (vsub (actual v) (proposal v)) ≤ D)
    (hrods : ∀ e, sqDist (actual (edges e).1) (actual (edges e).2) ≤ rho^2)
    (hloss : 2 * D * (∑ v ∈ (Finset.univ \ anchors), epsilon v) < eta)
    (hproposal : target + eta ≤ weightedEnergy edges w proposal)
    (hradius : rho^2 ≤ target) : False := by
  have hlo := energy_lower edges w proposal actual anchors epsilon D hw heps hD
    hanchor hresidual hdisplacement
  have hhi := weightedEnergy_le edges w actual (rho^2) hw hsum hrods
  linarith

end
end DiskCovering.Energy.Analytic.DirectResidual
