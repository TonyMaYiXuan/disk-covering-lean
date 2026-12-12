module

public import DiskCovering.N29.Lower.Residual.Weights
public import DiskCovering.N29.Lower.Residual.Orbit00

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open DiskCovering.Energy.Graph (weightedEnergy)
open scoped BigOperators Matrix
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph

def edges (s : Row) := edgeOfFaces (table (canonicalMark.get s))
def wt (s : Row) (e : Rod) := (weights.get s).get e
def scaled (s : Row) (e : Rod) : Int := (wt s e * graphScale / denominator : Nat)
def kept (s : Row) (p : PairIndex) : Int :=
  if p.1 < p.2 then
    ((responses.get s).toArray.getD
      (p.1.val*(33-p.1.val)/2+(p.2.val-p.1.val-1)) 0)
  else 0

def roundedGraph (s : Row) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary := 17
  pivots := ((List.range 68).reverse.map (· + 17))
  input := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (edges s) (scaled s))
  output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph responseEdge (kept s))

def priceAt (s : Row) (i : Anchor) : ℚ := ((prices.get s).get i : ℚ)/denominator
def budget (s : Row) : ℚ := ((∑ e : Rod, (wt s e : ℚ))/denominator)*endpoint^2
def laplacian (s : Row) : QMatrix :=
  ∑ p : PairIndex, ((kept s p : ℚ)/graphScale) • distanceForm p.1 p.2
def priceForm (s : Row) : QMatrix := ∑ i : Anchor, priceAt s i • scalarForm i i
def joint (s : Row) : QMatrix := laplacian s + windingMatrix + priceForm s
def checkRow (s : Row) : Bool :=
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (roundedGraph s) && Exact.Matrix.RationalLDL.check (joint s)) &&
    decide (budget s + (∑ i,priceAt s i) < 0)

noncomputable def responseAt (s : Row) (q : Anchor → Point) : ℝ :=
  ∑ p : PairIndex, ((kept s p : ℝ) / graphScale) * sqDist (q p.1) (q p.2)

theorem response_le_rods (s : Row) (hc : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (roundedGraph s) = true)
    (z : Node → Point) :
    weightedEnergy responseEdge (fun p => (kept s p : ℝ)) z ≤
      weightedEnergy (edges s) (fun e => (scaled s e : ℝ)) z := by
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at hc
  have h := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (roundedGraph s) hc z z (fun _ _ => rfl)
  simpa only [roundedGraph,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using h

theorem response_cap (s : Row) (hc : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (roundedGraph s) = true)
    {z : Node → Point} {r : ℝ} (hr : 0≤r) (hU : r≤(endpoint : ℝ))
    (hrods : ∀ e, sqDist (z (edges s e).1) (z (edges s e).2) ≤ r^2) :
    responseAt s (fun i => z (anchor i)) ≤ (budget s : ℝ) := by
  have h := response_le_rods s hc z
  have hScale : (0 : ℝ) < graphScale := by norm_num [graphScale]
  have hDen : (0 : ℝ) < denominator := by norm_num [denominator]
  have hp (e : Rod) : (0 : ℝ) ≤ (scaled s e : ℝ) := by
    rw [scaled, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hf (e : Rod) : (scaled s e : ℝ) * (denominator : ℝ) ≤ (wt s e : ℝ) * graphScale := by
    simp only [scaled]
    exact_mod_cast Nat.div_mul_le_self (wt s e * graphScale) denominator
  have hs (e : Rod) : (scaled s e : ℝ) ≤ (wt s e : ℝ) / denominator * graphScale := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hDen]
    exact hf e
  have hrad := pow_le_pow_left₀ hr hU 2
  have hw : weightedEnergy (edges s) (fun e => (scaled s e : ℝ)) z ≤
      ∑ e : Rod, ((wt s e : ℝ) / denominator * graphScale) * (endpoint : ℝ)^2 := by
    apply Finset.sum_le_sum
    intro e _
    exact (mul_le_mul_of_nonneg_left ((hrods e).trans hrad) (hp e)).trans
      (mul_le_mul_of_nonneg_right (hs e) (sq_nonneg _))
  have hl : responseAt s (fun i => z (anchor i)) * graphScale =
      weightedEnergy responseEdge (fun p => (kept s p : ℝ)) z := by
    unfold responseAt weightedEnergy responseEdge
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    field_simp [hScale.ne']
  have he : (∑ e : Rod, ((wt s e : ℝ)/denominator*graphScale)*(endpoint : ℝ)^2) =
      (budget s : ℝ)*graphScale := by
    simp only [budget,Rat.cast_mul,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      ← Finset.sum_mul,← Finset.sum_div]
    ring
  apply (mul_le_mul_iff_left₀ hScale).mp
  rw [hl,← he]
  exact h.trans hw

theorem matrix_nonneg (s : Row) (hc : Exact.Matrix.RationalLDL.check (joint s) = true)
    (q : Anchor → Point) (hq : ∀ i,normSq (q i) = 1) :
    0 ≤ responseAt s q + winding q + ∑ i,(priceAt s i : ℝ) := by
  have hp := (Exact.Matrix.RationalLDL.check_sound (joint s) hc).posSemidef
  have hh := hp.dotProduct_mulVec_nonneg (unpack q)
  have h : 0 ≤ evalForm (joint s) (unpack q) := by
    simpa [evalForm,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,
      mul_comm,mul_assoc,mul_left_comm] using hh
  have hr : evalForm (laplacian s) (unpack q) = responseAt s q := by
    simp only [laplacian,eval_sum,eval_scale,eval_distance,responseAt,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_intCast]
  have hw : evalForm windingMatrix (unpack q) = winding q := by
    simp only [windingMatrix,eval_sum,eval_sub,eval_add,eval_scale,eval_norm,eval_scalar,
      eval_oriented,winding,Rat.cast_mul,Rat.cast_ofNat,scalar,normSq,pow_two]
  have hprice : evalForm (priceForm s) (unpack q) = ∑ i,(priceAt s i : ℝ) := by
    simp only [priceForm,eval_sum,eval_scale,eval_norm,hq,mul_one]
  simpa only [joint,eval_add,hr,hw,hprice] using h

theorem exclude_checked (s : Row) (hc : checkRow s = true) {z : Node → Point}
    {g : Anchor → ℝ} {r : ℝ} (hr : 0≤r) (hU : r≤(endpoint : ℝ))
    (ha : OrderedAnchors (fun i => z (anchor i)) g)
    (hrod : ∀ e, sqDist (z (edges s e).1) (z (edges s e).2) ≤ r^2) : False := by
  obtain ⟨hm,hn⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hg,hp⟩ := Bool.and_eq_true_iff.mp hm
  have h₁ := response_cap s hg hr hU hrod
  have h₂ := matrix_nonneg s hp _ ha.unit_length
  have h₃ := winding_nonpos ha
  have h₄ : (budget s : ℝ) + (∑ i,(priceAt s i : ℝ)) < 0 := by
    exact_mod_cast (of_decide_eq_true hn : budget s + (∑ i,priceAt s i) < 0)
  linarith

end DiskCovering.N29.Lower.Residual.Receiver
