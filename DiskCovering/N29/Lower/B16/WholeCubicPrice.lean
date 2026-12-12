module

public import DiskCovering.N29.Lower.B16.WholeSource
public import DiskCovering.N29.Lower.B16.WholeCubicAngles
meta import DiskCovering.N29.Lower.B16.WholeSource
meta import DiskCovering.N29.Lower.B16.WholeCubicAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Cubic
open DiskCovering.Energy DiskCovering.Energy.Graph K9.Classification.SixteenNinePlain DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain Leaf.Classification.SixteenLeaf.Trace.RunBook
open scoped BigOperators
noncomputable section
private theorem average_sum {ι α:Type} [Fintype ι] [Fintype α] (x:ι→ℝ) (f:α→ι→ι→ι→ℝ) :
    DiskCovering.Energy.Simplex.CubicSimplex.average x (fun i j k=>∑ a,f a i j k)=∑ a,DiskCovering.Energy.Simplex.CubicSimplex.average x (f a) := by
  unfold DiskCovering.Energy.Simplex.CubicSimplex.average;simp only [Finset.mul_sum]
  calc
    (∑ i,∑ j,∑ k,∑ a,x i*x j*x k*f a i j k)=∑ i,∑ j,∑ a,∑ k,x i*x j*x k*f a i j k:=by
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;exact Finset.sum_comm
    _=∑ i,∑ a,∑ j,∑ k,x i*x j*x k*f a i j k:=by
      apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
    _=_:=Finset.sum_comm

def paid (N:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 29 40) : Bool:=
  let data:=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.output N
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 69 (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.cert N data) &&
  decide ((∀ p:Pair,0≤keep data p) ∧ ∀ a b c:Fin 16,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.limit N+1≤∑ p:Pair,
     2*(keep data p:ℚ)*low (mode p) (mask p a) (mask p b) (mask p c))

theorem sound {N:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 29 40} (passed:paid N=true) : Refutes N := by
  intro r hr hu q g order c faces seams
  unfold paid at passed
  obtain ⟨graph,charge⟩:=Bool.and_eq_true_iff.mp passed
  obtain ⟨positive,coefficients⟩:=of_decide_eq_true charge
  let w:=keep (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.output N)
  have bound:=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.physical_upper N graph hr hu q c faces seams
  obtain ⟨base,phase⟩:=ordered_phases order
  obtain ⟨y,hy,ys,dist⟩:=circle_coordinates order.degree_one (fun j=>⟨order.nonnegative j,order.capped j⟩) q phase
  let term:=fun (p:Pair) (i j k:Fin 16)=>2*(w p:ℝ)*(low (mode p) (mask p i) (mask p j) (mask p k):ℝ)
  have cap (p:Pair):DiskCovering.Energy.Simplex.CubicSimplex.average y (term p)≤(w p:ℝ)*sqDist (q p.1) (q p.2):=by
    dsimp only [term];rw [DiskCovering.Energy.Simplex.CubicSimplex.average_smul]
    by_cases lt:p.1<p.2
    · rw [dist p lt]
      have non:(0:ℝ)≤w p:=by exact_mod_cast positive p
      have h:=mul_le_mul_of_nonneg_left (angle (mode p) (mask p) hy ys) (show 0≤2*(w p:ℝ) by linarith)
      linarith only [h]
    · simp [w,keep,lt]
  have total (i j k:Fin 16): (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.limit N:ℝ)+1≤∑ p,term p i j k:=by
    dsimp [term,w];exact_mod_cast coefficients i j k
  have lower:=DiskCovering.Energy.Simplex.CubicSimplex.average_mono y hy _ _ total
  rw [DiskCovering.Energy.Analytic.CubicSimplex.average_const y ys,average_sum] at lower
  have both:=lower.trans (Finset.sum_le_sum (s:=Finset.univ) (fun p _=>cap p))
  dsimp only [w] at both;linarith only [both,bound]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row3208 : paid (net (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Rows.model 2))=true:=by native_decide
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Cubic
