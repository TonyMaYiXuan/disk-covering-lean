module

public import DiskCovering.N24.Lower.Candidate.ResponseComparison
public import DiskCovering.N24.Lower.Candidate.Fourier
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open scoped BigOperators
open Exact.Interval DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.Energy.Harmonic.HarmonicTensorBounds

/-- The barrier has 43 small integer values. High-precision trial responses are
checked by the original ninety-edge residual instead of an inverse matrix. -/
structure Proposal where
  barrier : Fin 43 → ℚ
  precise : Fin 43 → Anchor → ℚ
  dyadic : Rod → Anchor → ℚ
  weight : Rod → ℚ
  target : ℚ
  weightMid : Rod → ℚ

def proposalFromWords (w : Array Int) : Option Proposal :=
  if w.size=2219 then some {
    barrier := fun i => (w.getD i.val 0 : ℚ)
    precise := fun i a => (w.getD (43+15*i.val+a.val) 0 : ℚ)/2^120
    dyadic := fun e a => (w.getD (688+15*e.val+a.val) 0 : ℚ)/2^50
    weight := fun e => (w.getD (2038+e.val) 0 : ℚ)/2^50
    target := (w.getD 2128 0 : ℚ)/2^50
    weightMid := fun e => (w.getD (2129+e.val) 0 : ℚ)/2^120 }
  else none

def Proposal.column (p : Proposal) (a : Anchor) (v : Vertex) : ℚ :=
  Fin.addCases (fun j => if j=a then 1 else 0) (fun i => p.precise i a) v

def Proposal.wall (p : Proposal) : Vertex → ℚ :=
  Fin.addCases (fun _ => 0) p.barrier

def Proposal.rod (p : Proposal) (e : Rod) (a : Anchor) : ℚ :=
  p.column a (edges e).1-p.column a (edges e).2

def Proposal.wbox (p : Proposal) (e : Rod) : Bounds :=
  ⟨p.weightMid e-1/2^118,p.weightMid e+1/2^118⟩

def Proposal.residual (p : Proposal) (f : Vertex → ℚ) (v : Vertex) : Bounds :=
  DiskCovering.Energy.Graph.IntervalMatrixPositive.sumBounds (fun e : Rod => scaleBounds (p.wbox e)
    ((if (edges e).1=v then f v-f (edges e).2 else 0) +
     (if (edges e).2=v then f v-f (edges e).1 else 0)))

def Proposal.rootCheck (p : Proposal) : Bool := decide (∀ e : Rod,
  (p.wbox e).lo ≤ (DiskCovering.N24.Lower.Candidate.WeightExpr.rod e).bounds.lo ∧ (DiskCovering.N24.Lower.Candidate.WeightExpr.rod e).bounds.hi ≤ (p.wbox e).hi)

def Proposal.check (p : Proposal) : Bool :=
  p.rootCheck && decide ((∀ i : Fin 43, 1 ≤ (p.residual p.wall (Fin.natAdd 15 i)).lo ∧
      p.barrier i ≤ 2000) ∧ (∀ a : Anchor, ∀ i : Fin 43,
      -(1/10^28) < (p.residual (p.column a) (Fin.natAdd 15 i)).lo ∧
      (p.residual (p.column a) (Fin.natAdd 15 i)).hi < 1/10^28) ∧
    (∀ e : Rod, (∑ a : Anchor, |p.rod e a-p.dyadic e a|) ≤ 1/10^13 ∧
      (∑ a : Anchor, |p.dyadic e a|) ≤ 2 ∧
      p.weight e-1/10^13 ≤ (p.wbox e).lo ∧ (p.wbox e).hi ≤ p.weight e+1/10^13) ∧
    (1/20 ≤ p.target ∧ 1/20 ≤ (Upper.coordinateBox 23).lo ∧
      p.target-1/10^13 ≤ (Upper.coordinateBox 23).lo ∧ (Upper.coordinateBox 23).hi ≤ p.target+1/10^13))

noncomputable section

private theorem wbox_sound {p : Proposal} (h : p.rootCheck=true) (e : Rod) :
    Contains (p.wbox e) (criticalWeight e) := by
  unfold Proposal.rootCheck at h
  have boxes : ∀ e : Rod, (p.wbox e).lo ≤ (DiskCovering.N24.Lower.Candidate.WeightExpr.rod e).bounds.lo ∧
    (DiskCovering.N24.Lower.Candidate.WeightExpr.rod e).bounds.hi ≤ (p.wbox e).hi := of_decide_eq_true h
  obtain ⟨lo, hi⟩ := boxes e
  exact ⟨((Rat.cast_le (K := ℝ)).mpr lo).trans (weight_contains e).1,
    (weight_contains e).2.trans ((Rat.cast_le (K := ℝ)).mpr hi)⟩

private theorem residual_contains (p : Proposal) (ok : p.rootCheck=true) (f : Vertex → ℚ) (v : Vertex) :
    Contains (p.residual f v) (flux (fun j => (f j : ℝ)) v) := by
  apply DiskCovering.Energy.Graph.IntervalMatrixPositive.sumBounds_contains
  intro e
  have h := scaleBounds_contains (wbox_sound ok e)
    (((if (edges e).1=v then f v-f (edges e).2 else 0) +
      (if (edges e).2=v then f v-f (edges e).1 else 0)) : ℚ)
  split_ifs at h ⊢ <;> push_cast at h <;> exact h

theorem model_response (p : Proposal) (ok : p.check=true) (a : Anchor) (v : Vertex) :
    |responseColumn a v-(p.column a v : ℝ)| ≤ (2000:ℝ)/10^28 := by
  obtain ⟨hk,cert⟩ := Bool.and_eq_true_iff.mp ok
  have bounds := of_decide_eq_true cert
  have z := response_error a (fun i => (p.column a i : ℝ)) (fun i => (p.wall i : ℝ)) (1/10^28)
    (by norm_num) (fun i => by
      simp only [Proposal.column, Fin.addCases_left, responseColumn, DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse]
      split_ifs <;> norm_num)
    (fun i => by simp [Proposal.wall]) (fun i => ?_) (fun i => ?_) v
  · have hwall : (p.wall v : ℝ) ≤ 2000 := by
      refine Fin.addCases (fun j => ?_) (fun i => ?_) v
      · simp [Proposal.wall]
      · have h := (Rat.cast_le (K := ℝ)).mpr (bounds.1 i).2
        simpa [Proposal.wall, Fin.addCases_right] using h
    linarith
  · have h : (1 : ℝ) ≤ (p.residual p.wall (Fin.natAdd 15 i)).lo :=
      by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (bounds.1 i).1
    exact h.trans (residual_contains p hk _ _).1
  · rcases residual_contains p hk (p.column a) (Fin.natAdd 15 i) with ⟨hl,hu⟩
    obtain ⟨h₁,h₂⟩ := bounds.2.1 a i
    have l := (Rat.cast_lt (K := ℝ)).mpr h₁
    have u := (Rat.cast_lt (K := ℝ)).mpr h₂
    push_cast at l u
    exact abs_lt.mpr ⟨l.trans_le hl, hu.trans_lt u⟩

def trueRow := difference edges (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse exactResponse)

theorem model_row (p : Proposal) (ok : p.check=true) (e : Rod) :
    mass (trueRow e - fun a => (p.dyadic e a : ℝ)) ≤ 1/10^12 ∧
    mass (fun a => (p.dyadic e a : ℝ)) ≤ 2 := by
  obtain ⟨_,cert⟩ := Bool.and_eq_true_iff.mp ok
  have hp := (of_decide_eq_true cert).2.2.1 e
  have base : (∑ a : Anchor, |(p.rod e a:ℝ)-(p.dyadic e a:ℝ)|) ≤ 1/10^13 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hp.1
    push_cast at h
    exact h
  refine ⟨?_, ?_⟩
  swap
  · have h := (Rat.cast_le (K := ℝ)).mpr hp.2.1
    push_cast at h
    exact h
  have entry (a : Anchor) :
      |trueRow e a-(p.dyadic e a : ℝ)| ≤
        2*((2000:ℝ)/10^28) + |(p.rod e a : ℝ)-(p.dyadic e a : ℝ)| := by
    have u := model_response p ok a (edges e).1
    have v := model_response p ok a (edges e).2
    have b := abs_le.mp u
    have c := abs_le.mp v
    change |responseColumn a (edges e).1 - responseColumn a (edges e).2 - _| ≤ _
    apply abs_le.mpr
    constructor <;> simp only [Proposal.rod, Rat.cast_sub] <;>
      linarith only [b.1, b.2, c.1, c.2,
        (abs_le.mp (le_refl |(p.column a (edges e).1 : ℝ) -
          (p.column a (edges e).2 : ℝ) - p.dyadic e a|)).1,
        (abs_le.mp (le_refl |(p.column a (edges e).1 : ℝ) -
          (p.column a (edges e).2 : ℝ) - p.dyadic e a|)).2]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset Anchor)) => entry a)
  rw [Finset.sum_add_distrib] at hs
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change (∑ a, |trueRow e a - (p.dyadic e a : ℝ)|) ≤ _
  linarith

theorem model_weight (p : Proposal) (ok : p.check=true) (e : Rod) :
    |criticalWeight e-(p.weight e : ℝ)| ≤ 1/10^13 := by
  obtain ⟨hk,cert⟩ := Bool.and_eq_true_iff.mp ok
  have h := (of_decide_eq_true cert).2.2.1 e
  have lo := (Rat.cast_le (K := ℝ)).mpr h.2.2.1
  push_cast at lo
  have hi := (Rat.cast_le (K := ℝ)).mpr h.2.2.2
  push_cast at hi
  have w := wbox_sound hk e
  exact abs_le.mpr ⟨by linarith [w.1],by linarith [w.2]⟩

theorem model_target (p : Proposal) (ok : p.check=true) :
    1/20 ≤ radius^2 ∧ (1/20:ℝ) ≤ p.target ∧ |radius^2-(p.target:ℝ)| ≤ 1/10^13 := by
  obtain ⟨_,hc⟩ := Bool.and_eq_true_iff.mp ok
  have h := (of_decide_eq_true hc).2.2.2
  have t := Upper.coordinate_mem 23
  rw [DiskCovering.N24.Root.radius_sq]
  have lower := (Rat.cast_le (K := ℝ)).mpr h.2.1
  have target := (Rat.cast_le (K := ℝ)).mpr h.1
  push_cast at lower target
  refine ⟨lower.trans t.1, target, ?_⟩
  have lo := (Rat.cast_le (K := ℝ)).mpr h.2.2.1
  push_cast at lo
  have hi := (Rat.cast_le (K := ℝ)).mpr h.2.2.2
  push_cast at hi
  exact abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩

end
end DiskCovering.N24.Lower.Candidate.Bernstein
