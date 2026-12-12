module

public import DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid
public import DiskCovering.N28.Lower.Candidate.Bernstein.Grouping
public import DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart
meta import DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Grouping
meta import DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein.ModeBounds
open DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart DiskCovering.N28.Lower.Candidate.Bernstein.Grouping DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid DiskCovering.N28.Lower.Candidate.GapChart
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.N28.Lower.Candidate.ChordBudget DiskCovering.N28.Lower.Candidate.Fourier DiskCovering.Energy.Analytic.CosinePolynomial
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def geo (m : Mode) : DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid.Key :=
  ⟨⟨(moment m-8*mid2 m+14).toNat%29,Nat.mod_lt _ (by decide)⟩,
   ⟨(rad m-1).toNat%2,Nat.mod_lt _ (by decide)⟩,
   ⟨(mid2 m+2).toNat%3,Nat.mod_lt _ (by decide)⟩⟩

def sg (m : Mode) : Bool := decide (0 ≤ -coeffQ m)

def slot (m : Mode) (i j : Fin 16) : Fin 6 :=
  let p := (m.posMask.testBit i.val).toNat + (m.posMask.testBit j.val).toNat
  let n := (m.negMask.testBit i.val).toNat + (m.negMask.testBit j.val).toNat
  ⟨((if p=0 then 0 else if p=1 then 3 else 5)+n)%6,Nat.mod_lt _ (by decide)⟩

def keyFacts (m : Mode) : Prop :=
  K (geo m) = moment m-8*mid2 m ∧ M (geo m) = mid2 m ∧
  span (geo m) = (rad m:ℚ)

def pairFacts (m : Mode) (i j : Fin 16) : Prop :=
  let v := slot m i j
  scalar m (min i j,max i j) = m.bounds.getD v.val 0 ∧
  (pair v).1+(pair v).2 = sign m i+sign m j ∧
  (pair v).1*(pair v).2 = sign m i*sign m j

instance (m : Mode) : Decidable (keyFacts m) := by unfold keyFacts; infer_instance
instance (m : Mode) (i j : Fin 16) : Decidable (pairFacts m i j) := by unfold pairFacts; infer_instance

def boundFacts (m : Mode) : Prop := ∀ v : Fin 6,
  ((m.bounds.getD v.val 0: Int):ℚ)/10^30 ≤ |coeffQ m| * atKey (geo m) (sg m) v

instance (m : Mode) : Decidable (boundFacts m) := by unfold boundFacts; infer_instance

private theorem layouts_ok : actualModes.all (fun m => decide (keyFacts m ∧
    ∀ i j : Fin 16, pairFacts m i j)) = true := by native_decide

private theorem bounds_ok : actualModes.all (fun m => decide (boundFacts m)) = true := by native_decide

noncomputable section

private theorem scalar_lower (m : Mode) (hm : m∈actualModes) (i j : Fin 16) :
    (scalar m (min i j,max i j):ℝ)/10^30 ≤
    DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.lowerCoeff (z m) (-(coeffQ m:ℝ)) (DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m) (R m) i j := by
  obtain ⟨hk,hp⟩ := of_decide_eq_true (List.all_eq_true.mp layouts_ok m hm)
  let v := slot m i j
  obtain ⟨hval,hadd,hmul⟩ := hp i j
  have hnum := of_decide_eq_true (List.all_eq_true.mp bounds_ok m hm) v
  have hreal : (scalar m (min i j,max i j):ℝ)/10^30 ≤
      |(coeffQ m:ℝ)| * (atKey (geo m) (sg m) v:ℝ) := by
    rw [hval]
    exact_mod_cast hnum
  have hr : DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid.radius (geo m) = R m := by
    unfold DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid.radius R surplus DiskCovering.N28.Lower.Candidate.ChordBudget.cap capQ
    rw [hk.2.2]
    push_cast
    ring
  have hc : DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid.center (geo m) = DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m := by
    unfold DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid.center DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center DiskCovering.N28.Lower.Candidate.ChordBudget.cap capQ
    rw [hk.1,hk.2.1]
    push_cast
    ring
  have hsum : ((pair v).1:ℝ)+(pair v).2 = z m i+z m j := by
    unfold z
    exact_mod_cast hadd
  have hprod : ((pair v).1:ℝ)*(pair v).2 = z m i*z m j := by
    unfold z
    exact_mod_cast hmul
  apply hreal.trans
  apply (mul_le_mul_of_nonneg_left (atKey_sound (geo m) (sg m) v) (abs_nonneg _)).trans_eq
  unfold unitValue DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.lowerCoeff DiskCovering.Energy.Analytic.QuadraticSimplex.polar
  rw [hc,hr]
  by_cases h : (0:ℚ) ≤ -coeffQ m
  · have h' : (coeffQ m:ℝ) ≤ 0 := by exact_mod_cast (by linarith : coeffQ m ≤ 0)
    simp [sg,h,abs_of_nonpos h',abs_neg]
    linear_combination ((coeffQ m:ℝ)*Real.sin (DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m)*DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.coeff (R m) 1/2)*hsum -
      (2*(coeffQ m:ℝ)*Real.cos (DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m)*DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.coeff (R m) 2)*hprod
  · have h' : (0:ℝ) ≤ coeffQ m := by exact_mod_cast (by linarith : 0 ≤ coeffQ m)
    simp [sg,h,abs_of_nonneg h',abs_neg]
    linear_combination ((coeffQ m:ℝ)*Real.sin (DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m)*DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.coeff (R m) 1/2)*hsum -
      (2*(coeffQ m:ℝ)*Real.cos (DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m)*DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.coeff (R m) 2)*hprod

theorem on_chart (a : ℝ) (g x : Fin 16 → ℝ) (v : Fin 15 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i=1) (hg : ∀ i, g i=cap-surplus*x i) :
    wholeValue x v ≤ second rawFrequencyReal dyadicCoefficients (lift a g) (Fin.cases 0 v) := by
  apply hessian_minorant
  intro m hm
  rw [phase_eq m hm a g x hs hg]
  simpa only [scalarPolynomial,DiskCovering.Energy.Analytic.QuadraticSimplex.average,mul_div_assoc] using
    DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev.mode_lower x (z m) (-(coeffQ m:ℝ)) (DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart.center m) (R m)
      hx hs (abs_z m hm) (radius_nonneg m hm)
      (fun i j => (scalar m (min i j,max i j):ℝ)/10^30) (scalar_lower m hm)

theorem ordered (a : ℝ) (g : Fin 16 → ℝ) (v : Fin 15 → ℝ)
    (hcap : ∀ j, g j ≤ cap) (hwind : ∑ j, g j=2*Real.pi) :
    ∃ x : Fin 16 → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i)=1 ∧
      wholeValue x v ≤ second rawFrequencyReal dyadicCoefficients (lift a g) (Fin.cases 0 v) := by
  obtain ⟨hx,hs,hg⟩ := coordinates g hcap hwind
  exact ⟨coordinate g,hx,hs,on_chart a g _ v hx hs hg⟩

end
end DiskCovering.N28.Lower.Candidate.Bernstein.ModeBounds
