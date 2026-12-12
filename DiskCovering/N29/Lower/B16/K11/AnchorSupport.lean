module

public import DiskCovering.N29.Lower.B16.K11.ShiftSources
public import DiskCovering.N29.Lower.B16.K11.OuterRows
public import DiskCovering.N29.Lower.B15.Small
meta import DiskCovering.N29.Lower.B16.K11.ShiftSources
meta import DiskCovering.N29.Lower.B16.K11.OuterRows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcTurnCap positiveOwners)
open Geometry.Basic (cross dot sqNorm)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide

open scoped BigOperators Classical
noncomputable section
def charge (q : O→Point) :=(∑ i,(cross (q i) (q (i+1))+sqDist (q i) (q (i+1))/4))/2
theorem charged_table : DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2/16) ⟨sinLower,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2/16) ⟨-1,cosUpper⟩=true ∧
    chargedFloor≤16*(sinLower+(1-cosUpper)/2)/2:=by native_decide

theorem charged {q : O→Point} {v : O→ℝ} (H : K9.Classification.SixteenNinePlain.Ordered q v) : (chargedFloor:ℝ)≤charge q:=by
  have range (i : O) : v i∈Set.Icc (0:ℝ) (449/1000):=by
    have hi:=H.capped i;norm_num [arcTurnCap] at hi
    exact ⟨H.nonnegative i,by linarith only [hi,Real.pi_lt_d4]⟩
  have J:=B15.Classification.FifteenSmall.convex.map_sum_le (w:=fun _ : O=>(1/16:ℝ)) (t:=Finset.univ) (fun _ _=>by norm_num) (by norm_num) (fun i _=>range i)
  simp only [smul_eq_mul,←Finset.mul_sum,H.degree_one] at J
  have s:=(DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound charged_table.1).1
  have c:=(DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound charged_table.2.1).2
  have term (i : O) : cross (q i) (q (i+1))+sqDist (q i) (q (i+1))/4=B15.Classification.FifteenSmall.h (v i):=by
    rw [H.transport i]
    have unit:=H.unit_length i
    dsimp only [Residual.Receiver00.rotate,cross,sqDist,B15.Classification.FifteenSmall.h,sqNorm] at unit ⊢
    have trig:=Real.sin_sq_add_cos_sq (v i)
    linear_combination (norm := ring_nf) (Real.sin (v i)+(1-Real.cos (v i))/2)*unit+
      (((q i).1)^2+((q i).2)^2)/4*trig
  simp only [charge,term]
  rw [show (1/16:ℝ)*(2*Real.pi)=Real.pi*(2/16) by ring,B15.Classification.FifteenSmall.h] at J
  have low:(chargedFloor:ℝ)≤16*((sinLower:ℝ)+(1-(cosUpper:ℝ))/2)/2:=by exact_mod_cast charged_table.2.2
  norm_num at J s c
  linarith only [low,J,s,c]

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}
theorem angles {i : Id} (Z : Placed W (g i) b a) (hr : 0 ≤ r) (cap : r ≤ (Root.cap : ℝ))
    (live : (anchored i).isSome = true) (u j : O) (fwd : u < j) :
    let p := phase (matrixAt (g i)) u j;
    -(p.cosine : ℝ) * dot (Z.z (anchor u)) (Z.z (anchor j)) -
      (p.sine : ℝ) * cross (Z.z (anchor u)) (Z.z (anchor j)) ≤ (p.intercept : ℝ) := by
  obtain ⟨C⟩ := circle Z.order
  exact window_prices (i := i) C Z.seams Z.faceCost
    (fun j => ⟨Z.order.nonnegative j, Z.order.capped j⟩) hr cap live u j fwd
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
