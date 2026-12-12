module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaPhase
public import DiskCovering.N29.Lower.B15.Small
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaPhase
meta import DiskCovering.N29.Lower.B15.Small

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical
noncomputable section

def floorCharge : ℚ := 3357547187621/10^12
def charge (q : Slot→Point) := (∑ i : Slot,(cross (q i) (q (i+1))+sqDist (q i) (q (i+1))/4))/2

theorem jensen {q : Slot→Point} {g : Slot→ℝ} (H : OrderedAnchors q g) : (floorCharge:ℝ)≤charge q := by
  have range (i : Slot) : g i∈Set.Icc (0:ℝ) (449/1000) := by
    have hi := H.capped i
    norm_num [DiskCovering.N29.Lower.Residual.Receiver00.cap] at hi
    exact ⟨H.nonnegative i,by linarith only [hi,Real.pi_lt_d4]⟩
  have J := B15.Classification.FifteenSmall.convex.map_sum_le (w:=fun _ : Slot => (1/17:ℝ)) (t:=Finset.univ)
    (fun _ _ => by norm_num) (by norm_num) (fun i _ => range i)
  simp only [smul_eq_mul,←Finset.mul_sum,H.degree_one] at J
  have S := (Exact.Interval.RationalTrig.sinTurnBounds_sound (1/17) (36124166618715/10^14) 1 (by native_decide)).1
  have C := (Exact.Interval.RationalTrig.cosTurnBounds_sound (1/17) (-1) (93247222940436/10^14) (by native_decide)).2
  have term (i : Slot) : cross (q i) (q (i+1))+sqDist (q i) (q (i+1))/4=B15.Classification.FifteenSmall.h (g i) := by
    have t := H.transport i
    change q (i+1)=rotate (g i) (q i) at t
    rw [t]
    have unit := H.unit_length i
    dsimp only [rotate,cross,sqDist,B15.Classification.FifteenSmall.h,normSq] at unit ⊢
    have trig := Real.sin_sq_add_cos_sq (g i)
    linear_combination (norm := ring_nf) (Real.sin (g i)+(1-Real.cos (g i))/2)*unit+
      (((q i).1)^2+((q i).2)^2)/4*trig
  simp only [charge,term]
  rw [show (1/17:ℝ)*(2*Real.pi)=2*Real.pi*(1/17) by ring,B15.Classification.FifteenSmall.h] at J
  norm_num [floorCharge] at S C ⊢
  linarith only [J,S,C]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem original_charge (K : CanonicalAnnulus Y) : (floorCharge:ℝ)≤charge (anchor K) := by
  obtain ⟨g,ordered⟩ := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.ordered K
  exact jensen ordered

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
