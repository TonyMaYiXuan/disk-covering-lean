module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Rods
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.N30.Lower.Classification.TwoFan.RadialPricing

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan

open TwoFan.Prices.Radial
open Energy.Graph.Exact.CyclicAngleTransport Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

structure Metric where
  r : Fin 10
  a : Fin 9→ℝ
  g : Fin 9→ℝ
  t : Fin 9→ℝ
  z : Fin 34→Point
  phase : ℝ
  anchors : ∀ i,z (anchorNode i)=polarPoint ((L:ℝ)+t i) (phase+anglePrefix g i)
  rods : ∀ e,sqDist (z (rod e).1) (z (rod e).2)≤1
  wind : (∑ i,g i)=2*Real.pi
  gap_cap : ∀ i,g i≤(gapCap r i:ℝ)
  angle_price : ∀ i,g i≤0.794-1.03*(a (group r i)^2+a (group r (next i))^2)
  bounds : ∀ i,0≤a i ∧ a i≤(usableCap r i:ℝ)
  total : Real.pi-(if r=0 then 8 else 9)*0.219806≤∑ i,a i
  excess : ∀ i,load (a (group r i))≤t i
  pair : r≠0 → (extraRate:ℝ)*(g (repeated r))^2 ≤
    t (repeated r)-load (a (group r (repeated r)))+
    (t (next (repeated r))-load (a (group r (next (repeated r)))))

end
end DiskCovering.N30.Lower.Classification.ThreeFan
