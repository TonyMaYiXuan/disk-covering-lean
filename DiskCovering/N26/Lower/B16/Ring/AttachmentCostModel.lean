module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentSupports
public import DiskCovering.N26.Lower.Residual.StarSixEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
open DiskCovering.N26.Lower.Exact (workingUpper)

open DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain DiskCovering.N26.Lower.Residual.Star DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Circle.HarmonicCircleMass
noncomputable section

def circleCost (p : Prices) (t : ℝ) : ℝ :=
  (p.circles.map (fun q => (q.2:ℝ)*testAperture ((q.1:ℝ)/40) t)).sum

def ownerCost (p : Prices) (o : ℝ) : ℝ :=
  (p.outer:ℝ)*testAperture (1/workingUpper) o + circleCost p o

def extraCost (p : Prices) : ℝ :=
  (p.circles.map (fun q => (q.2:ℝ)*
    (if 1/workingUpper-2<(q.1:ℝ)/40 then Real.arcsin (1/((q.1:ℝ)/40)) else 0))).sum

def associationCost (p : Prices) (a : DiskCovering.N26.Lower.Residual.Star.Envelope.Association) (rep : Bool) : ℝ :=
  (if rep then (1000000-(p.mix:ℝ))*angle a.w a.x + (p.mix:ℝ)/2*Real.arcsin (2/a.O)
   else 1000000*angle a.w a.x) + circleCost p a.T +
  (p.star:ℝ)*(if a.near then capMass (p.linear:ℝ) (p.quadratic:ℝ) a.T a.S (a.X^2) else 0) +
  (if rep then ownerCost p a.O/2 else ownerCost p a.O)

structure LocalBounds (p : Prices) (x : ℝ) where
  single : ℝ
  double : ℝ
  unused : ℝ
  owner : ∀ o∈Set.Icc (326/100:ℝ) (427/100), ownerCost p o≤unused
  cell : ∀ a : DiskCovering.N26.Lower.Residual.Star.Envelope.Association, a.X=x → ∀ rep : Bool,
    associationCost p a rep≤(if rep then double else single)
  surplus : circleCost p x + extraCost p + max (8*single+8*unused) (6*single+2*double+9*unused) <
    Real.pi*(1000000+(p.outer:ℝ)+(p.star:ℝ)+(p.circles.map (fun q => (q.2:ℝ))).sum)

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
