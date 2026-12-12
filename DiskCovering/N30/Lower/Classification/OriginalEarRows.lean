module

public import DiskCovering.N30.Lower.Classification.OwnerTriangle
meta import DiskCovering.N30.Lower.Classification.OwnerTriangle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OriginalEarPrice
open Root (upperRadiusQ)

structure Tariff where
  slope : ℚ
  intercept : ℚ
  debit : ℚ

def sixteen : Tariff:=⟨2.445,0.690,0.470⟩
def seventeen : Tariff:=⟨1.771,0.404,0.278⟩
def eighteen : Tariff:=⟨1.446,0.270,0.190⟩

def scale : ℚ:=2*upperRadiusQ^2
def coefficient (p : Tariff) : ℚ:=(p.slope-DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate)/1.769+scale
def loss (p : Tariff) : ℚ:=2*p.intercept+2*DiskCovering.N30.Lower.Classification.AngleSupport.charge-p.debit

def check (p : Tariff) : Bool :=
  DiskCovering.N30.Lower.Classification.AngleSupport.check p.slope p.intercept 19 0 (1/2) &&
  decide (1≤p.slope ∧ 0≤p.intercept ∧ DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate≤p.slope ∧ 0≤loss p ∧
    (coefficient p)^2+scale^2≤(loss p)^2)

theorem checked : check sixteen=true ∧ check seventeen=true ∧ check eighteen=true := by native_decide

end DiskCovering.N30.Lower.Classification.OriginalEarPrice
