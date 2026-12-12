module

public import DiskCovering.N24.Lower.Minimality.SupportPrices
meta import DiskCovering.N24.Lower.Minimality.SupportPrices

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenGapData
open Energy.SupportCapacity

abbrev r : ℚ := 245301651/1000000000
abbrev cap : ℚ := 9861/125000

def lattice (x : ℕ) : ℚ := (x:ℚ)/1000000000000
def iv (a b : ℕ) : Exact.Interval.Bounds := ⟨lattice a,lattice b⟩

def tangent : Energy.SupportCapacity.TangentCertificate.Certificate := ⟨.F, lattice 48334666666, lattice 147129659314, lattice 174404346713, lattice 564288310622, iv 151264960837 151264960838, iv 988493253200 988493253201, iv 445937551852 445937551853, iv 193110879046 193110879048, iv 2007151163054 2007151163068⟩
theorem checked : Energy.SupportCapacity.TangentCertificate.check r cap tangent=true := by native_decide
theorem margin : 92/125 < 2*(31415/10000)*(1-6*tangent.intercept+tangent.price*(1-9*cap)) := by decide +kernel

end DiskCovering.N24.Lower.B15.Radial.SevenGapData
