module

public import DiskCovering.N6.Root.Contacts
public import DiskCovering.N6.Root.BoxContraction3
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! The exact three-variable root box and stationary system for the retained six-disk construction.
Existence, uniqueness, and equality to an actual covering are separate obligations. -/

namespace DiskCovering.N6.Root

noncomputable section

def aCenter : ℚ := (520041224741328932998270358910273727296744165943 : ℚ) / 1000000000000000000000000000000000000000000000000
def bCenter : ℚ := (561787431647540797334384040721379124883743620869 : ℚ) / 1000000000000000000000000000000000000000000000000
def rCenter : ℚ := (555905211416588704826295550696593022961386118197 : ℚ) / 1000000000000000000000000000000000000000000000000
def boxRadius : ℚ := (1 : ℚ) / 100000000000000000000000000000000

def rootCenter : Point3 := (((aCenter : ℝ), (bCenter : ℝ)), (rCenter : ℝ))
def rootLower : Point3 := ((((aCenter-boxRadius : ℚ) : ℝ),
    ((bCenter-boxRadius : ℚ) : ℝ)), ((rCenter-boxRadius : ℚ) : ℝ))
def rootUpper : Point3 := ((((aCenter+boxRadius : ℚ) : ℝ),
    ((bCenter+boxRadius : ℚ) : ℝ)), ((rCenter+boxRadius : ℚ) : ℝ))

def InRootBox (p : Point3) : Prop := p ∈ Box3 rootLower rootUpper

def rootSystem (p : Point3) : Point3 :=
  ((contactResidual p.1.1 p.1.2 p.2,
    deriv (fun u => contactResidual u p.1.2 p.2) p.1.1),
    deriv (fun u => contactResidual p.1.1 u p.2) p.1.2)

end
end DiskCovering.N6.Root
