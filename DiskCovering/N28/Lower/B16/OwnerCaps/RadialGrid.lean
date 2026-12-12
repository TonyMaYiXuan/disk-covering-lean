module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialData
public import DiskCovering.N28.Lower.Minimality.ThreeFanPrice
public import DiskCovering.N28.Lower.B15.ChordPrice
meta import DiskCovering.N28.Lower.B16.OwnerCaps.RadialData
meta import DiskCovering.N28.Lower.Minimality.ThreeFanPrice
meta import DiskCovering.N28.Lower.B15.ChordPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Grid
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Minimality.ThreeFan
abbrev Cell := Fin 256
abbrev Angle := Fin 512
abbrev Tangent := Fin 150
abbrev Bin := Fin 511
def read (p : Exact.Certificate.CompactData.Payload) := (Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt)).getD #[]
def angles := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.angles
def radii := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.radii
def tangents := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.tangents
def fineAngles := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.fineAngles
def products := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.endProducts
def sines := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.sines
def halfSines := read DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Data.halfSines
attribute [irreducible] angles radii tangents fineAngles products sines halfSines
def num (a : Array Int) (i : Nat) : ℚ := (a[i]?.getD 0:ℚ)/10^6
def r (i : Cell) := num radii i.val
def R (i : Cell) := r i+3908/10^6
def ang (i : Cell) := 10*num angles i.val
def u (k : Tangent) := num tangents (4*k.val)
def v (k : Tangent) := num tangents (4*k.val+1)
def c (k : Tangent) := num tangents (4*k.val+2)
def b (k : Tangent) := num tangents (4*k.val+3)
def z (k : Tangent) : ℚ := (k.val+1)/50
def band (i j : Cell) : Bin := ⟨i.val+j.val,by omega⟩
def lowerA : ℚ := 129903810567/10^11
def upperA : ℚ := 129904/100000
def t (a : Angle) : ℚ := (5*a.val)/(4*512)
def T (a : Angle) : ℚ := 5*(a.val+1)/(4*512)
def sinLo (a : Angle) := num sines a.val
def halfLo (a : Angle) := num halfSines a.val

def diff (i j : Cell) := max (R i-r j) (R j-r i)
def chordMax (i j : Cell) := (diff i j)^2+R i*R j*(ang i+ang j)^2
def index (i j : Cell) : Tangent :=
  ⟨min 149 ((50*chordMax i j+1/2).floor.toNat-1),by omega⟩
def prod (m : Bin) := num products m.val
def chord (m : Bin) (a : Angle) := 4*prod m*(halfLo a)^2
def fine (i : Fin 512) : Cell := ⟨i.val/2,by omega⟩
def footprintOK (i : Fin 512) : Prop :=
  let l := Classification.SupportPrice.left i
  let b := Classification.SupportPrice.left (i.val+1)
  let c := Classification.SupportPrice.cosine (ang (fine i))
  let k := 1-upperRadiusQ^2
  c^2≤k ∨ (b≤c ∧ 2*c*b≤b^2+k) ∨ (c≤l ∧ 2*c*l≤l^2+k)
private instance (i : Fin 512) : Decidable (footprintOK i) := by unfold footprintOK; infer_instance
theorem cells : ∀ i : Fin 512, r (fine i)*upperRadiusQ≤Classification.SupportPrice.left i ∧
    Classification.SupportPrice.left (i.val+1)≤R (fine i)*upperRadiusQ ∧ footprintOK i := by native_decide
theorem radii_ok : ∀ i : Cell,0<r i ∧ r i≤R i ∧ R i<5 ∧ 0≤ang i ∧ ang i<1/4 := by native_decide
theorem tangent_ok : ∀ k : Tangent,0<u k ∧ 0<v k ∧ 0≤b k ∧
    u k/4+(z k^2+v k^2)/(8*v k)≤c k ∧ 1/(4*u k)+(4-2*z k)/(8*v k)≤b k := by native_decide
theorem end_cells : ∀ i j : Cell,0≤prod (band i j) ∧ prod (band i j)≤r i*r j := by native_decide
theorem sine_ok : ∀ a : Angle,0≤sinLo a ∧ sinLo a≤L (t a) ∧ 0≤halfLo a ∧ halfLo a≤L (t a/2) := by native_decide

def fineAngle (i : Fin 512) := 10*num fineAngles i.val
private def footprint (i : Fin 512) : Prop :=
  let l := Classification.SupportPrice.left i
  let b := Classification.SupportPrice.left (i.val+1)
  let c := Classification.SupportPrice.cosine (fineAngle i)
  let k := 1-upperRadiusQ^2
  c^2≤k ∨ (b≤c ∧ 2*c*b≤b^2+k) ∨ (c≤l ∧ 2*c*l≤l^2+k)
private instance (i : Fin 512) : Decidable (footprint i) := by unfold footprint; infer_instance
private theorem fine_ok : ∀ i,0≤fineAngle i ∧ fineAngle i≤1 ∧ footprint i := by native_decide
theorem physical_fine (p : Point) (i : Fin 512) (lo : (Classification.SupportPrice.left i:ℝ)≤length p)
    (hi : length p≤(Classification.SupportPrice.left (i.val+1):ℝ)) (hp : 0<length p) :
    Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius p≤(fineAngle i:ℝ) :=
  Classification.SupportPrice.angle_in_box _ _ _ _ lo hi hp (fine_ok i).1 (fine_ok i).2.1 (fine_ok i).2.2

end DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Grid
