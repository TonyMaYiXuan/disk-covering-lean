module

public import DiskCovering.N28.Lower.B17.FourCutData
public import DiskCovering.N28.Lower.B17.FiveStepPrice
meta import DiskCovering.N28.Lower.B17.FourCutData
meta import DiskCovering.N28.Lower.B17.FiveStepPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FourCut
open B16.OwnerCaps.Radial.Grid (Cell Tangent Bin r R ang c b diff chordMax index band lowerA upperA read num)
open Minimality.ThreeFan (L)

abbrev Slab := Fin 2401
abbrev Angle := Fin 1024
def price : ℚ := 23/2
def remaining := read Data.values
def ends := read Data.ends
def masses := read Data.product
def taxes := read Data.legTax
def radii := read Data.legRadius
def curved := read Data.legCurve
def sags := read Data.sag
def sn := read Data.sines
def hn := read Data.halfSines
attribute [irreducible] remaining ends masses taxes radii curved sags sn hn

def ordinary (i j : Cell) :=
  let t:=ang i+ang j
  let k:=index i j
  lowerA-c k+min (-(b k)*(diff i j)^2) (r i*r j*(t-t^3/6)/2-price*t-(b k)*chordMax i j)
def plain (i j : Cell) :=
  let t:=ang i+ang j
  min 0 (r i*r j*(t-t^3/6)/2-price*t)

def value (n : Nat) (skip : Bool) (i : Cell) := num remaining ((2*n+if skip then 1 else 0)*256+i.val)
def profit (m : Bin) := num ends m.val
def mass (m : Bin) := num masses m.val

def xCap (j : Slab) := num radii j.val
def yCap (j : Slab) := num curved j.val
def tax (j : Slab) := num taxes j.val
def sag (j : Slab) := num sags j.val
def lo (j : Slab) : ℚ := ((j.val*10^6/600:Nat):ℚ)/10^6
def hi (j : Slab) : ℚ := ((min (4*10^6) (((j.val+1)*10^6+599)/600):Nat):ℚ)/10^6
def peak (j : Slab) := max (lo j) (min 2 (hi j))
def atAngle (a : Angle) : ℚ := 5*a.val/(4*1024)
def above (a : Angle) : ℚ := 5*(a.val+1)/(4*1024)
def sinLo (a : Angle) := num sn a.val
def halfLo (a : Angle) := num hn a.val
def chord (m : Bin) (a : Angle) := mass m*(halfLo a)^2
def indexZ (m : Bin) (a : Angle) : Slab := ⟨min 2400 (600*chord m a).floor.toNat,by omega⟩
def longLeg (k j : Slab) : Prop :=
  0≤sag k+tax j ∧
   (if 2*lo k≤hi j then hi j≤2*(sag k+tax j) else lo k*(hi j-lo k)≤(sag k+tax j)^2)
instance (k j : Slab) : Decidable (longLeg k j) := by unfold longLeg; infer_instance

theorem base : ∀ j : Cell,value 0 false j=0 ∧ value 0 true j=0 := by native_decide
theorem transitions (n : Fin 7) : ∀ i j : Cell,
    value (n.val+1) false i≤ordinary i j+value n.val false j ∧
    value (n.val+1) true i≤ordinary i j+value n.val true j ∧
    value (n.val+1) true i≤plain i j+value n.val false j := by revert n; native_decide

theorem end_data : ∀ i j : Cell,0≤mass (band i j) ∧ mass (band i j)≤r i*r j ∧
    profit (band i j)≤value 6 false i+value 7 true j ∧
    profit (band i j)≤value 6 true i+value 7 false j := by native_decide
theorem coarse : ∀ j : Slab,lo j≤j.val/600 ∧ min 4 ((j.val+1)/600:ℚ)≤hi j ∧
    lo j≤hi j ∧ 0≤xCap j ∧ 0≤yCap j ∧ hi j≤(xCap j)^2 ∧
    (peak j)*(4-peak j)≤(yCap j)^2 ∧
    (tax j=0 ∨ tax j≤2*lowerA-xCap j-yCap j/2) := by native_decide

/-- Local quadratics in z and the mean of the two true squared leg lengths. -/
theorem leg_grid : ∀ k j : Slab,k≤j → longLeg k j := by native_decide

theorem angles : ∀ a : Angle,0≤sinLo a ∧ sinLo a≤L (atAngle a) ∧
    0≤halfLo a ∧ halfLo a≤L (atAngle a/2) := by native_decide

def endTest (m : Bin) (a : Angle) :=
  4<chord m a ∨ (((indexZ m a).val:ℚ)/600≤chord m a ∧ lo (indexZ m a)≤chord m a ∧ sag (indexZ m a)<
    profit m+mass m*sinLo a/2+price*(2*(3141592/10^6)-above a)-33*upperA)
instance (m : Bin) (a : Angle) : Decidable (endTest m a) := by unfold endTest; infer_instance
theorem end_test : ∀m : Bin,∀a : Angle,endTest m a := by native_decide

end DiskCovering.N28.Lower.B17.FourCut
