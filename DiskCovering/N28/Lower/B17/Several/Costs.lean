module

public import DiskCovering.N28.Lower.B17.Several.PriceData
public import DiskCovering.N28.Lower.B17.Several.Envelope
meta import DiskCovering.N28.Lower.B17.Several.PriceData
meta import DiskCovering.N28.Lower.B17.Several.Envelope

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Price
open DiskCovering.N28.Lower.B17.OneEar (Cell Angle t next lowerBox upperBox legFee)
open B16.OwnerCaps.Radial.Grid (read num upperA Tangent)
open B18.K8.EightShell.Price (edgeBox rounded cosine)
open Minimality.ThreeFan (L)
abbrev Bin:=Fin 32
abbrev Seed:=Fin 8
def slope : ℚ:=1121/100
def toBin (i : Cell) : Bin:=⟨i.val/32,by omega⟩
def seedOf (i : Bin) : Seed:=⟨i.val/4,by omega⟩
def radiusData:=read DiskCovering.N28.Lower.B17.Several.PriceData.radius
def edgeData:=read DiskCovering.N28.Lower.B17.Several.PriceData.regular
def cutData:=read DiskCovering.N28.Lower.B17.Several.PriceData.cut
def pathData:=read DiskCovering.N28.Lower.B17.Several.PriceData.potentials
attribute [irreducible] radiusData edgeData cutData pathData
def low (i : Bin):=num radiusData (3*i.val)
def high (i : Bin):=num radiusData (3*i.val+1)
def foot (i : Bin):=num radiusData (3*i.val+2)
def edge (i j : Bin):=num edgeData (32*i.val+j.val)
def cut (i j : Bin):=num cutData (32*i.val+j.val)
def V (s : Seed) (n e : Nat) (i : Bin):=num pathData (32*(9*(18*s.val+n)+e)+i.val)
def width (i j : Bin):=foot i+foot j
def diff (i j : Bin):=max (high i-low j) (high j-low i)
def z (i j : Bin):=(diff i j)^2+2*high i*high j*(1-rounded (cosine (width i j)))
def tag (i j : Bin):Tangent:=⟨min 149 ((50*z i j+1/2).floor.toNat-1),by omega⟩
theorem bins : ∀ i : Cell,let b:=toBin i
    0<low b ∧ low b≤DiskCovering.N28.Lower.B17.OneEar.r i ∧ DiskCovering.N28.Lower.B17.OneEar.R i≤high b ∧
    DiskCovering.N28.Lower.B17.OneEar.S i≤foot b ∧ foot b≤228/1000 :=by native_decide
theorem products : ∀ i j : Bin,low i*low j≤2*slope :=by native_decide
theorem edge_bound : ∀ i j : Bin,edge i j≤edgeBox slope (low i) (low j) (high i) (high j) (width i j) (tag i j) :=by native_decide
def works (i j : Bin) (a : Angle) : Prop :=
  foot i+foot j+456/1000<t a ∨ 4<lowerBox (low i) (high i) (low j) (high j) a ∨
    cut i j≤low i*low j*L (next a)/2+
      legFee (lowerBox (low i) (high i) (low j) (high j) a)
             (upperBox (low i) (high i) (low j) (high j) a)-slope*next a
instance (i j : Bin) (a : Angle) : Decidable (works i j a):=by unfold works;infer_instance
theorem cut_bound (i : Bin) : ∀ (j : Bin) (a : Angle),works i j a :=by revert i; native_decide

theorem base (i : Bin) : V (seedOf i) 0 0 i≤0 :=by revert i; native_decide
theorem normal (s : Seed) (n : Fin 17) (e : Fin 9) :
    2*e.val≤n.val → ∀ i j : Bin,V s (n.val+1) e.val i≤edge i j+V s n.val e.val j:=by
  revert s n e; native_decide
theorem jump (s : Seed) (n : Fin 16) (e : Fin 8) :
    2*e.val≤n.val → ∀ i j : Bin,V s (n.val+2) (e.val+1) i≤cut i j+V s n.val e.val j:=by
  revert s n e; native_decide
theorem finish (e : Fin 9) : 3≤e.val → ∀ i : Bin,
    (37-(e.val:ℚ))*upperA<V (seedOf i) 17 e.val i+2*(3141592/10^6)*slope :=by
  revert e; native_decide
end DiskCovering.N28.Lower.B17.Several.Price
