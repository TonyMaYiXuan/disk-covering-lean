module

public import DiskCovering.N28.Lower.B18.K8.PricesData
public import DiskCovering.N28.Lower.B18.ShellSupport
meta import DiskCovering.N28.Lower.B18.K8.PricesData
meta import DiskCovering.N28.Lower.B18.ShellSupport

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell.Price
open Root (upperRadiusQ)
open B16.OwnerCaps.Radial.Grid (Tangent)
open Minimality.ThreeFan
abbrev Cell := Fin 512
abbrev Box := Fin 2048

def loArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.low
def hiArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.high
def hArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.height
def vArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.via
def sArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.sinLeft
def cArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.cosUpper
def eArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.thetaUpper
def minArr:=B16.OwnerCaps.Radial.Grid.read DiskCovering.N28.Lower.B18.K8.EightShell.Data.minima
attribute [irreducible] loArr hiArr hArr vArr sArr cArr eArr minArr

def r (i : Cell):=B16.OwnerCaps.Radial.Grid.num loArr i.val
def R (i : Cell):=B16.OwnerCaps.Radial.Grid.num hiArr i.val
def H (i : Cell):=B16.OwnerCaps.Radial.Grid.num hArr i.val
def V (i : Cell):=B16.OwnerCaps.Radial.Grid.num vArr i.val
def S (i : Cell):=B16.OwnerCaps.Radial.Grid.fineAngle i
def sn (t : Box):=B16.OwnerCaps.Radial.Grid.num sArr t.val
def cs (t : Box):=B16.OwnerCaps.Radial.Grid.num cArr t.val
def hi (t : Box):=B16.OwnerCaps.Radial.Grid.num eArr t.val
def left (t : Box) : ℚ:=1/3+31*(t.val:ℚ)/(60*2048)
def right (t : Box) : ℚ:=1/3+31*((t.val:ℚ)+1)/(60*2048)
def m₁:=B16.OwnerCaps.Radial.Grid.num minArr 0
def m₂:=B16.OwnerCaps.Radial.Grid.num minArr 1
def m₃:=B16.OwnerCaps.Radial.Grid.num minArr 2
def cosine (x : ℚ):=let q:=1-x^2/32; let h:=2*q^2-1; 2*h^2-1
def rounded (x : ℚ) : ℚ:=((x*10^6).floor:ℚ)/10^6
def s (i j : Cell):=S i+S j
def dist (i j : Cell):=max (R i-r j) (R j-r i)
def g (i j : Cell):=(dist i j)^2+2*R i*R j*(1-rounded (cosine (s i j)))
def tag (i j : Cell) : Tangent:=⟨min 149 ((50*g i j+1/2).floor.toNat-1),by omega⟩
def E (i j : Cell):=let k:=tag i j; let p:=r i*r j
  B16.OwnerCaps.Radial.Grid.lowerA-B16.OwnerCaps.Radial.Grid.c k+min (-(B16.OwnerCaps.Radial.Grid.b k)*(dist i j)^2)
    (p*rounded (L (s i j))/2-12*s i j-B16.OwnerCaps.Radial.Grid.b k*g i j)

def edgeAt (p₀ : ℚ) (i j : Cell):=let k:=tag i j; let p:=r i*r j
  B16.OwnerCaps.Radial.Grid.lowerA-B16.OwnerCaps.Radial.Grid.c k+min (-(B16.OwnerCaps.Radial.Grid.b k)*(dist i j)^2)
    (p*rounded (L (s i j))/2-p₀*s i j-B16.OwnerCaps.Radial.Grid.b k*g i j)

def w (i : Cell):=r i-1
def K (i : Cell) (t : Box):=2*((8/5)*H i+9*hi t)/sn t
def shellTest (i : Cell) (t : Box) : Prop:=
  (w i)^2*(1-cs t)>2 ∨ (8/5)*H i+9*hi t≤0 ∨
    (1+K i t*cs t≤(w i)^2 ∧ K i t≤1+(w i)^2*cs t ∧
      ((w i)^2-1+K i t)^2>2*(w i)^2*K i t*(1+cs t))
instance (i : Cell) (t : Box) : Decidable (shellTest i t) := by unfold shellTest; infer_instance

def join (a : Fin 64) (b : Fin 8) : Cell:=⟨8*a.val+b.val,by omega⟩
private theorem all_shell (a : Fin 64) : ∀ (b : Fin 8) (t : Box),shellTest (join a b) t := by
  revert a; native_decide
private theorem all_edges (a : Fin 64) : ∀ (b : Fin 8) (j : Cell),let i:=join a b
    V i≤H j+E i j ∧ m₃≤V i+E i j+V j := by
  revert a; native_decide
private theorem rep (i : Cell):join ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩=i:=Fin.ext (by dsimp [join]; omega)
theorem shell (i : Cell) (t : Box):shellTest i t:=by
  simpa only [rep] using all_shell ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩ t
theorem edges (i j : Cell) : V i≤H j+E i j ∧ m₃≤V i+E i j+V j :=by
  simpa only [rep] using all_edges ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩ j
theorem ends : ∀ i : Cell,m₁≤H i+V i ∧ m₂≤2*V i :=by native_decide
theorem radial : ∀ i : Cell,r i*upperRadiusQ≤Classification.SupportPrice.left i ∧
    Classification.SupportPrice.left (i.val+1)≤R i*upperRadiusQ ∧ 3<r i ∧ r i≤R i ∧ 0≤S i ∧ S i<1/4 :=by native_decide
theorem angles : ∀ t : Box,0<sn t ∧ 0≤cs t ∧ cs t≤1 ∧ right t≤hi t ∧
    sn t≤L (left t) ∧ 0≤L (left t/2) ∧ 1-2*(L (left t/2))^2≤cs t :=by native_decide
def floorBudget (a : Nat):ℚ:=2*(3141592/10^6)*(93/4)+a*m₁+(6-2*(a:ℚ))*m₂+(2+(a:ℚ))*m₃-(97/2)*B16.OwnerCaps.Radial.Grid.upperA
theorem positive : ∀ a : Fin 4,a.val≠0 → 0<floorBudget a.val :=by native_decide
theorem with_five : 0<floorBudget 0+(5/4)*(2704/10000) :=by native_decide

end DiskCovering.N28.Lower.B18.K8.EightShell.Price
