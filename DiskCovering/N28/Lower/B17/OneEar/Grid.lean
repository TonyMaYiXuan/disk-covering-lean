module

public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N28.Lower.B17.OneEar.Data
public import DiskCovering.N28.Lower.B17.FourCutPrice
public import DiskCovering.N28.Lower.B18.K8.OuterCost
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N28.Lower.B17.OneEar.Data
meta import DiskCovering.N28.Lower.B17.FourCutPrice
meta import DiskCovering.N28.Lower.B18.K8.OuterCost

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar
open Root (upperRadiusQ)
open B16.OwnerCaps.Radial.Grid (read num upperA Tangent)
open B18.K8.EightShell.Price (cosine rounded edgeBox)
open Minimality.ThreeFan (L)

open DiskCovering.N28.Lower.B17.FourCut (Slab tax)
abbrev Cell:=Fin 1024
abbrev Angle:=Fin 2048
abbrev Leaf:=Fin Data.size
def p:ℚ:=917/100

def radii:=read Data.radii
def angles:=read Data.angles
def pathData:=read Data.paths
def sineData:=read Data.sine
def riseData:=read Data.rising
def fallData:=read Data.falling
def boxes:=read Data.leaves
def directory:=read Data.ids
attribute [irreducible] radii angles pathData sineData riseData fallData boxes directory

def r (i : Cell):=num radii (2*i.val)
def R (i : Cell):=num radii (2*i.val+1)
def S (i : Cell):=num angles i.val
def V (n : Nat) (i : Cell):=num pathData (n*1024+i.val)
def width (i j : Cell):=S i+S j
def distance (i j : Cell):=max (R i-r j) (R j-r i)
def gap (i j : Cell):=(distance i j)^2+2*R i*R j*(1-rounded (cosine (width i j)))
def tangent (i j : Cell) : Tangent:=⟨min 149 ((50*gap i j+1/2).floor.toNat-1),by omega⟩
def edge (i j : Cell):=edgeBox p (r i) (r j) (R i) (R j) (width i j) (tangent i j)
def left (i : Nat):ℚ:=1-upperRadiusQ+upperRadiusQ*i/1024
def valid (i : Cell):Prop:=
  let a:=left i.val
  let b:=left (i.val+1)
  let c:=Classification.SupportPrice.cosine (S i)
  let k:=1-upperRadiusQ^2
  0<r i ∧ r i*upperRadiusQ≤a ∧ b≤R i*upperRadiusQ ∧ 0≤S i ∧ S i≤228/1000 ∧
    (c^2≤k ∨ (b≤c ∧ 2*c*b≤b^2+k) ∨ (c≤a ∧ 2*c*a≤a^2+k))
instance (i : Cell):Decidable (valid i):=by unfold valid; infer_instance
theorem valid_radius : ∀ i : Cell,valid i :=by native_decide

theorem symmetric (i j : Cell) : edge i j=edge j i :=by
  have e : width i j=width j i:=add_comm _ _
  have dif : distance i j=distance j i:=max_comm _ _
  have g : gap i j=gap j i:=by unfold gap; rw [e,dif]; ring
  have tag : tangent i j=tangent j i := by
    apply Fin.ext
    change min 149 ((50 * gap i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * gap j i + 1/2).floor.toNat - 1)
    rw [g]
  unfold edge B18.K8.EightShell.Price.edgeBox
  rw [e,tag,max_comm (R i-r j),mul_comm (r i) (r j)]
  ring_nf

private def upperPrices : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 1024 1024 :=
  Exact.Certificate.FiniteTable.materialize fun i j => if i ≤ j then edge i j else 0

private def price (prices : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 1024 1024) (i j : Cell) : ℚ :=
  if i ≤ j then prices.get i j else prices.get j i

private theorem price_eq (i j : Cell) : price upperPrices i j = edge i j := by
  by_cases h : i ≤ j
  · simp [price, upperPrices, Exact.Certificate.FiniteTable.materialize_get, h]
  · have h' : j ≤ i := le_of_not_ge h
    simp only [price, upperPrices, Exact.Certificate.FiniteTable.materialize_get, ite_eq_right h, ite_eq_left h']
    exact symmetric j i

private theorem transition_iff (u v : ℤ) (w : ℚ) :
    (u-v)*(w.den:ℤ) ≤ w.num*1000000 ↔ (u:ℚ)/10^6 ≤ w+(v:ℚ)/10^6 := by
  have hd : (0:ℚ)<w.den := by exact_mod_cast w.den_pos
  have hn := (div_eq_iff hd.ne').mp (Rat.num_div_den w)
  have rearrange : (w.num:ℚ)*1000000=(w*1000000)*(w.den:ℚ) := by
    rw [hn]
    ring
  constructor
  · intro h
    have q : ((u:ℚ)-(v:ℚ))*(w.den:ℚ) ≤ (w.num:ℚ)*1000000 := by exact_mod_cast h
    rw [rearrange, mul_le_mul_iff_left₀ hd] at q
    linarith only [q]
  · intro h
    have q : (u:ℚ)-(v:ℚ) ≤ w*1000000 := by linarith only [h]
    have z := (mul_le_mul_iff_left₀ hd).mpr q
    rw [←rearrange] at z
    exact_mod_cast z

private def heightNumerator (paths : Array Int) (n : Nat) (i : Cell) : ℤ :=
  (paths[n*1024+i.val]?).getD 0

@[noinline] private def checkTransitions (prices : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 1024 1024)
    (paths : Array Int) : Bool :=
  (List.finRange 1024).all fun i => (List.finRange 1024).all fun j =>
    let w := price prices i j
    (List.finRange 8).all fun n =>
      decide ((heightNumerator paths (n.val+1) i-heightNumerator paths n.val j)*(w.den:ℤ)
        ≤ w.num*1000000)

private theorem allTransitions : checkTransitions upperPrices pathData = true := by native_decide

theorem path_step (n : Fin 8) (i j : Cell):V (n.val+1) i≤edge i j+V n.val j := by
  have a := List.all_eq_true.mp allTransitions i (List.mem_finRange i)
  have b := List.all_eq_true.mp a j (List.mem_finRange j)
  have c := of_decide_eq_true (List.all_eq_true.mp b n (List.mem_finRange n))
  have q := (transition_iff (heightNumerator pathData (n.val+1) i)
    (heightNumerator pathData n.val j) (price upperPrices i j)).mp c
  simpa only [price_eq, heightNumerator, V, num] using q

private theorem initial : ∀ i : Cell,V 0 i=0 :=by native_decide
theorem path {n : Nat} (hn : n≤8) (s : Nat→Cell) :
    V n (s 0)≤∑ j∈Finset.range n,edge (s j) (s (j+1)) :=by
  induction n generalizing s with
  | zero=>simp [initial]
  | succ n ih=>
    have step:=path_step (⟨n,by omega⟩:Fin 8) (s 0) (s 1)
    have rest:=ih (by omega) (fun j=>s (j+1))
    rw [Finset.sum_range_succ']
    exact step.trans (by linarith only [rest])

def t (a : Angle):ℚ:=5*a.val/8192
def next (a : Angle):ℚ:=5*(a.val+1)/8192
def sn (a : Angle):=num sineData (3*a.val)
def half (a : Angle):=num sineData (3*a.val+1)
def high (a : Angle):=num sineData (3*a.val+2)
def quintic (a : ℚ):=a-a^3/6+a^5/120
theorem trig : ∀ a : Angle,0≤sn a ∧ sn a≤L (t a) ∧ 0≤half a ∧ half a≤L (t a/2) ∧
    quintic (next a/2)≤high a ∧ next a≤5/4 :=by native_decide

def rise (k : Slab):=num riseData k.val
def fall (k : Slab):=num fallData k.val
theorem step_tax : ∀ i : Fin 2400,rise i.castSucc≤rise i.succ ∧ fall i.succ≤fall i.castSucc :=by native_decide
theorem below_tax : ∀ i : Slab,2*rise i≤tax i ∧ 2*fall i≤tax i :=by native_decide

def key (b : Leaf) (o : Nat):=(boxes[10*b.val+o]?.getD 0).toNat
def amt (b : Leaf) (o : Nat):=num boxes (10*b.val+o)
def startL (b : Leaf):=key b 0
def startR (b : Leaf):=key b 1
def span (b : Leaf):=key b 2
def seven (b : Leaf):=amt b 3
def eight (b : Leaf):=amt b 4
def lowL (b : Leaf):=amt b 5
def lowR (b : Leaf):=amt b 6
def highL (b : Leaf):=amt b 7
def highR (b : Leaf):=amt b 8
def cap (b : Leaf):=amt b 9
def look (i j : Fin 256):Nat:=(directory[256*i.val+j.val]?.getD (-1)).toNat
private theorem partition : ∀ i j : Fin 256, ∃ b : Leaf,b.val=look i j ∧
    startL b≤4*i.val ∧ 4*i.val+4≤startL b+span b ∧
    startR b≤4*j.val ∧ 4*j.val+4≤startR b+span b :=by
  -- The table returns the leaf directly. Its bounds check both inclusions.
  let test (i j : Fin 256):Bool:=if h:look i j<Data.size then
    let b:Leaf:=⟨look i j,h⟩
    decide (startL b≤4*i.val ∧ 4*i.val+4≤startL b+span b ∧
        startR b≤4*j.val ∧ 4*j.val+4≤startR b+span b) else false
  have pass : ∀ i j : Fin 256,test i j=true:=by native_decide
  intro i j
  have yes:=pass i j
  dsimp only [test] at yes
  split at yes
  next h=>exact ⟨⟨_,h⟩,rfl,of_decide_eq_true yes⟩
  next=>simp at yes
def certified (b : Leaf):Prop:=
    0≤lowL b ∧ 0≤lowR b ∧
    (∀ x : Fin 64,x.val<span b → ∀ (h:startL b+x.val<1024),
      let i:Cell:=⟨startL b+x.val,h⟩
      lowL b≤r i ∧ R i≤highL b ∧ seven b≤V 7 i) ∧
    (∀ x : Fin 64,x.val<span b → ∀ (h:startR b+x.val<1024),
      let i:Cell:=⟨startR b+x.val,h⟩
      lowR b≤r i ∧ R i≤highR b ∧ eight b≤V 8 i) ∧ span b≤64
instance (b : Leaf):Decidable (certified b):=by unfold certified; infer_instance
private theorem have_bounds : ∀ b : Leaf,certified b :=by native_decide
def quoteAngle (b : Leaf) (i j : Fin 64) : Prop:=
  ∀ (hi : startL b+i.val<1024) (hj : startR b+j.val<1024),
    S ⟨startL b+i.val,hi⟩+S ⟨startR b+j.val,hj⟩+456/1000≤cap b
instance (b : Leaf) (i j : Fin 64) : Decidable (quoteAngle b i j):=by unfold quoteAngle; infer_instance
private theorem covers_angle : ∀ b : Leaf,∀ i j : Fin 64,i.val<span b → j.val<span b → quoteAngle b i j :=by native_decide

theorem select (i j : Cell):∃ b : Leaf,0≤lowL b ∧ 0≤lowR b ∧
    lowL b≤r i ∧ R i≤highL b ∧ seven b≤V 7 i ∧
    lowR b≤r j ∧ R j≤highR b ∧ eight b≤V 8 j ∧ S i+S j+456/1000≤cap b :=by
  obtain ⟨b,_,a₁,a₂,b₁,b₂⟩:=partition ⟨i.val/4,by have:=i.isLt; omega⟩ ⟨j.val/4,by have:=j.isLt; omega⟩
  dsimp only at a₁ a₂ b₁ b₂
  obtain ⟨ml,mr,lb,rb,sm⟩:=have_bounds b
  let x : Fin 64:=⟨i.val-startL b,by omega⟩
  let y : Fin 64:=⟨j.val-startR b,by omega⟩
  have hx:x.val<span b:=by dsimp [x]; omega
  have hy:y.val<span b:=by dsimp [y]; omega
  have ix:startL b+x.val=i.val:=by dsimp [x]; omega
  have jy:startR b+y.val=j.val:=by dsimp [y]; omega
  have il:startL b+x.val<1024:=by rw [ix]; exact i.isLt
  have jl:startR b+y.val<1024:=by rw [jy]; exact j.isLt
  have ei:(⟨_,il⟩:Cell)=i:=Fin.ext ix
  have ej:(⟨_,jl⟩:Cell)=j:=Fin.ext jy
  obtain ⟨a,c,d⟩:=lb x hx il
  obtain ⟨e,f,g⟩:=rb y hy jl
  have endang:=covers_angle b x y hx hy il jl
  exact ⟨b,ml,mr,ei ▸ a,ei ▸ c,ei ▸ d,ej ▸ e,ej ▸ f,ej ▸ g,by simpa only [ei,ej] using endang⟩

def minDiff (l h k g : ℚ):=max 0 (max (l-g) (k-h))
def maxDiff (l h k g : ℚ):=max (h-k) (g-l)
def lowerBox (l h k g : ℚ) (a : Angle):=(minDiff l h k g)^2+4*l*k*(half a)^2
def upperBox (l h k g : ℚ) (a : Angle):=(maxDiff l h k g)^2+4*h*g*(high a)^2
def small (b : Leaf):=minDiff (lowL b) (highL b) (lowR b) (highR b)
def big (b : Leaf):=maxDiff (lowL b) (highL b) (lowR b) (highR b)
def zl (b : Leaf) (a : Angle):=lowerBox (lowL b) (highL b) (lowR b) (highR b) a
def zh (b : Leaf) (a : Angle):=upperBox (lowL b) (highL b) (lowR b) (highR b) a
def idx (z : ℚ):Slab:=⟨min 2400 (600*z).floor.toNat,by omega⟩
def legFee (lo hi : ℚ):=max (rise (idx lo)) (fall (idx hi))
def fee (b : Leaf) (a : Angle):=legFee (zl b a) (zh b a)
def accepts (b : Leaf) (a : Angle):Prop:=
  cap b<t a ∨ 4<zl b a ∨
  (((idx (zl b a)).val:ℚ)≤600*zl b a ∧
    ((idx (zh b a)).val=2400 ∨ 600*zh b a<(idx (zh b a)).val+1) ∧
    36*upperA-36/25<seven b+eight b+lowL b*lowR b*sn a/2+fee b a+p*(2*(3141592/10^6)-next a))
instance (b : Leaf) (a : Angle) : Decidable (accepts b a):=by unfold accepts; infer_instance
private def checkAccepts (b : Leaf) (a : Angle) : Bool :=
  if cap b<t a then true else
    let lo := zl b a
    if 4<lo then true else
      let hi := zh b a
      let kl := idx lo
      let kh := idx hi
      decide (((kl.val:ℚ)≤600*lo ∧ (kh.val=2400 ∨ 600*hi<kh.val+1)) ∧
        36*upperA-36/25<seven b+eight b+lowL b*lowR b*sn a/2+
          max (rise kl) (fall kh)+p*(2*(3141592/10^6)-next a))

private theorem check_accepts_iff (b : Leaf) (a : Angle) :
    checkAccepts b a = true ↔ accepts b a := by
  by_cases caplt : cap b<t a
  · simp [checkAccepts, accepts, caplt]
  · by_cases l : 4<zl b a
    · simp [checkAccepts, accepts, caplt, l]
    · simp [checkAccepts, accepts, caplt, l, fee, legFee, and_assoc]

private theorem allAccepted : ∀ (b : Leaf) (a : Angle), checkAccepts b a = true :=
  by native_decide

theorem accepted (b : Leaf) (a : Angle):accepts b a:=
  (check_accepts_iff b a).mp (allAccepted b a)

end DiskCovering.N28.Lower.B17.OneEar
