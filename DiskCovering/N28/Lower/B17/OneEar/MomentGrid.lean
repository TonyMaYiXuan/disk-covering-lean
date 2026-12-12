module

public import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
public import DiskCovering.N28.Lower.B17.OneEar.MomentData
public import DiskCovering.N28.Lower.B17.OneEar.Degrees
meta import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
meta import DiskCovering.N28.Lower.B17.OneEar.MomentData
meta import DiskCovering.N28.Lower.B17.OneEar.Degrees

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Moment
open Root (upperRadiusQ)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open B18.K8.EightShell.Price (edgeBox)
open DiskCovering.N28.Lower.B17.FourCut (Slab)
abbrev Leaf:=Fin DiskCovering.N28.Lower.B17.OneEar.Moment.Data.size
def mu:ℚ:=3/50
def base:ℚ:=1/upperRadiusQ-1
def limit:ℚ:=27/10
def rate:ℚ:=10
def H (i : Cell):=B18.K8.EightShell.Price.rounded (mu/2*max 0 (min limit ((r i)^2-base^2)))
def values:=read DiskCovering.N28.Lower.B17.OneEar.Moment.Data.paths
attribute [irreducible] values
def V (n : Nat) (i : Cell):=num values (n*1024+i.val)
def edge (i j : Cell):=edgeBox rate (r i) (r j) (R i) (R j) (width i j) (tangent i j)+H i+H j
def boxes:=read DiskCovering.N28.Lower.B17.OneEar.Moment.Data.leaves
def directory:=read DiskCovering.N28.Lower.B17.OneEar.Moment.Data.ids
attribute [irreducible] boxes directory
theorem symmetric (i j : Cell):edge i j=edge j i:=by
  have w:width i j=width j i:=add_comm _ _
  have diff:distance i j=distance j i:=max_comm _ _
  have d:gap i j=gap j i:=by unfold gap; rw [w,diff]; ring
  have k : tangent i j = tangent j i := by
    apply Fin.ext
    simp only [tangent, d]
  unfold edge edgeBox
  rw [w,k,max_comm (R i-r j),mul_comm (r i) (r j)]
  ring_nf

private theorem transitionsPassed : DiskCovering.N28.Lower.B17.OneEar.PathCertificate.checkSymmetric 8 edge values = true :=
  by native_decide

theorem path_step (n : Fin 8) (i j : Cell):V (n.val+1) i≤edge i j+V n.val j := by
  simpa only [DiskCovering.N28.Lower.B17.OneEar.PathCertificate.numerator, V, num] using
    DiskCovering.N28.Lower.B17.OneEar.PathCertificate.sound_symmetric symmetric transitionsPassed n i j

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
  let test (i j : Fin 256):Bool:=if h:look i j<DiskCovering.N28.Lower.B17.OneEar.Moment.Data.size then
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
      lowL b≤r i ∧ R i≤highL b ∧ seven b≤V 7 i+H i) ∧
    (∀ x : Fin 64,x.val<span b → ∀ (h:startR b+x.val<1024),
      let i:Cell:=⟨startR b+x.val,h⟩
      lowR b≤r i ∧ R i≤highR b ∧ eight b≤V 8 i+H i) ∧ span b≤64
instance (b : Leaf):Decidable (certified b):=by unfold certified; infer_instance
private theorem have_bounds : ∀ b : Leaf,certified b :=by native_decide
def quoteAngle (b : Leaf) (i j : Fin 64) : Prop:=
  ∀ (hi : startL b+i.val<1024) (hj : startR b+j.val<1024),
    S ⟨startL b+i.val,hi⟩+S ⟨startR b+j.val,hj⟩+456/1000≤cap b
instance (b : Leaf) (i j : Fin 64) : Decidable (quoteAngle b i j):=by unfold quoteAngle; infer_instance
private theorem covers_angle : ∀ b : Leaf,∀ i j : Fin 64,i.val<span b → j.val<span b → quoteAngle b i j :=by native_decide

theorem select (i j : Cell):∃ b : Leaf,0≤lowL b ∧ 0≤lowR b ∧
    lowL b≤r i ∧ R i≤highL b ∧ seven b≤V 7 i+H i ∧
    lowR b≤r j ∧ R j≤highR b ∧ eight b≤V 8 j+H j ∧ S i+S j+456/1000≤cap b :=by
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

def zl (b : Leaf) (a : Angle):=lowerBox (lowL b) (highL b) (lowR b) (highR b) a
def zh (b : Leaf) (a : Angle):=upperBox (lowL b) (highL b) (lowR b) (highR b) a
def fee (b : Leaf) (a : Angle):=legFee (zl b a) (zh b a)
def accepts (b : Leaf) (a : Angle):Prop:=
  cap b<t a ∨ 4<zl b a ∨
    36*upperA+880112/10^6<seven b+eight b+lowL b*lowR b*sn a/2+fee b a+rate*(2*(3141592/10^6)-next a)
instance (b : Leaf) (a : Angle):Decidable (accepts b a):=by unfold accepts; infer_instance
private def checkAccepts (b : Leaf) (a : Angle) : Bool :=
  if cap b<t a then true else if 4<zl b a then true else
    decide (36*upperA+880112/10^6<seven b+eight b+lowL b*lowR b*sn a/2+
      fee b a+rate*(2*(3141592/10^6)-next a))

private theorem check_accepts_iff (b : Leaf) (a : Angle) :
    checkAccepts b a = true ↔ accepts b a := by
  by_cases h : cap b<t a
  · simp [checkAccepts, accepts, h]
  · by_cases l : 4<zl b a <;> simp [checkAccepts, accepts, h, l]

private theorem allAccepted : ∀ (b : Leaf) (a : Angle), checkAccepts b a = true :=
  by native_decide

theorem accepted (b : Leaf) (a : Angle):accepts b a:=
  (check_accepts_iff b a).mp (allAccepted b a)

end DiskCovering.N28.Lower.B17.OneEar.Moment
