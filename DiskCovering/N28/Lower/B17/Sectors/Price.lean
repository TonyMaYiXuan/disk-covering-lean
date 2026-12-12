module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.N28.Lower.B17.Sectors.PriceWalk
public import DiskCovering.N28.Lower.B17.Sectors.Ledger

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors.Price
open Root (upperRadius)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B17.FanSpan
open DiskCovering.N28.Lower.B17.Several (I marks cost cutCost angle double)
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def component (t : Fin 3) (E : Finset I) (j : I) (f : I→ℝ):ℝ:=
  if t=0 then (if j∈E then 0 else f j)
  else if t=1 then (if j∈E then f j else 0)
  else f j+(if j∈E then f (j+1) else 0)

private theorem expand (t : Fin 3) (E : Finset I) (j : I) (f : I→ℝ) :
    component t E j f=∑x,(atom t E j x:ℝ)*f x:=by
  fin_cases t <;> by_cases h:j∈E <;> simp [component,atom,h,Nat.cast_ite,ite_mul,add_mul,Finset.sum_add_distrib]

def ledger (s : Span) (E : Finset I) (v : I→ℝ):ℝ:=
  (∑k∈Finset.range (half s E false),v (key s E false k))+
  (∑k∈Finset.range (half s E true),v (key s E true k))

private theorem evaluate {s : Span} {E : Finset I} (ck : Checks s E) (t : Fin 3) (f : I→ℝ) :
    ledger s E (fun j=>component t E j f)=∑x∈target t s E,f x:=by
  let coeff (rev : Bool) (x : I) : Nat :=
    ∑ k ∈ Finset.range (half s E rev), atom t E (key s E rev k) x
  have swap (rev : Bool) :
      (∑ k ∈ Finset.range (half s E rev), component t E (key s E rev k) f) =
      ∑ x, (coeff rev x : ℝ) * f x := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [coeff, Nat.cast_sum, Finset.sum_mul]
  have selected : (∑ x : I, if x ∈ target t s E then f x else 0) =
      ∑ x ∈ target t s E, f x := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [ledger, swap false, swap true, ← Finset.sum_add_distrib, ← selected]
  apply Finset.sum_congr rfl
  intro x _
  rw [← add_mul, ← Nat.cast_add]
  have h : coeff false x + coeff true x = if x ∈ target t s E then 1 else 0 := ck.2.2.2.2 t x
  rw [h]
  by_cases m : x ∈ target t s E <;> simp [m]

private theorem amount {s : Span} {E : Finset I} (ck : Checks s E) (u v θ : I→ℝ) (p : ℝ) :
    ledger s E (fun i=>if i∈E then v i-p*(θ i+θ (i+1)) else u i-p*θ i)=
      (∑i∈normal s E,u i)+(∑i∈E,v i)-p*(∑i∈ext s,θ i):=by
  let c (i:I):=component 0 E i u
  let j (i:I):=component 1 E i v
  let a (i:I):=component 2 E i θ
  have price (i:I):(if i∈E then v i-p*(θ i+θ (i+1)) else u i-p*θ i)=c i+j i-p*a i:=by
    by_cases hi:i∈E <;>simp [c,j,a,component,hi]
  have lin:ledger s E (fun i=>c i+j i-p*a i)=ledger s E c+ledger s E j-p*ledger s E a:=by
    simp [ledger,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum];ring
  simp_rw [price]
  rw [lin,show ledger s E c=∑i∈normal s E,u i from evaluate ck 0 u,
    show ledger s E j=∑i∈E,v i from evaluate ck 1 v,show ledger s E a=∑i∈ext s,θ i from evaluate ck 2 θ]

variable (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)
include hn in
private theorem winds (s : Span):turn a (span s)+(∑i∈ext s,angle h a i)=2*Real.pi:=by
  let m:=span s
  have limit:m≤17:=by dsimp [m,span];omega
  have suffix:=DiskCovering.N28.Lower.B17.Sectors.suffix_sum limit (angle h a)
  have rot (k : Nat) (sm:k<17):rotate h a (k:I)=visit a k:=by
    let i:I:=⟨k,sm⟩
    have same:(k:I)=i:=Fin.ext (Nat.mod_eq_of_lt sm)
    rw [same];exact (visit_rotate h a i).symm
  change turn a m+(∑i∈DiskCovering.N28.Lower.B17.Sectors.extent m,angle h a i)=_
  calc
    _=turn a (m+(17-m)):=by
      rw [suffix,turn,turn,Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have lt:=Finset.mem_range.mp hk
      exact congrArg (delta C) (rot (m+k) (by omega))
    _=2*Real.pi:=by rw [Nat.add_sub_of_le limit,turn_all hn h a]

private theorem physical_path (s : Span) (E : Finset I) (ck : Checks s E) (few:E.card≤2)
    (incl:E⊆marks h a) (rev : Bool) :
    let p:ℝ:=slope s
    let score (i:I):=if i∈E then cutCost h a hn i-p*double h a i else cost h a hn i-p*angle h a i
    (V s (half s E rev) (used s E rev) (bin h a hn (vertex s E rev 0)):ℝ)≤
      ∑k∈Finset.range (half s E rev),score (key s E rev k):=by
  let n:=half s E rev
  let idx:=key s E rev
  let pos:=vertex s E rev
  let b:=bin h a hn
  let hit k:=decide (idx k∈E)
  have e:=ck.2.2.1
  have small:used s E rev≤2:=by cases rev <;>omega
  apply walk s n hit (fun k=>b (pos k)) _ (ck.2.2.2.1 rev).1 small
  intro k hk
  obtain ⟨before,after'⟩:=(ck.2.2.2.1 rev).2 k (Finset.mem_range.mpr hk)
  change ((if hit k then jump s (band (b (pos k)) (b (pos (k+1)))) else ordinary s (b (pos k)) (b (pos (k+1)))):ℝ)≤
    if idx k∈E then cutCost h a hn (idx k)-(slope s:ℝ)*double h a (idx k)
    else cost h a hn (idx k)-(slope s:ℝ)*angle h a (idx k)
  by_cases ear:idx k∈E
  · have yes:hit k=true:=decide_eq_true ear
    have nx:next E (idx k)=idx k+2:=ite_eq_left ear
    simp only [yes, ite_true, ite_eq_left ear]
    have price:=paid_jump h a hn s (idx k) (incl ear)
    cases rev
    · change pos k=idx k at before;change pos (k+1)=next E (idx k) at after'
      rw [before,after',nx];exact price
    · change pos (k+1)=idx k at before;change pos k=next E (idx k) at after'
      rw [before,after',nx,band_comm];exact price
  · have no:hit k=false:=decide_eq_false ear
    have nx:next E (idx k)=idx k+1:=ite_eq_right ear
    simp only [no, Bool.false_eq_true, ite_false, ite_eq_right ear]
    have price:=paid_edge h a hn s (idx k)
    cases rev
    · change pos k=idx k at before;change pos (k+1)=next E (idx k) at after'
      rw [before,after',nx];exact price
    · change pos (k+1)=idx k at before;change pos k=next E (idx k) at after'
      rw [before,after',nx,symmetric s];exact price

/-- The exterior of the actual sector includes each ordinary original SOO
face or actual two-step ear-seam face once and uses both different original
endpoint SSO faces. Both clipped paths start at the actual root chord. -/
theorem whole (s : Span) (x : Fin 28) (l r : DiskCovering.N28.Lower.B17.FourCut.Leg)
    (xs : l.squared=sqDist (node a 0) (point (d x))) (ys : r.squared=sqDist (node a (span s)) (point (d x)))
    (left : (↑(span s-1:Nat):I)∉marks h a) (right : (16:I)∉marks h a)
    (few : ((ext s)∩marks h a).card≤2) :
    (faces s ((ext s)∩marks h a).card:ℝ)*A<
      (∑j∈ext s∩DiskCovering.N28.Lower.B17.Several.ordinary (marks h a),cost h a hn j)+(∑j∈ext s∩marks h a,cutCost h a hn j)+
      B16.OwnerCaps.edge a (span s)-faceArea (node a (span s)) (point (d x)) (node a 0)+(2*A-l.area-r.area):=by
  let E:=ext s∩marks h a
  let p:ℝ:=slope s
  let u:=cost h a hn; let v:=cutCost h a hn; let θ:=angle h a
  let b:=bin h a hn
  have sub:E⊆marks h a:=Finset.inter_subset_right
  have ck:=checked s E few Finset.inter_subset_left (fun i=>right (sub i))
    (fun i hi hj=>DiskCovering.N28.Lower.B17.Several.space h a hn (sub hi) (sub hj))
  have two : E.card ≤ 2 := few
  let e:Fin 3:=⟨used s E false,by have:=ck.2.2.1;omega⟩
  let f:Fin 3:=⟨used s E true,by have:=ck.2.2.1;omega⟩
  have num:e.val+f.val=E.card:=ck.2.2.1
  have settled:=finish s e f (by omega) (b (span s:I)) (b 0)
  rw [num] at settled
  have endprice:(faces s E.card:ℝ)*(B16.OwnerCaps.Radial.Grid.upperA:ℝ)<
      (root s (band (b (span s:I)) (b 0)):ℝ)+V s (half s E false) e.val (b (span s:I))+
      V s (half s E true) f.val (b 0)+2*(3141592/10^6)*p:=by
    have converted := (Rat.cast_lt (K := ℝ)).2 settled
    push_cast at converted
    norm_num [half] at converted ⊢
    exact converted
  have leftWalk:=physical_path h a hn s E ck few sub false
  have rightWalk:=physical_path h a hn s E ck few sub true
  dsimp only at leftWalk rightWalk
  rw [ck.1] at leftWalk;rw [ck.2.1] at rightWalk
  let net j:=if j∈E then v j-p*(θ j+θ (j+1)) else u j-p*θ j
  have pathsPaid:(V s (half s E false) e.val (b (span s:I)):ℝ)+V s (half s E true) f.val (b 0)≤ledger s E net:=
    add_le_add leftWalk rightWalk
  have tallyEq:=amount ck u v θ p
  change ledger s E net=_ at tallyEq
  have trueOrd:normal s E=ext s∩DiskCovering.N28.Lower.B17.Several.ordinary (marks h a):=normal_eq s _ left
  rw [trueOrd] at tallyEq
  have turnEq:=winds h a hn s
  have wp:=congrArg (fun u:ℝ=>p*u) turnEq
  have rootBill:=root_price h a hn s x l r xs ys
  have Aup:A≤(B16.OwnerCaps.Radial.Grid.upperA:ℝ):= B16.OwnerCaps.Radial.A_hi
  have spanA:=mul_le_mul_of_nonneg_left Aup (show 0≤(faces s E.card:ℝ) by positivity)
  have pi:=mul_lt_mul_of_pos_right Real.pi_gt_d6 (show 0<p by
    change (0:ℝ) < (slope s : ℝ)
    exact_mod_cast (slope_pos s))
  change (faces s E.card:ℝ)*A<(∑j∈ext s∩DiskCovering.N28.Lower.B17.Several.ordinary (marks h a),u j)+(∑j∈E,v j)+
    B16.OwnerCaps.edge a (span s)-faceArea (node a (span s)) (point (d x)) (node a 0)+(2*A-l.area-r.area)
  change p*(turn a (span s)+(∑i∈ext s,θ i))=p*(2*Real.pi) at wp
  change (root s (band (b (span s:I)) (b 0)):ℝ)≤B16.OwnerCaps.edge a (span s)-p*turn a (span s)-
    faceArea (node a (span s)) (point (d x)) (node a 0)+(2*A-l.area-r.area) at rootBill
  nlinarith only [endprice,pathsPaid,tallyEq,wp,rootBill,spanA,pi]

end
end DiskCovering.N28.Lower.B17.Sectors.Price
