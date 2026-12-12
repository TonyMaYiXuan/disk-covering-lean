module

public import DiskCovering.N28.Lower.B17.Several.DoubleGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Double
open DoubleGrid.Double (Length W X advance halves left need right short zero)
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral B16.Classification.ActualCentral
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B17.RadialArc (edge)
open DiskCovering.N28.Lower.B17.OneEar (Cell)
open Fin.NatCast
open scoped Classical BigOperators
def forward : Nat→I→List I
  | 0,_=>[]
  | n+1,x=>x::forward n (x+1)
def backward : Nat→I→List I
  | 0,_=>[]
  | n+1,x=>(x-1)::backward n (x-1)
def second (x : I) (l : Length) : I := x+2+l.val
def foot (x : I) (l : Length):=[x,x+1,second x l,second x l+1]
def ordinaryList (x : I) (l : Length):=
  forward l.val (x+2)++forward (left l) (second x l+2)++backward (right l) x
def all (x : I) (l : Length):=foot x l++ordinaryList x l

private theorem order : ∀ i j : I,i≠j → i+1≠j → j+1≠i →
   ∃ x : I,∃ l : Length,({i,j}:Finset I)={x,second x l}:=by decide +kernel
private theorem pattern (x : I) (l : Length) :
    (all x l).Nodup ∧ (all x l).toFinset=Finset.univ ∧
    (∀ j∈ordinaryList x l, j∉({x,second x l}:Finset I) ∧ j-1∉({x,second x l}:Finset I)) ∧
    x≠second x l ∧ x+1≠second x l ∧ second x l+1≠x :=by
  fin_cases l <;> revert x <;> decide +kernel
private theorem edge_sym (i j : Cell) : edge DoubleGrid.Double.slope i j=edge DoubleGrid.Double.slope j i:=by
  have a : DiskCovering.N28.Lower.B17.OneEar.width i j=DiskCovering.N28.Lower.B17.OneEar.width j i:=add_comm _ _
  have b : DiskCovering.N28.Lower.B17.OneEar.distance i j=DiskCovering.N28.Lower.B17.OneEar.distance j i:=max_comm _ _
  have c : DiskCovering.N28.Lower.B17.OneEar.gap i j=DiskCovering.N28.Lower.B17.OneEar.gap j i:=by unfold DiskCovering.N28.Lower.B17.OneEar.gap;rw [a,b];ring
  have u : DiskCovering.N28.Lower.B17.OneEar.tangent i j=DiskCovering.N28.Lower.B17.OneEar.tangent j i:=by
    apply Fin.ext
    change min 149 ((50 * DiskCovering.N28.Lower.B17.OneEar.gap i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * DiskCovering.N28.Lower.B17.OneEar.gap j i + 1/2).floor.toNat - 1)
    rw [c]
  unfold edge B18.K8.EightShell.Price.edgeBox
  rw [a,u,max_comm (DiskCovering.N28.Lower.B17.OneEar.R i-DiskCovering.N28.Lower.B17.OneEar.r j),mul_comm (DiskCovering.N28.Lower.B17.OneEar.r i) (DiskCovering.N28.Lower.B17.OneEar.r j)]
  ring_nf

noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d} (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)
def normal (i : I):=cost h a hn i-(DoubleGrid.Double.slope:ℝ)*angle h a i
def jump (i : I):=cutCost h a hn i-(DoubleGrid.Double.slope:ℝ)*double h a i

include hn in
theorem two_readings (two : (marks h a).card=2) :
    ∃ x : I,∃ l : Length,marks h a={x,second x l}:=by
  obtain ⟨i,j,ne,eq⟩:=Finset.card_eq_two.mp two
  have im:i∈marks h a:=by rw [eq];simp
  have jm:j∈marks h a:=by rw [eq];simp
  obtain ⟨x,l,hl⟩:=order i j ne (fun e=>space h a hn im (by simpa only [e] using jm)) (fun e=>space h a hn jm (by simpa only [e] using im))
  exact ⟨x,l,eq.trans hl⟩

theorem fees (p : ℚ) (x : I) (l : Length) (shape : marks h a={x,second x l}) :
    (∑ i,net h a hn p i)=(cutCost h a hn x-(p:ℝ)*double h a x)+(cutCost h a hn (second x l)-(p:ℝ)*double h a (second x l))+
      ((ordinaryList x l).map (fun i=>cost h a hn i-(p:ℝ)*angle h a i)).sum :=by
  let g:=net h a hn p
  let y:=second x l
  obtain ⟨nodup,complete,ord,ne,_,_⟩:=pattern x l
  have xm:x∈marks h a:=by simp [shape]
  have ym:y∈marks h a:=by simp [shape,y]
  have m1:(ordinaryList x l).map g=(ordinaryList x l).map (fun i=>cost h a hn i-(p:ℝ)*angle h a i):=by
    apply List.map_congr_left
    intro i hi
    obtain ⟨s,t⟩:=ord i hi
    simp only [g,net,shape,s,t,ite_false]
  have first : ((foot x l).map g).sum=(cutCost h a hn x-(p:ℝ)*double h a x)+(cutCost h a hn y-(p:ℝ)*double h a y):=by
    simp only [foot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,g,net,xm,ym,
      space h a hn xm,space h a hn ym,add_sub_cancel_right,ite_true,ite_false,zero_add,add_zero,y]
  change (∑ i,g i)=_
  rw [←complete,List.sum_toFinset g nodup,all,List.map_append,List.sum_append,first,m1]

theorem path (n : Nat) (cap : n≤7) (x : I) :
    (DoubleGrid.Double.V n (cell h a hn x):ℝ)≤((forward n x).map (normal h a hn)).sum ∧
    (DoubleGrid.Double.V n (cell h a hn x):ℝ)≤((backward n x).map (normal h a hn)).sum :=by
  let v:=cell h a hn
  induction n generalizing x with
  | zero=>simp [forward,backward,zero]
  | succ n ih=>
    have sf:=advance ⟨n,by omega⟩ (v x) (v (x+1))
    have sb:=advance ⟨n,by omega⟩ (v x) (v (x-1))
    rw [edge_sym (v x) (v (x-1))] at sb
    have f: (DoubleGrid.Double.V (n+1) (v x):ℝ)≤(edge DoubleGrid.Double.slope (v x) (v (x+1)):ℝ)+DoubleGrid.Double.V n (v (x+1)):=by exact_mod_cast sf
    have b: (DoubleGrid.Double.V (n+1) (v x):ℝ)≤(edge DoubleGrid.Double.slope (v (x-1)) (v x):ℝ)+DoubleGrid.Double.V n (v (x-1)):=by exact_mod_cast sb
    have x1:=regular h a hn DoubleGrid.Double.slope x
    have x2:=regular h a hn DoubleGrid.Double.slope (x-1)
    simp only [sub_add_cancel] at x2
    have r1:=(ih (by omega) (x+1)).1
    have r2:=(ih (by omega) (x-1)).2
    simp only [forward,backward,List.map_cons,List.sum_cons]
    dsimp only [v,normal] at *
    constructor <;> linarith only [f,b,x1,x2,r1,r2]

theorem short_segment (l : Length) (n : Nat) (cap : n≤l.val) (x : I) :
    (X l n (cell h a hn x):ℝ)≤((forward n x).map (normal h a hn)).sum+W (left l) (cell h a hn (x+n)) :=by
  let v:=cell h a hn
  induction n generalizing x with
  | zero=>simp [X,forward]
  | succ n ih=>
    have sf:=short l ⟨n,by omega⟩ (v x) (v (x+1))
    have take: (X l (n+1) (v x):ℝ)≤(edge DoubleGrid.Double.slope (v x) (v (x+1)):ℝ)+X l n (v (x+1)):=by exact_mod_cast sf
    have r:=ih (by omega) (x+1)
    have index:x+1+n=x+(n+1:Nat):=by rw [Nat.cast_add, Nat.cast_one]; abel
    rw [index] at r
    have pay:=regular h a hn DoubleGrid.Double.slope x
    simp only [forward,List.map_cons,List.sum_cons]
    dsimp only [v,normal] at *
    linarith only [r,take,pay]

theorem residual (x : I) (l : Length) (shape : marks h a={x,second x l}) :
    deficit h a hn<(need l:ℝ) :=by
  let v:=cell h a hn
  let y:=second x l
  obtain ⟨la,lb,ra,rb,sum⟩:=halves l
  have p:=path h a hn (left l) lb (y+2)
  have q:=path h a hn (right l) rb x
  have middle:=short_segment h a hn l l.val le_rfl (x+2)
  have mark1 : x∈marks h a:=by rw [shape];simp
  have mark2 : y∈marks h a:=by rw [shape];simp [y]
  have cut1:=crossing h a hn (right l) ra rb x mark1 true
  have cut2:=crossing h a hn (left l) la lb y mark2 false
  change (W (right l) (v (x+2)):ℝ)≤jump h a hn x+DoubleGrid.Double.V (right l) (v x) at cut1
  change (W (left l) (v y):ℝ)≤jump h a hn y+DoubleGrid.Double.V (left l) (v (y+2)) at cut2
  change (X l l.val (v (x+2)):ℝ)≤_+W (left l) (v y) at middle
  have full:=fees h a hn DoubleGrid.Double.slope x l shape
  change (∑ i,net h a hn DoubleGrid.Double.slope i)=jump h a hn x+jump h a hn (second x l)+((ordinaryList x l).map (normal h a hn)).sum at full
  simp only [ordinaryList,List.map_append,List.sum_append] at full
  have cap:=net_sum h a hn DoubleGrid.Double.slope
  have n:(marks h a).card=2:=by rw [shape,Finset.card_pair (pattern x l).2.2.2.1]
  rw [n] at cap
  have bound : 35*(B16.OwnerCaps.Radial.Grid.upperA:ℝ)-(need l:ℝ)<
      (X l l.val (v (x+2)):ℝ)+W (right l) (v (x+2))+2*(3141592/10^6)*(DoubleGrid.Double.slope:ℝ):=by
    have paid := (Rat.cast_lt (K := ℝ)).2 (DoubleGrid.Double.total l (v (x+2)))
    push_cast at paid
    norm_num at paid ⊢
    exact paid
  norm_num only [Nat.cast_ofNat, sub_self, Nat.reduceSub] at cap
  norm_num [DoubleGrid.Double.slope] at bound
  have slopeEq : (DoubleGrid.Double.slope : ℝ) = 109 / 10 := by norm_num [DoubleGrid.Double.slope]
  rw [slopeEq] at cap
  dsimp only [v,y] at *
  linarith only [p.1,q.2,middle,cut1,cut2,full,cap,bound,B16.OwnerCaps.Radial.A_hi,Real.pi_gt_d6]

theorem any_two (many : 2≤Fintype.card (OwnerFace d)) :
    ∃ x : I,marks h a={x,x+2} ∧ deficit h a hn<47/100 :=by
  have two : (marks h a).card=2:=by rw [mark_count h a hn];exact le_antisymm (at_most_two h hn) many
  obtain ⟨x,l,shape⟩:=two_readings h a hn two
  have money:=residual h a hn x l shape
  have nil : l=0:=by
    by_contra other
    simp only [need,other,ite_false,Rat.cast_zero,not_lt_of_ge (deficit_nonneg h a hn)] at money
  subst l;exact ⟨x,by simpa [second] using shape,by simpa [need] using money⟩
end
end DiskCovering.N28.Lower.B17.Several.Double
