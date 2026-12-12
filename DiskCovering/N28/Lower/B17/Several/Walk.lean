module

public import DiskCovering.N28.Lower.B17.Several.Physical

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.FiveStar Minimality.OwnerEdgeTax Classification.ActualCentral B16.Classification.ActualCentral
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}
variable (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)

def net (p : ℚ) (i : I) :=
  if i∈marks h a then cutCost h a hn i-(p:ℝ)*double h a i else
  if i-1∈marks h a then 0 else cost h a hn i-(p:ℝ)*angle h a i
def tally (i : I) : Nat:=if i∈marks h a then 1 else 0

theorem net_sum (p : ℚ) :
    (∑i,net h a hn p i)+2*Real.pi*(p:ℝ)=(37-((marks h a).card:ℝ))*A-deficit h a hn :=by
  let M:=marks h a
  have ord (i) (hm:i∈ordinary M) : net h a hn p i=cost h a hn i-(p:ℝ)*angle h a i:=by
    obtain ⟨l,r⟩:=is_ordinary.mp hm
    have out : i ∉ marks h a := l
    have prev : i - 1 ∉ marks h a := r
    simp only [net, ite_eq_right out, ite_eq_right prev]
  have jump (i) (hm:i∈M) : net h a hn p i+net h a hn p (i+1)=cutCost h a hn i-(p:ℝ)*double h a i:=by
    have zero:=space h a hn hm
    have mem : i ∈ marks h a := hm
    simp only [net, ite_eq_left mem, ite_eq_right zero, add_sub_cancel_right, add_zero]
  rw [partition (fun _ m=>space h a hn m) (net h a hn p),Finset.sum_congr rfl jump,
    Finset.sum_congr rfl ord,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have total:=capacity h a hn
  have charge:=congrArg (fun t:ℝ=>(p:ℝ)*t) (angles h a hn)
  dsimp only [M] at *
  linarith only [total,charge]

def segment {α : Type*} [AddCommMonoid α] (v : I→α) (j n : Nat) :=∑i∈Finset.range n,v (j+i : Nat)
theorem split_segment {α : Type*} [AddCommMonoid α] (v : I→α) (j n : Nat) :
    segment v j (n+1)=v j+segment v (j+1) n :=by
  rw [segment,Finset.sum_range_succ',Nat.add_zero,add_comm]
  congr 1
  unfold segment
  apply Finset.sum_congr rfl;intro x _
  exact congrArg (fun t : Nat => v (t : I)) (by omega)
theorem all_segment {α : Type*} [AddCommMonoid α] (v : I→α) : segment v 0 17=∑i,v i :=by
  rw [segment,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _=>by simp)
theorem all_tallies : segment (tally h a) 0 17=(marks h a).card :=by
  rw [all_segment]
  simp [tally]

theorem walk (safe : (16:I)∉marks h a) :
    let b:=bin h a hn
    let s:=Price.seedOf (b 0)
    ∀ (n j : Nat),j+n=17 → (j:I)-1∉marks h a →
      let e:=segment (tally h a) j n
      2*e≤n ∧ (Price.V s n e (b j):ℝ)≤segment (net h a hn Price.slope) j n :=by
  let b:=bin h a hn
  let s:=Price.seedOf (b 0)
  let M:=marks h a
  let N:=tally h a
  let G:=net h a hn Price.slope
  change ∀ (n j : Nat),j+n=17 → (j:I)-1∉M → 2*segment N j n≤n ∧
    (Price.V s n (segment N j n) (b j):ℝ)≤segment G j n
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro j endAt prior
    cases n with
    | zero=>
      have jj:j=17:=by omega
      subst j
      have val : ((17:Nat):I)=0:=by decide
      simp only [segment,Finset.range_zero,Finset.sum_empty,val,Nat.mul_zero,le_refl,true_and]
      exact_mod_cast Price.base (b 0)
    | succ k=>
      by_cases marked:(j:I)∈M
      · have kpos : 0<k:=by
          by_contra! zero
          have jj:j=16:=by omega
          subst j;exact safe marked
        obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kpos)
        have next : (j:I)+1∉M:=space h a hn marked
        have step1 : ((j+1:Nat):I)=(j:I)+1:=by push_cast;rfl
        have step2 : ((j+1+1:Nat):I)=(j:I)+2 := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc]
          rfl
        have before : ((j+1+1:Nat):I)-1∉M:=by
          have eq : (j : I) + 2 - 1 = (j : I) + 1 := by
            rw [show (2 : I) = 1 + 1 from rfl, ← add_assoc, add_sub_cancel_right]
          rwa [step2, eq]
        obtain ⟨count,money⟩:=ih q (by omega) (j+1+1) (by omega) before
        have here : (j : I) ∈ marks h a := marked
        have there : (j : I) + 1 ∉ marks h a := next
        let e:=segment N (j+1+1) q
        have eqN : segment N j (q+1+1)=e+1 :=by
          rw [split_segment,split_segment]
          simp only [N,tally,step1,ite_eq_left here,ite_eq_right there,zero_add,Nat.add_comm 1 e,e]
        have eqG : segment G j (q+1+1)=cutCost h a hn j-(Price.slope:ℝ)*double h a j+segment G (j+1+1) q :=by
          rw [split_segment,split_segment]
          simp only [G,net,step1,add_sub_cancel_right,ite_eq_left here,ite_eq_right there,zero_add]
        have code:=Price.jump s (⟨q,by omega⟩ : Fin 16) (⟨e,by dsimp [e];omega⟩ : Fin 8) count (b j) (b ((j:I)+2))
        have cash : (Price.V s (q+2) (e+1) (b j):ℝ)≤(Price.cut (b j) (b ((j:I)+2)):ℝ)+
            Price.V s q e (b ((j:I)+2)):=by exact_mod_cast code
        change (Price.V s q e (b ((j+1+1:Nat):I)):ℝ)≤_ at money
        rw [step2] at money
        rw [eqN,eqG]
        have paid:=paid_jump h a hn (j:I) marked
        exact ⟨by dsimp [e];omega,by linarith only [cash,money,paid]⟩
      · have step : ((j+1:Nat):I)=(j:I)+1:=by push_cast;rfl
        have before : ((j+1:Nat):I)-1∉M:=by simpa only [step,add_sub_cancel_right] using marked
        obtain ⟨count,money⟩:=ih k (by omega) (j+1) (by omega) before
        let e:=segment N (j+1) k
        have here : (j : I) ∉ marks h a := marked
        have back : (j : I) - 1 ∉ marks h a := prior
        have eqN : segment N j (k+1)=e := by
          rw [split_segment]
          simp only [N,tally,ite_eq_right here,zero_add,e]
        have eqG : segment G j (k+1)=cost h a hn j-(Price.slope:ℝ)*angle h a j+segment G (j+1) k:=by
          rw [split_segment];simp only [G,net,ite_eq_right here,ite_eq_right back]
        have code:=Price.normal s (⟨k,by omega⟩ : Fin 17) (⟨e,by dsimp [e];omega⟩ : Fin 9) count (b j) (b ((j:I)+1))
        have cash : (Price.V s (k+1) e (b j):ℝ)≤(Price.edge (b j) (b ((j:I)+1)):ℝ)+Price.V s k e (b ((j:I)+1)):=by exact_mod_cast code
        change (Price.V s k e (b ((j+1:Nat):I)):ℝ)≤_ at money
        rw [step] at money
        rw [eqN,eqG]
        exact ⟨by dsimp [e];omega,by have pay:=paid_edge h a hn (j:I);linarith only [cash,money,pay]⟩

theorem at_most_two (h17 : C.count=17) (norm : NormalizedCover d upperRadius) : Fintype.card (OwnerFace d)≤2 :=by
  by_contra! many
  obtain ⟨f⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card (OwnerFace d) by omega)
  obtain ⟨u,corner⟩:=ears norm h17 f
  have yes : (0:I)∈marks h17 u:=by
    apply (mark h17 u).mpr
    refine ⟨f,?_⟩
    have z:=DiskCovering.N28.Lower.B17.OneEar.rotate_zero h17 u
    have o:=DiskCovering.N28.Lower.B17.FanSpan.rotate_next h17 u 0
    have t:=DiskCovering.N28.Lower.B17.FanSpan.rotate_next h17 u 1
    change Minimality.TwoSideCapacity.Corner f.val (C.owner u) (C.owner (C.next u)) (C.owner (C.next (C.next u))) at corner
    change Minimality.TwoSideCapacity.Corner f.val (C.owner (DiskCovering.N28.Lower.B17.FanSpan.rotate h17 u 0))
      (C.owner (DiskCovering.N28.Lower.B17.FanSpan.rotate h17 u 1)) (C.owner (DiskCovering.N28.Lower.B17.FanSpan.rotate h17 u 2))
    simpa only [z,show DiskCovering.N28.Lower.B17.FanSpan.rotate h17 u 1=C.next u from o.symm.trans (congrArg C.next z),
      show DiskCovering.N28.Lower.B17.FanSpan.rotate h17 u 2=C.next (C.next u) from t.symm.trans
        (congrArg C.next (o.symm.trans (congrArg C.next z)))] using corner
  have safe:(16:I)∉marks h17 u:=fun claim=>(space h17 u norm claim) yes
  have ⟨sz,fee⟩:=walk h17 u norm safe 17 0 rfl safe
  rw [all_tallies] at fee sz
  rw [all_segment] at fee
  let b:=bin h17 u norm 0
  let M:=marks h17 u
  change 2 * M.card ≤ 17 at sz
  have size : M.card ≤ 8 := by omega
  have m : (M.card:ℝ)≤8 := by exact_mod_cast size
  have e : (37-(M.card:ℝ))*(B16.OwnerCaps.Radial.Grid.upperA:ℝ)<
      (Price.V (Price.seedOf b) 17 M.card b:ℝ)+2*(3141592/10^6)*(Price.slope:ℝ):=by
    have manyMarks : 3 ≤ M.card := by
      change 3 ≤ (marks h17 u).card
      rw [mark_count h17 u norm]
      omega
    have cert := (Rat.cast_lt (K := ℝ)).2 (Price.finish (⟨M.card,by omega⟩ : Fin 9) manyMarks b)
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast] using cert
  have net:=net_sum h17 u norm Price.slope
  have non:=deficit_nonneg h17 u norm
  have bound:=mul_le_mul_of_nonneg_left B16.OwnerCaps.Radial.A_hi (show 0≤37-(M.card:ℝ) by linarith only [m])
  norm_num [Price.slope] at fee e net
  dsimp only [M,b] at *
  linarith only [fee,e,net,non,bound,Real.pi_gt_d6]
end
end DiskCovering.N28.Lower.B17.Several
