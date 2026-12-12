module

public import DiskCovering.N29.Lower.B16.Sole.InvoiceBalance

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {m : ℕ} [NeZero m]

private theorem site (i : Fin m) : (i.val:Fin m)=i :=
  Fin.ext (by simp)

private theorem complete (g : Fin m→ℕ) (h : (∑ i,g i)=16) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g m=16 := by
  rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt,←Fin.sum_univ_eq_sum_range (fun j : ℕ=>g (j:Fin m)) m]
  simpa only [site] using h

def group (g : Fin m→ℕ) (s : O) (f : O→ℝ) (j : Fin m) :=
  ∑ t∈Finset.range (g j),f (s+((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+t:ℕ):O))

theorem groups (g : Fin m→ℕ) (sum : (∑ i,g i)=16) (s : O) (f : O→ℝ) :
    (∑ j,group g s f j)=∑ i,f i := by
  let F:=fun j : ℕ=>f (s+(j:O))
  let G:=fun j : ℕ=>∑ t∈Finset.range (g (j:Fin m)),F (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j+t)
  have «prefix» (l : ℕ) : (∑ j∈Finset.range l,G j)=∑ t∈Finset.range (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g l),F t := by
    induction l with
    | zero => simp [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt]
    | succ l ih =>
      have next : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g (l+1)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g l+g (l:Fin m):=Finset.sum_range_succ _ _
      rw [Finset.sum_range_succ,ih,next,Finset.sum_range_add]
  have ordered : (∑ j,group g s f j)=∑ t∈Finset.range 16,F t := by
    have eq:=«prefix» m
    rw [complete g sum,←Fin.sum_univ_eq_sum_range G m] at eq
    simpa only [group,G,F,site] using eq
  rw [ordered,←Fin.sum_univ_eq_sum_range F 16]
  have moved : (∑ i : O, f (s+i)) = ∑ i : O, f i := Equiv.sum_comp (Equiv.addLeft s) f
  simpa only [F,site] using moved

def used (g : Fin m→ℕ) (i : O) := 0<DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g i

theorem ends (g : Fin m→ℕ) (sum : (∑ j,g j)=16) (f : O→ℝ) :
    (∑ j,if 0<g j then f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j) else 0)=∑ i,if used g i then f i else 0 := by
  let S:=Finset.univ.filter (fun j=>0<g j)
  have eq (i : O) : (S.filter (fun j=>DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j=i)).card=(if used g i then 1 else 0) := by
    by_cases hi : used g i
    · rw [ite_eq_left hi,Finset.card_eq_one_iff_existsUnique]
      simpa [S,and_comm] using DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.one_positive g sum hi
    · rw [ite_eq_right hi,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j mem
      exact hi (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2⟩⟩)
  have all:=Finset.sum_fiberwise_of_maps_to' (s:=S) (t:=Finset.univ) (g:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g)
    (fun i _=>Finset.mem_univ _) f
  rw [←Finset.sum_filter]
  change (∑ j∈S,f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j))=_
  rw [←all];apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_const,eq];split <;> simp

/-- Both adjacent positive fans use one half of the same receiving-owner fee.
A run of zero steps is allowed to cross position zero in the fixed reading. -/
theorem halves (g : Fin m→ℕ) (sum : (∑ j,g j)=16) (f : O→ℝ) :
    (∑ j,if 0<g j then (f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j)+f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j))/2 else 0)=
      ∑ i,if used g i then f i else 0 := by
  let a:=fun j : ℕ=>f ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j:ℕ):O)
  have cyclic : (∑ j : Fin m,(a (j.val+1)-a j.val))=0:=by
    rw [Fin.sum_univ_eq_sum_range (fun j=>a (j+1)-a j) m,Finset.sum_range_sub]
    change f ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g m:ℕ):O)-f ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g 0:ℕ):O)=0
    rw [complete g sum,show DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g 0=0 by simp [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt]]
    rw [show ((16:ℕ):O)=0 by decide,Nat.cast_zero,sub_self]
  have id (j : Fin m) : 2*(if 0<g j then (f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j)+f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j))/2 else 0)=
      2*(if 0<g j then f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j) else 0)-(a (j.val+1)-a j.val):=by
    have e : f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j)=a (j.val+1):=congrArg f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.end_prefix g j)
    have b : f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j)=a j.val:=rfl
    by_cases h : 0<g j
    · rw [ite_eq_left h,ite_eq_left h,e,b];ring
    · have z : g j=0:=by omega
      have q : a (j.val+1)=a j.val:=by rw [←e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt,z,Nat.cast_zero,add_zero,b]
      simp [h,q]
  have paid:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>id j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,cyclic,sub_zero,ends g sum f] at paid
  linarith

def transfer (p : Price) (s : ℝ) : ℝ :=
  ∑ i : Fin 16,if s≤(cuts.get i:ℝ)/100 then (price (p.transfer.get i):ℝ) else 0

theorem weights : ∀ (t : Fin 5) (i : Fin 16),0≤(prices.get t).transfer.get i := by decide +kernel

theorem transfer_anti (t : Fin 5) : Antitone (transfer (prices.get t)) := by
  intro a b h
  apply Finset.sum_le_sum
  intro i _
  have co : (0:ℝ)≤price ((prices.get t).transfer.get i):=by
    have w:=weights t i
    unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
  split_ifs <;> first | exact le_rfl | exact co | linarith

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem stored (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0<r) (t : Fin 5) :
    (∑ j,if W.g j=0 then transfer (prices.get t) (length (unitCenter d r (label W j))) else 0)≤
      ∑ b : O,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b:ℝ)*transfer (prices.get t) (length (unitCenter d r (provider W b))-2) := by
  let S:=Finset.univ.filter (fun j=>W.g j=0)
  let H:=fun b=>transfer (prices.get t) (length (unitCenter d r (provider W b))-2)
  have all:=Finset.sum_fiberwise_of_maps_to' (s:=S) (t:=Finset.univ) (g:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g)
    (fun i _=>Finset.mem_univ _) H
  have exactFee (b : O) : (∑ _j∈S.filter (fun j=>DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j=b),H b)=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b:ℝ)*H b:=by
    simp only [S,Finset.filter_filter,Finset.sum_const,nsmul_eq_mul,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount,and_comm]
  simp only [exactFee] at all
  rw [←Finset.sum_filter]
  change (∑ j∈S,transfer (prices.get t) (length (unitCenter d r (label W j))))≤∑ b : O,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b:ℝ)*H b
  rw [all]
  apply Finset.sum_le_sum
  intro j _
  apply transfer_anti t
  let a:=unitCenter d r (label W j)
  let b:=unitCenter d r (provider W (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j))
  have tr : length b≤length (vsub b a)+length a:=by simpa only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] using length_vsub_triangle b a (0,0)
  have leg : length (vsub b a)≤2:=by rw [length_vsub_swap];exact same_provider W hr j
  linarith only [tr,leg]

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
