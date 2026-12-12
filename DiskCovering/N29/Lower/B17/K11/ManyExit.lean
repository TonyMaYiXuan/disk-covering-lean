module

public import DiskCovering.N29.Lower.B17.K11.ManyLedger
meta import DiskCovering.N29.Lower.B17.K11.ManyLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Exact.Interval DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

private theorem removed (S : Finset Slot) (f : Slot→ℝ) :
    (∑ i∈kept S,f i)+(∑ i∈S,f (tip i))=∑ i,f i := by
  have all := Finset.sum_sdiff (f:=f) (Finset.subset_univ (S.image tip))
  rwa [Finset.sum_image (fun _ _ _ _ e => keys.1 e)] at all

theorem budgets : ∀ e : Fin 4,budgetOverrun e.val<0 := by native_decide

/-- Actual number of SSO rows, surviving ordinary SOO and clipped owner
triangles. An additional deep site's fixed/moving debit is charged once. -/
def ringTotal (rows ears : ℕ) (extra : ℚ) :=
  ((17-2*ears:ℕ):ℚ)*(cost 0+tol 0)+(rows:ℚ)*(cost 1+tol 1)+(ears:ℚ)*(cost 2+tol 2)+
    (ears:ℚ)*fixedCap ownerBox+extra-(3141592/1000000)*(2*adv+demand)

theorem ring_failure (T : MarkedRing D Q k) (E : Packet D hb) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (_cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hs : P.size=k) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (a : Orientation D.labels) (extra : ℚ)
    (supply : Real.pi*(demand:ℝ)≤totalPay d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d)
      (neighbors D.labels.1 T.x∩shell Q (positiveOwners d) D.labels.1) T.x+(extra:ℝ))
    (budget : ringTotal k (origins D hb).card extra<0) :
    (∃ j,ringShellNet a T j < -(tol 1:ℝ)) ∨
      ∃ j∈kept (origins D hb),ringNet a T E j < -(tol (if j∈origins D hb then 2 else 0):ℝ) := by
  let S := origins D hb
  let K := kept S
  let H := fun i : Slot => ownerPay (length (scaled d (ownerAt D hb i)))
  have sub : S⊆K := starts_kept D hb
  have c := size S
  have remaining := Finset.card_sdiff_add_card_eq_card sub
  have count : (K \ S).card=17-2*S.card := by change K.card+S.card=17 at c;omega
  by_contra! h
  have sh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h.1 j)
  have ow := Finset.sum_le_sum (s:=K) (fun j hj => h.2 j hj)
  have tags (x y : ℝ) : (∑ i∈K,if i∈S then x else y)=((17-2*S.card:ℕ):ℝ)*y+(S.card:ℝ)*x := by
    have z := (Finset.sum_sdiff (f:=fun i => if i∈S then x else y) sub).symm
    have free : (∑ i∈K \ S,if i∈S then x else y)=∑ _i∈K \ S,y :=
      Finset.sum_congr rfl (fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)
    have paid : (∑ i∈S,if i∈S then x else y)=∑ _i∈S,x := Finset.sum_congr rfl (fun _ hi => ite_eq_left hi)
    rw [free,paid] at z;simpa [count,nsmul_eq_mul] using z
  have totalTurn : (∑ i∈K,advance D hb i)=∑ i,ownerTurn D hb i := by
    simp only [advance,Finset.sum_add_distrib]
    have f : K.filter (·∈S)=S := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)
    change (∑ i∈K,ownerTurn D hb i)+(∑ i∈K,if i∈S then ownerTurn D hb (tip i) else 0)=_
    rw [←Finset.sum_filter,f];exact removed S _
  have paidCost : (∑ i∈K,(cost (if i∈S then 2 else 0):ℝ))=
      ((17-2*S.card:ℕ):ℝ)*(cost 0:ℝ)+(S.card:ℝ)*(cost 2:ℝ) := by simpa only [apply_ite] using tags (cost 2:ℝ) (cost 0:ℝ)
  have paidTol : (∑ i∈K,(tol (if i∈S then 2 else 0):ℝ))=
      ((17-2*S.card:ℕ):ℝ)*(tol 0:ℝ)+(S.card:ℝ)*(tol 2:ℝ) := by simpa only [apply_ite] using tags (tol 2:ℝ) (tol 0:ℝ)
  simp only [ringShellNet,ringNet,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_neg_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,totalTurn] at sh ow
  rw [paidCost,paidTol] at ow
  have tel := ring_balance T E P n29 hs q full a
  have need := supply
  rw [←ring_debits D T hb] at need
  have erased := removed S H
  have owner (i) : H (tip i)≤(fixedCap ownerBox:ℝ) := by
    have owns := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ (tip i))
    apply owner_bound (B:=ownerBox) _ (fun j => (price_checks.1 j).2.2)
    constructor
    · simpa [ownerBox] using T.owner_low _ owns
    · have bound := T.bound (ownerAt D hb (tip i));norm_num [ownerBox,B18.Classification.Eighteen.Chord.q] at bound ⊢;linarith only [bound]
  have pay := Finset.sum_le_sum (s:=S) (fun i _ => owner i)
  simp only [Finset.sum_const,nsmul_eq_mul] at pay
  have angle := mul_le_mul_of_nonneg_left (border_turn D hb L) (show 0≤(adv:ℝ) by norm_num [adv,advancePrice])
  have op := sub_neg.mp budget
  have price : ((17-2*S.card:ℕ):ℝ)*((cost 0:ℝ)+tol 0)+(k:ℝ)*((cost 1:ℝ)+tol 1)+
      (S.card:ℝ)*((cost 2:ℝ)+tol 2)+(S.card:ℝ)*(fixedCap ownerBox:ℝ)+(extra:ℝ)<
      (3141592/1000000)*(2*(adv:ℝ)+demand) := by
    have cast := (Rat.cast_lt (K:=ℝ)).2 op
    simpa only [S,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using cast
  have pi := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (show 0≤2*(adv:ℝ)+demand by exact_mod_cast price_checks.2.2.1)
  dsimp only [H] at pay erased
  nlinarith only [sh,ow,tel,need,erased,pay,angle,pi,price]

theorem old_ring_budget (T : Original D Q) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (full : Q=Finset.univ \ positiveOwners d) :
    Real.pi*(demand:ℝ)≤totalPay d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d)
      (neighbors D.labels.1 T.x∩shell Q (positiveOwners d) D.labels.1) T.x+(0:ℚ) ∧
    ringTotal 11 (origins D hb).card 0<0 := by
  have subset : neighbors D.labels.1 T.x⊆shell Q (positiveOwners d) D.labels.1 := by
    intro i mem
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (T.image.symm ▸ mem)
    exact T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have dis : Disjoint Q (positiveOwners d) := Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (full ▸ hv)).2
  have h := needed T.mass (dis.mono_left (Finset.filter_subset _ _))
  have small := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Count.at_most_three T L cap (hb:=hb)
  refine ⟨by simpa [Finset.inter_eq_left.mpr subset] using h,?_⟩
  simpa [ringTotal,budgetOverrun] using budgets ⟨(origins D hb).card,by omega⟩

theorem failure (T : Original D Q) (E : Packet D hb) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hs : P.size=11) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (a : Orientation D.labels) :
    (∃ j,shellNet a T j < -(tol 1:ℝ)) ∨
      ∃ j∈kept (origins D hb),net a T E j < -(tol (if j∈origins D hb then 2 else 0):ℝ) := by
  have u := old_ring_budget T L cap hb full
  exact ring_failure (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) E P L cap n29 hs q full a 0 u.1 u.2

theorem ring_exclude {fuel : Fuel} (ok : Certified fuel) (T : MarkedRing D Q k) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hs : P.size=k)
    (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) (all : Ordinary D hb) (extra : ℚ)
    (supply : Real.pi*(demand:ℝ)≤totalPay d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d)
      (neighbors D.labels.1 T.x∩shell Q (positiveOwners d) D.labels.1) T.x+(extra:ℝ))
    (budget : ringTotal k (origins D hb).card extra<0) : False := by
  obtain ⟨first,cuts⟩ := ok
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation L
  obtain ⟨E⟩ := packet D hb all
  rcases ring_failure T E P L cap n29 hs q full a extra supply budget with ⟨j,bad⟩|⟨j,hj,bad⟩
  · obtain ⟨box,geom,extra,m⟩ := ring_shell_chart T L cap full j
    have ck := triggered first .shell (decide (j∈T.marked)) (decide (finRotate k j∈T.marked)) (Or.inr rfl)
    have price := run_sound box geom extra m fuel.outer ck
    rw [ring_shell_price T L full a pos j] at bad;exact (not_lt_of_ge price) bad
  by_cases isEar : j∈origins D hb
  · have row := E.actual j hj
    simp only [ends,next,isEar,ite_true,Finset.image_insert,Finset.image_singleton] at row
    obtain ⟨box,geom,extra,eq⟩ := ring_jump_local T (E.w j) (E.non j hj) (Finset.mem_filter.mp isEar).2 row L cap full a pos
    have price := cuts _ _ box geom extra
    rw [←eq] at price
    exact (not_lt_of_ge price) (by simpa [ringNet,advance,face,ends,next,ringJumpNet,isEar,tag] using bad)
  · let w := fun _ : Slot => E.w j
    have mem : rimTriple D hb w j∈D.labels.1 := by simpa [ends,next,isEar,rimTriple,w,tip,Finset.insert_comm] using E.actual j hj
    have eq : ringNet a T E j=ringRimNet a T hb w j := by simp [ringNet,advance,face,ends,next,isEar,ringRimNet,rimTriple,w,tip,Finset.insert_comm]
    rw [eq,ring_rim_price D a T L cap hb w j (E.non j hj) mem] at bad
    obtain ⟨box,geom,extra⟩ := ring_ordinary_chart T L coarse cap full hb a pos w j (E.non j hj) mem
    let p := decide (E.w j∈neighbors D.labels.1 T.x)
    have ck := triggered first .ordinary p p (Or.inl ⟨rfl,rfl⟩)
    have pay := run_sound (l:=0) (y:=0) box geom extra (by intro e;cases e) fuel.outer ck
    have h := (not_lt_of_ge pay)
    apply h
    simpa [isEar,fee,tag,physical,parameters,signed,p,w] using bad

theorem exclude {fuel : Fuel} (ok : Certified fuel) (T : Original D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hs : P.size=11)
    (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) (all : Ordinary D hb) : False := by
  have u := old_ring_budget T L cap hb full
  exact ring_exclude ok (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) P L coarse cap n29 hs q full all 0 u.1 u.2

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
