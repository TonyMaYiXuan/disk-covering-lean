module

public import DiskCovering.N26.Lower.Residual.StarTerminalData

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Terminal
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (blend length length_nonneg length_sq)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.RepeatArc DiskCovering.N26.Lower.Residual.Star.GroupCircle
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def position {z : Fin D.m} (hz : deepSites D.center={z}) (o : Fin D.B) (mid : Fin C.cycle.length)
    (hn : nearFlag C z mid=true) (j : Fin C.cycle.length) (d : Bool) : Position :=
  { toSource := original C hz o j d
    common := decide (shellSlot C j d=mid)
    commonNear := fun h => by change nearFlag C z (shellSlot C j d)=true; rwa [of_decide_eq_true h] }

def owns (o : Fin D.B) (mid j : Fin C.cycle.length) (d : Bool) : ℝ :=
  if ownerLabel C j=o then (if shellSlot C j d=mid then (13:ℝ)/20 else (7:ℝ)/20) else 1

def angleCharge (o : Fin D.B) (mid j : Fin C.cycle.length) (d : Bool) : ℝ :=
  if ownerLabel C j=o ∧ shellSlot C j d≠mid then term C o (shellSlot C j d) else 0

def Tariff.ownerCost (r : Tariff) (z : Fin D.m) (o : Fin D.B) (j : Fin C.cycle.length) :=
  r.base.owner (ownerRadius (D:=D) (ownerLabel C j))+
    (if ownerLabel C j=o then (r.group:ℝ)*r.wide (D:=D) z o else 0)

theorem charged (r : Tariff) {z : Fin D.m} (hz : deepSites D.center={z}) (o : Fin D.B)
    (mid : Fin C.cycle.length) (hn : nearFlag C z mid=true) (j : Fin C.cycle.length) (d : Bool) :
    let k := shellSlot C j d
    r.cost (position C hz o mid hn j d)=r.factor C o j*angle (witness C j) (site C k)+
      (r.mix:ℝ)*angleCharge C o mid j d+r.extra C z o k+owns C o mid j d*r.ownerCost C z o j := by
  let k := shellSlot C j d
  let s := position C hz o mid hn j d
  have mass : r.base.star s.toAssociation=r.base.mass (D:=D) z (C.cycle.vertex k) := by
    change (if nearFlag C z k then _ else _)=_
    simp only [Six.Row.mass,nearFlag,decide_eq_true_eq]
    split_ifs
    · rw [←length_sq (scaledSite D.center z)]
      rfl
    · rfl
  have area : wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2)=r.wide (D:=D) z (ownerLabel C j) := by
    change wideMass _ _ _ _ (length (scaledSite D.center z)^2)=_
    rw [length_sq]; rfl
  change r.cost s=_
  unfold Tariff.cost
  rw [mass,area]
  have rep : s.repeated=flag C o j := rfl
  have guard : s.guarded=guarded (flag C o) k := rfl
  have cm : s.common=decide (k=mid) := rfl
  have op : s.O=ownerRadius (D:=D) (ownerLabel C j) := rfl
  have rad : s.T=shellRadius C k := rfl
  have sw : s.w=witness C j := rfl
  have sx : s.x=site C k := rfl
  rw [rep,guard,cm,op,rad,sw,sx]
  change _=r.factor C o j*angle (witness C j) (site C k)+(r.mix:ℝ)*angleCharge C o mid j d+
    r.extra C z o k+owns C o mid j d*r.ownerCost C z o j
  simp only [GroupCircle.Price.factor,GroupCircle.Price.extra,Six.Row.charge,GroupCircle.Price.outside,owns,angleCharge,Tariff.ownerCost,term]
  by_cases label : ownerLabel C j=o
  · have tag : flag C o j=true := decide_eq_true label
    have marked : guarded (flag C o) (shellSlot C j d)=true := by
      cases d
      · exact Bool.or_eq_true_iff.mpr (.inl tag)
      · change guarded (flag C o) (finRotate C.cycle.length j)=true
        unfold guarded
        rw [Equiv.symm_apply_apply]
        exact Bool.or_eq_true_iff.mpr (.inr tag)
    have mark : guarded (flag C o) k=true := marked
    simp only [label,tag,ite_true,mark,mul_zero,add_zero,true_and,decide_eq_true_eq]
    by_cases hit : k=mid
    · simp [show shellSlot C j d=mid from hit,hit]
      ring
    · simp [show shellSlot C j d≠mid from hit,hit]
      ring
  · have tag : ¬flag C o j=true := fun h => label (of_decide_eq_true h)
    have noAngle : ¬(ownerLabel C j=o ∧ shellSlot C j d≠mid) := fun h => label h.1
    simp only [ite_eq_right label,ite_eq_right tag,ite_eq_right noAngle,one_mul,add_zero,mul_zero]
    by_cases marked : guarded (flag C o) (shellSlot C j d)=true
    · have mark : guarded (flag C o) k=true := marked
      simp only [ite_eq_left mark,mul_zero,add_zero]
      ring
    · have mark : ¬guarded (flag C o) k=true := marked
      simp only [ite_eq_right mark]
      ring

private theorem two (f : Fin C.cycle.length → ℝ) {p i : Fin C.cycle.length} (ne : p≠i) :
    (∑ j,if j=p then f p else if j=i then f i else 0)=f p+f i := by
  have split (j : Fin C.cycle.length) : (if j=p then f p else if j=i then f i else 0)=
      (if j=p then f p else 0)+(if j=i then f i else 0) := by
    by_cases eq : j=p <;> simp_all
  simp_rw [split]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem exclude (A : Classification.ActualCentral.Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=17)
    {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (degree : (neighbors D.center z).card=7) (seven : (used (ownerLabel C)).card=7) : False := by
  let R := finRotate C.cycle.length
  obtain ⟨o,i,twice,lp,li,near_i,missing⟩ := repeated_meets_ear C A hm hb hz shell degree seven
  let p := R.symm i
  have back : R p=i := R.apply_symm_apply i
  have eight := ((shell_cases C hm).2.2.2 hb).1
  have di : p≠i ∧ R i≠i := by
    have fact {k : ℕ} (h : k=8) : ∀ j : Fin k,(finRotate k).symm j≠j ∧ finRotate k j≠j := by
      subst k; decide +kernel
    exact fact eight i
  let O := ownerLabel C
  have seteq : fiber O o={p,i} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|last
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lp⟩
      · obtain rfl := Finset.mem_singleton.mp last
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,li⟩
    · change multiplicity O o≤({p,i}:Finset (Fin C.cycle.length)).card
      have no : p∉({i}:Finset (Fin C.cycle.length)) := fun h => di.1 (Finset.mem_singleton.mp h)
      rw [twice,Finset.card_insert_of_notMem no,Finset.card_singleton]
  have tags (j : Fin C.cycle.length) : O j=o ↔ j=p ∨ j=i := by
    simpa [fiber] using Finset.ext_iff.mp seteq j
  have once (j : Fin C.cycle.length) (other : O j≠o) : multiplicity O (O j)=1 := by
    obtain ⟨old,old2,old1⟩ := select_owner C eight seven
    have eq : old=o := by
      by_contra dif
      have a := old1 i (fun e => dif (e.symm.trans li))
      rw [li,twice] at a
      contradiction
    exact old1 j (eq.symm ▸ other)
  obtain ⟨mask,bind,_,_,_⟩ := seventeen_deep_mask D le_rfl C z eight hz shell
  have card : mask.card=7 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective] at degree; exact degree
  have allnear : neighbors D.center z⊆Finset.univ.image C.cycle.vertex := by
    rw [←bind]; exact Finset.image_subset_image (Finset.subset_univ mask)
  let a := nearFlag C z
  let b := flag C o
  have ca : count a=7 := by
    have eq : Finset.univ.filter (fun j => a j=true)=mask := by
      ext j; simp [a,nearFlag,←bind,Finset.mem_image,C.cycle.vertex_injective.eq_iff]
    rw [count,eq,card]
  have cb : count b=2 := by simpa only [count,b,flag,decide_eq_true_eq,multiplicity,fiber] using twice
  have xcap : length (scaledSite D.center z)≤(E:ℝ) := (deep_radius D le_rfl hz).trans (by norm_num [E,workingUpper])
  obtain ⟨index,hx⟩ := Data.slice (length_nonneg _) xcap
  let r := Data.row index
  have gap := Data.domain eight index a b i ca cb (decide_eq_true lp) (decide_eq_true li) near_i missing
  obtain ⟨good,unused,source⟩ := r.verified (Data.accept index)
  have base := all_lower C r.base good.1 hz shell allnear hx
  have group := true_group C r.toPrice good hz allnear hx o
  have ν : (0:ℝ)≤r.group := by exact_mod_cast good.2.2.1
  have θ : (0:ℝ)≤r.mix := by exact_mod_cast good.2.2.2.1
  have one : 0≤1-(r.mix:ℝ) := sub_nonneg.mpr (by exact_mod_cast good.2.2.2.2)
  let endpoints := fun j => angleCharge C o i j false+angleCharge C o i j true
  let shares := fun j => owns C o i j false+owns C o i j true
  have pFirst : shellSlot C p false=p := rfl
  have pNext : shellSlot C p true=i := back
  have iFirst : shellSlot C i false=i := rfl
  have iNext : shellSlot C i true=R i := rfl
  have pOwner : ownerLabel C p=o := lp
  have fees (j : Fin C.cycle.length) : endpoints j=
      if j=p then term C o p else if j=i then term C o (R i) else 0 := by
    by_cases first : j=p
    · subst j
      unfold endpoints angleCharge
      rw [pFirst,pNext]
      simp [pOwner,di.1]
    · by_cases second : j=i
      · subst j
        unfold endpoints angleCharge
        rw [iFirst,iNext]
        simp [li,di.2,di.1.symm]
      · have other := mt (tags j).mp (not_or.mpr ⟨first,second⟩)
        simp [endpoints,angleCharge,show ownerLabel C j≠o from other,first,second]
  have auth (j : Fin C.cycle.length) : shares j=if O j=o then (1:ℝ) else 2 := by
    by_cases yes : O j=o
    · rw [ite_eq_left yes]
      rcases (tags j).mp yes with first|second
      · subst j
        unfold shares owns
        rw [pFirst,pNext]
        norm_num [pOwner,di.1]
      · subst j
        unfold shares owns
        rw [iFirst,iNext]
        norm_num [li,di.2]
    · rw [ite_eq_right yes]
      norm_num [shares,owns,show ownerLabel C j≠o from yes]
  have credit : (∑ j,endpoints j)=term C o p+term C o (R i) := by
    simp_rw [fees]
    let f := fun j : Fin C.cycle.length => if j=p then term C o p else term C o (R i)
    have h := two C f di.1
    simpa only [f,ite_eq_left rfl,ite_eq_right di.1.symm] using h
  have blend : 2*Real.pi≤(r.mix:ℝ)*(∑ j,endpoints j)+(∑ j,r.factor C o j*endpointTotal C j) := by
    have tr := mul_le_mul_of_nonneg_left (terminal_winding C o i di.1 lp li) θ
    have ep := mul_le_mul_of_nonneg_left (endpoint_winding C) one
    change _≤(1-(r.mix:ℝ))*(∑ j,endpointTotal C j) at ep
    have step (j : Fin C.cycle.length) : r.factor C o j*endpointTotal C j=
        (r.mix:ℝ)*(if j=p ∨ j=i then 0 else endpointTotal C j)+(1-(r.mix:ℝ))*endpointTotal C j := by
      dsimp [GroupCircle.Price.factor]
      by_cases h : O j=o
      · simp [show ownerLabel C j=o from h,(tags j).mp h]
      · simp [show ownerLabel C j≠o from h,mt (tags j).mpr h]; ring
    have total := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => step j)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at total
    rw [total,credit]
    change (r.mix:ℝ)*(2*Real.pi)≤(r.mix:ℝ)*
      (term C o p+term C o (R i)+∑ j,if j=p ∨ j=i then 0 else endpointTotal C j) at tr
    nlinarith only [tr,ep]
  let pc := fun u : Fin D.B => r.base.owner (ownerRadius (D:=D) u)
  have twoMarks (q : ℝ) : (∑ j,if O j=o then q else 0)=2*q := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change (multiplicity O o:ℝ)*q=_
    rw [twice]; norm_num
  have capShare (j : Fin C.cycle.length) : shares j*r.ownerCost C z o j=
      2*(pc (O j)/(multiplicity O (O j):ℝ))+(if O j=o then (r.group:ℝ)*r.wide (D:=D) z o else 0) := by
    rw [auth]
    change (if O j=o then 1 else 2)*(pc (O j)+(if O j=o then (r.group:ℝ)*r.wide (D:=D) z o else 0))=_
    by_cases label : O j=o
    · rw [ite_eq_left label,ite_eq_left label,label,twice]
      push_cast
      ring
    · simp only [ite_eq_right label,add_zero,once j label,Nat.cast_one,div_one]
  have own : (∑ j,shares j*r.ownerCost C z o j)=2*(∑ u∈used O,pc u)+2*(r.group:ℝ)*r.wide (D:=D) z o := by
    simp_rw [capShare]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,split_owner_cost O pc,twoMarks]
    ring
  have pair (j : Fin C.cycle.length) :
      r.factor C o j*endpointTotal C j+(r.mix:ℝ)*endpoints j+(r.extra C z o j+r.extra C z o (R j))+
        shares j*r.ownerCost C z o j ≤ (r.limitAt a b i j false:ℝ)+(r.limitAt a b i j true:ℝ) := by
    have l := source (position C hz o i near_i j false) hx
    have h := source (position C hz o i near_i j true) hx
    rw [charged C r hz o i near_i j false] at l
    rw [charged C r hz o i near_i j true] at h
    change _≤(r.limitAt a b i j false:ℝ) at l
    change _≤(r.limitAt a b i j true:ℝ) at h
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l h
    dsimp only [shares,endpoints,endpointTotal]
    linarith only [l,h]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pair j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,own] at sum
  have un : (∑ u∈Finset.univ \ used O,pc u)≤10*(r.base.unused:ℝ) := by
    calc
      _ ≤ ∑ _u∈Finset.univ \ used O,(r.base.unused:ℝ) :=
        Finset.sum_le_sum (fun u _ => unused _ (original_owner_range (D:=D) u))
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),O,seven,hb]
  have owners := Finset.sum_sdiff (f:=pc) (Finset.subset_univ (used O))
  have extra : (∑ j,r.extra C z o j)=(∑ j,r.base.charge C z j)+(r.group:ℝ)*∑ j,r.outside C z o j := by
    simp [GroupCircle.Price.extra,Finset.sum_add_distrib,Finset.mul_sum]
  rw [extra] at sum
  have enough := mul_le_mul_of_nonneg_left group ν
  change _≤(∑ u,pc u)+_ at base
  have wp : (0:ℝ)≤∑ i,(r.base.w i:ℝ) := Finset.sum_nonneg (fun i _ => by exact_mod_cast good.1.2.2.2.2.2.2.1 i)
  have pp : (0:ℝ)≤r.base.p := by exact_mod_cast good.1.2.2.2.2.1
  have mp : (0:ℝ)≤r.base.μ := by exact_mod_cast good.1.2.2.2.2.2.1
  have tp : 0≤(r.base.total:ℝ)+(r.group:ℝ) := by unfold Six.Row.total; push_cast; linarith only [wp,pp,mp,ν]
  have g : (r.ceiling a b i:ℝ)<(Six.Row.piLo:ℝ)*((r.base.total:ℝ)+(r.group:ℝ)) := by exact_mod_cast gap
  have fin := g.trans_le (mul_le_mul_of_nonneg_right
    (show (Six.Row.piLo:ℝ)≤Real.pi by norm_num [Six.Row.piLo]; linarith only [Real.pi_gt_d20]) tp)
  unfold Tariff.ceiling Six.Row.total at fin
  push_cast at fin
  rw [Finset.sum_add_distrib] at fin
  nlinarith only [blend,sum,un,owners,base,enough,fin]

end
end DiskCovering.N26.Lower.Residual.Star.Terminal
