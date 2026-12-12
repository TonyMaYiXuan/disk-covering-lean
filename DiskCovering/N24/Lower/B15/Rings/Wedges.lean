module

public import DiskCovering.N24.Lower.B15.Rings.Capacity
public import DiskCovering.N24.Lower.B15.Rings.ProfileDomain

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Wedges
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B14 B14.OwnerFan B16.CapIntervals
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi B13.OriginalTriangle
open scoped BigOperators Classical
noncomputable section

theorem read_digit (b : ℕ) (pos : 1<b) (w : Word) (lim : ∀ i,w i<b) (j : Fin 8) :
    digits b w / b^j.val % b = w j := by
  let xs:=List.ofFn w
  have bound (x) (hx : x∈xs) : x<b := by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact lim i
  have atJ : j.val<xs.length := by simp [xs]
  change (Nat.ofDigits b xs/b^j.val)%b=_
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j.val (by omega) xs bound,Nat.ofDigits_mod_eq_head!,List.drop_eq_getElem_cons atJ]
  change ((List.ofFn w)[j.val]) % b = w j
  rw [List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (lim j)

theorem decode (t y : Word) (small : ∀ i,t i<5) (few : ∀ i,y i<3) (j : Fin 8) :
    tDigit (number t y) j.val=t j ∧ earDigit (number t y) j.val=y j := by
  have bound : digits 3 y<6561 := by
    have h:=Nat.ofDigits_lt_base_pow_length (b:=3) (l:=List.ofFn y) (by decide) (fun x hx=>by
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact few i)
    simpa only [digits,List.length_ofFn,Nat.reducePow] using h
  have div : number t y/6561=digits 5 t := by
    rw [number,Nat.add_comm,mul_comm (digits 5 t),Nat.add_mul_div_left _ _ (by decide : 0<6561),Nat.div_eq_of_lt bound,Nat.zero_add]
  have mod : number t y%6561=digits 3 y := by simp [number,Nat.mod_eq_of_lt bound]
  exact ⟨by rw [tDigit,div];exact read_digit 5 (by decide) t small j,
    by rw [earDigit,mod];exact read_digit 3 (by decide) y few j⟩

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C) (a : Action)

def order : Fin 8≃Fin C.rim.size :=
  (Equiv.ofBijective (sitePort a) (perm_site a).bijective_of_finite).trans (finCongr H.shells.symm)
def counts (j : Fin 8) := DiskCovering.N24.Lower.B15.OuterSizes.steps D C (order D C H a j)
def cuts (j : Fin 8) := DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H (order D C H a j)
def profile := number (counts D C H a) (cuts D C H a)

def atShell (code : ℕ) (s : Fin C.rim.size) := slot code ((order D C H a).symm s).val
def outer (code : ℕ) := ∑ p : DiskCovering.N24.Lower.B15.OuterPrices.positions D C,
    DiskCovering.N24.Lower.B15.OuterPrices.charge D C H p (B14.SharedPacket.price (atShell D C H a code p.1))

def intercept (code : ℕ) (p : DiskCovering.N24.Lower.B15.OuterPrices.positions D C) : ℤ :=
  if DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=2 then B14.Leaf.actual.cut (rateId code) (atShell D C H a code p.1)
  else B14.Leaf.actual.intercept (rateId code) (atShell D C H a code p.1)

theorem sum_at (code : ℕ) (s : Fin C.rim.size) :
    (∑ k : Fin (DiskCovering.N24.Lower.B15.OuterSizes.steps D C s),intercept D C H a code ⟨s,k⟩)=
    (DiskCovering.N24.Lower.B15.OuterSizes.steps D C s:ℤ)*B14.Leaf.actual.intercept (rateId code) (atShell D C H a code s)+
    (DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H s:ℤ)*(B14.Leaf.actual.cut (rateId code) (atShell D C H a code s)-
      B14.Leaf.actual.intercept (rateId code) (atShell D C H a code s)) := by
  let o:=B14.Leaf.actual.intercept (rateId code) (atShell D C H a code s)
  let e:=B14.Leaf.actual.cut (rateId code) (atShell D C H a code s)
  have eq (k : Fin (DiskCovering.N24.Lower.B15.OuterSizes.steps D C s)) : intercept D C H a code ⟨s,k⟩=
      o+(if DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩=2 then (1:ℤ) else 0)*(e-o) := by
    by_cases yes:DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩=2 <;> simp [yes,intercept,o,e]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_boole]
  simp [DiskCovering.N24.Lower.B15.OuterSizes.earCount,o,e]

theorem actual (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) (code : ℕ)
    (ok : validCode code=true) :
    (wedgePrice code (profile D C H a):ℝ)+slope code*((2*Real.pi)*scale)≤outer D C H a code*scale := by
  let O:=order D C H a
  let t:=counts D C H a
  let y:=cuts D C H a
  have lim:=DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm
  have small (j : Fin 8) : t j<5 := by
    have h:=lim.byFan (O j)
    have z:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (O j)
    change DiskCovering.N24.Lower.B15.OuterSizes.steps D C (O j)<5;omega
  have few (j : Fin 8) : y j<3 := by
    have b:=Finset.single_le_sum (f:=DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H) (fun s _=>Nat.zero_le _) (Finset.mem_univ (O j))
    rw [lim.total] at b
    change DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H (O j)<3
    have e:=lim.count;omega
  have sum : (∑ p : DiskCovering.N24.Lower.B15.OuterPrices.positions D C,intercept D C H a code p)=wedgePrice code (profile D C H a) := by
    let charge (j : Fin 8) := (t j:ℤ)*B14.Leaf.actual.intercept (rateId code) (slot code j.val)+(y j:ℤ)*
      (B14.Leaf.actual.cut (rateId code) (slot code j.val)-B14.Leaf.actual.intercept (rateId code) (slot code j.val))
    have seq : (List.ofFn charge)=(List.range 8).map (fun j=>
      let o:=B14.Leaf.actual.intercept (rateId code) (slot code j)
      let e:=B14.Leaf.actual.cut (rateId code) (slot code j)
      (tDigit (number t y) j:ℤ)*o+(earDigit (number t y) j:ℤ)*(e-o)) := by
      apply List.ext_getElem
      · simp
      · intro j z _
        have b : j<8 :=by simpa using z
        have dig:=decode t y small few ⟨j,b⟩
        simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,charge,dig.1,dig.2]
    change _ = ((List.range 8).map (fun j =>
      let o := B14.Leaf.actual.intercept (rateId code) (slot code j)
      let e := B14.Leaf.actual.cut (rateId code) (slot code j)
      (tDigit (number t y) j : ℤ) * o + (earDigit (number t y) j : ℤ) * (e - o))).sum
    rw [←seq,Fin.sum_ofFn,Fintype.sum_sigma,←O.sum_comp (fun s=>∑ k,intercept D C H a code ⟨s,k⟩)]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ k : Fin (DiskCovering.N24.Lower.B15.OuterSizes.steps D C (O j)), intercept D C H a code ⟨O j, k⟩) = charge j
    rw [sum_at]
    have slotEq : atShell D C H a code (O j) = slot code j.val :=
      congrArg (fun u : Fin 8 => slot code u.val) (O.symm_apply_apply j)
    rw [slotEq]
    rfl
  let rate : Fin 6:=⟨rateId code,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩
  have entry (p : DiskCovering.N24.Lower.B15.OuterPrices.positions D C) :
      (intercept D C H a code p:ℝ)/10^12+slope code*DiskCovering.N24.Lower.B15.OuterPrices.angle D C H p≤
      DiskCovering.N24.Lower.B15.OuterPrices.charge D C H p (B14.SharedPacket.price (atShell D C H a code p.1)) := by
    let j:=O.symm p.1
    have js:j.val<8:=j.isLt
    have bound:=of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j.val (List.mem_range.mpr (by omega)))
    let v : Fin 11:=⟨atShell D C H a code p.1,by
      change slot code j.val<11;simpa only [ite_eq_right (Nat.ne_of_lt js)] using bound⟩
    have rows:=DiskCovering.N24.Lower.B15.OuterPrices.prices D C H hr hb p rate v
    have sh:=DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb p
    have cut:=lim.short p
    by_cases yes:DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=2
    · simpa [intercept,yes,B16.CapIntervals.earIntercept,B16.CapIntervals.rate,slope,rate,v,B16.CapIntervals.price,
          B14.SharedPacket.price] using rows.2 yes
    · have one:DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=1:=by omega
      simpa [intercept,yes,B16.CapIntervals.ordinaryIntercept,B16.CapIntervals.rate,slope,rate,v,B16.CapIntervals.price,
          B14.SharedPacket.price] using rows.1 one
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>entry p)
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Int.cast_sum,sum,←Finset.mul_sum,(DiskCovering.N24.Lower.B15.OuterTotals.both D C H hr hb).2] at total
  unfold scale
  change _/10^12+_≤outer D C H a code at total
  linarith only [total]

end
end DiskCovering.N24.Lower.B15.Rings.Wedges
