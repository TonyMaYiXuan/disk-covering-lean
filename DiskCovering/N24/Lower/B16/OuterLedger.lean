module

public import DiskCovering.N24.Lower.B14.LeafRounding
public import DiskCovering.N24.Lower.B16.CapRows
public import DiskCovering.N24.Lower.B16.ProfileDirectory

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OuterLedger
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B13.OriginalTriangle DiskCovering.N24.Lower.B16.CentralStarBudget
open DiskCovering.N24.Lower.B16.FanCount DiskCovering.N24.Lower.B16.ShellFans DiskCovering.N24.Lower.B16.CapRows DiskCovering.N24.Lower.B16.ProfileDirectory DiskCovering.N24.Lower.B16.CapBoundary
open scoped Classical BigOperators
noncomputable section

theorem extract_digit {n : ℕ} (v : Fin n→ℕ) (bound : ∀ k,v k<17) (i : Fin n) :
    (encode (List.ofFn v)/17^i.val)%17=v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [List.ofFn_succ,encode,Nat.mod_eq_of_lt (bound 0)]
    · let tail:=fun j : Fin n=>v j.succ
      have E : encode (List.ofFn v)/17=encode (List.ofFn tail) := by
        rw [List.ofFn_succ,encode,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (bound 0),
          Nat.zero_add]
      have power : 17^(j.succ.val)=17*17^j.val := by simp [pow_succ,Nat.mul_comm]
      rw [power,←Nat.div_div_eq_div_mul,E]
      exact ih tail (fun k=>bound k.succ) j

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D) (hb : D.B=16)

def countEar (i : Fin C.rim.size) :=
  ((Finset.univ : Finset (Fin (steps D C hb i))).filter (fun k=>physicalSpan D C hb ⟨i,k⟩=2)).card

def Valid (c : DiskCovering.N24.Lower.B16.Profile.Cut) : Prop := c.slope<6 ∧
  ∀ i : DiskCovering.N24.Lower.B16.Profile.I,DiskCovering.N24.Lower.B16.Profile.atSite c i < (if i.val = 7 then 14 else 11)

def priceIndex (c : DiskCovering.N24.Lower.B16.Profile.Cut) (hc : Valid c) (k : Fin 7) : Fin 11 :=
  ⟨DiskCovering.N24.Lower.B16.Profile.atSite c (k.castLE (by decide)),by
    have H:=hc.2 (k.castLE (by decide))
    have ne : (k.castLE (show 7≤8 by decide)).val≠7:=Nat.ne_of_lt k.isLt
    simpa only [ne,ite_false] using H⟩

def measured (sitePrice : Fin C.rim.size → Fin 11) (p : Position D C hb) :=
  let e:=owners D C hb p
  (cross (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2)/2-
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (middle D C hb p))/comparisonRadius^2-
    (DiskCovering.N24.Lower.B16.CapIntervals.price (sitePrice p.1):ℝ)*B13.OriginalTriangle.corner (middle D C hb p) (C.rim.vertex p.1)

def intercepts (rate : Fin 6) (sitePrice : Fin C.rim.size→Fin 11) (p : Position D C hb) : ℤ :=
  if physicalSpan D C hb p=2 then B14.Leaf.actual.cut rate.val (sitePrice p.1).val
    else B14.Leaf.actual.intercept rate.val (sitePrice p.1).val

private theorem at_fan (rate : Fin 6) (j : Fin C.rim.size→Fin 11) (s : Fin C.rim.size) :
    (∑ k : Fin (steps D C hb s),intercepts D C hb rate j ⟨s,k⟩)=
      (steps D C hb s:ℤ)*B14.Leaf.actual.intercept rate.val (j s).val+
      (countEar D C hb s:ℤ)*(B14.Leaf.actual.cut rate.val (j s).val-B14.Leaf.actual.intercept rate.val (j s).val) := by
  let a:=B14.Leaf.actual.intercept rate.val (j s).val
  let b:=B14.Leaf.actual.cut rate.val (j s).val
  let E (k : Fin (steps D C hb s)):=physicalSpan D C hb ⟨s,k⟩=2
  have local_eq (k : Fin (steps D C hb s)) :
      intercepts D C hb rate j ⟨s,k⟩=a+(if E k then (1:ℤ) else 0)*(b-a) := by
    by_cases hit : physicalSpan D C hb ⟨s,k⟩=2
    · simp [intercepts,E,a,b,hit]
    · simp [intercepts,E,a,b,hit]
  simp_rw [local_eq]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_boole]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem total (hR : R≤comparisonRadius) (short : ∀ p,physicalSpan D C hb p≤2)
    (order : Fin 7≃Fin C.rim.size) (c : DiskCovering.N24.Lower.B16.Profile.Cut) (ok : Valid c) :
    let t:=List.ofFn (fun i=>steps D C hb (order i))
    let y:=List.ofFn (fun i=>countEar D C hb (order i))
    (DiskCovering.N24.Lower.B16.Profile.paid B14.Leaf.actual c (encode t) (encode y):ℝ)/10^12+
      (DiskCovering.N24.Lower.B16.CapIntervals.rate ⟨c.slope,ok.1⟩:ℝ)*(2*Real.pi)≤
      ∑ p : Position D C hb,measured D C hb (fun i=>priceIndex c ok (order.symm i)) p := by
  let rate : Fin 6:=⟨c.slope,ok.1⟩
  let j (s : Fin C.rim.size):=priceIndex c ok (order.symm s)
  let t (k : Fin 7):=steps D C hb (order k)
  let y (k : Fin 7):=countEar D C hb (order k)
  have fc:=DiskCovering.N24.Lower.B16.FanCount.count D C hb hR
  have ist (k : Fin 7) : t k<17 := by
    have L:=Finset.single_le_sum (f:=steps D C hb) (fun s _=>Nat.zero_le (steps D C hb s)) (Finset.mem_univ (order k))
    dsimp only [t];omega
  have isy (k : Fin 7) : y k<17 := by
    have lo : y k≤t k := by
      simpa only [y,t,countEar,Finset.card_univ,Fintype.card_fin] using
        (Finset.card_filter_le Finset.univ (fun s : Fin (steps D C hb (order k))=>physicalSpan D C hb ⟨order k,s⟩=2))
    exact lo.trans_lt (ist k)
  have code : (∑ p : Position D C hb,intercepts D C hb rate j p)=
      DiskCovering.N24.Lower.B16.Profile.paid B14.Leaf.actual c (encode (List.ofFn t)) (encode (List.ofFn y)) := by
    rw [Fintype.sum_sigma,←order.sum_comp (fun i=>∑ k,intercepts D C hb rate j ⟨i,k⟩)]
    apply Finset.sum_congr rfl
    intro i _
    have E:=at_fan D C hb rate j (order i)
    simpa only [j,Equiv.symm_apply_apply,priceIndex,rate,DiskCovering.N24.Lower.B16.Profile.fan,extract_digit t ist,extract_digit y isy,t,y] using E
  have row (p : Position D C hb) :
      (intercepts D C hb rate j p:ℝ)/10^12+(DiskCovering.N24.Lower.B16.CapIntervals.rate rate:ℝ)*sector D C hb p≤measured D C hb j p := by
    by_cases ear : physicalSpan D C hb p=2
    · simpa only [intercepts,ite_eq_left ear,DiskCovering.N24.Lower.B16.CapIntervals.earIntercept,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,
        measured] using ear_prices D C hb hR p ear rate (j p.1)
    · have pos:=DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hR p
      have limited:=short p
      have one : physicalSpan D C hb p=1 := by
        dsimp only [physicalSpan] at limited ear ⊢;omega
      simpa only [intercepts,ite_eq_right ear,DiskCovering.N24.Lower.B16.CapIntervals.ordinaryIntercept,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,
        measured] using ordinary_prices D C hb hR p one rate (j p.1)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>row p)
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Int.cast_sum,←Finset.mul_sum,sector_sum D C hb,code] at sum
  exact sum

def weight (c : DiskCovering.N24.Lower.B16.Profile.Cut) (v : DiskCovering.N24.Lower.B16.Profile.I) : ℚ := ((DiskCovering.N24.Lower.B16.Profile.atSite c v:ℚ)-4)/8

def fees (site : DiskCovering.N24.Lower.B16.Profile.I→Fin D.m) (c : DiskCovering.N24.Lower.B16.Profile.Cut) (f : D.Face) :=
  ∑ k : DiskCovering.N24.Lower.B16.Profile.I,(weight c k:ℝ)*corner f (site k)

def amount (site : DiskCovering.N24.Lower.B16.Profile.I→Fin D.m) (c : DiskCovering.N24.Lower.B16.Profile.Cut) (f : D.Face) :=
  normalized D f+fees D site c f

def inner (site : DiskCovering.N24.Lower.B16.Profile.I→Fin D.m) (c : DiskCovering.N24.Lower.B16.Profile.Cut) :=
  (∑ f∈patch D C,amount D site c f)+(∑ i : Fin C.rim.size,amount D site c (C.rim.outsideFace i))

/-- Each complete interior star has angle two pi. Splitting its charge
over the genuine face partition gives exactly the inner fourteen faces
and the one priced shell corner of each exterior SOO face. -/
theorem identity (site : DiskCovering.N24.Lower.B16.Profile.I→Fin D.m) (inj : Function.Injective site)
    (interior : ∀ v,site v∈interiorSites D.center)
    (order : Fin 7≃Fin C.rim.size)
    (shell : ∀ i : Fin 7,site (i.castLE (by decide))=C.rim.vertex (order i))
    (c : DiskCovering.N24.Lower.B16.Profile.Cut) (ok : Valid c) :
    (∑ p : Position D C hb,measured D C hb (fun i=>priceIndex c ok (order.symm i)) p)=
      inner D C site c-(∑ k : DiskCovering.N24.Lower.B16.Profile.I,(weight c k:ℝ)*(2*Real.pi)) := by
  have stars : (∑ f : D.Face,fees D site c f)=∑ k : DiskCovering.N24.Lower.B16.Profile.I,(weight c k:ℝ)*(2*Real.pi) := by
    unfold fees
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.mul_sum,sum_star D.normalizedCover (mem_interiorSites.mp (interior k))]
  have middle_fee (p : Position D C hb) : fees D site c (middle D C hb p)=
      (DiskCovering.N24.Lower.B16.CapIntervals.price (priceIndex c ok (order.symm p.1)):ℝ)*corner (middle D C hb p) (C.rim.vertex p.1) := by
    let k : DiskCovering.N24.Lower.B16.Profile.I:=(order.symm p.1).castLE (by decide)
    have sk : site k=C.rim.vertex p.1 := (shell (order.symm p.1)).trans (congrArg C.rim.vertex (order.apply_symm_apply _))
    have off (u : DiskCovering.N24.Lower.B16.Profile.I) (ne : u≠k) : site u∉(middle D C hb p).val := by
      intro m
      have mark : site u∈marks D (middle D C hb p):=Finset.mem_filter.mpr ⟨m,interior u⟩
      rw [marked_middle] at mark
      exact ne (inj ((Finset.mem_singleton.mp mark).trans sk.symm))
    rw [fees,Finset.sum_eq_single k (by intro i _ ne;rw [corner,dite_eq_right (off i ne),mul_zero])
      (fun no=>False.elim (no (Finset.mem_univ _))),sk]
    rfl
  have pure_fee (f : D.Face) (fp : f∈pure D) : fees D site c f=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have off : site i∉f.val := fun m=>mem_interiorSites.mp (interior i) (pure_vertex D fp _ m)
    rw [corner,dite_eq_right off,mul_zero]
  have F:=parts D C hb (fees D site c)
  rw [stars,Finset.sum_eq_zero (fun f hf=>pure_fee f hf),add_zero] at F
  simp_rw [middle_fee] at F
  have A:=parts D C hb (normalized D)
  have keptSum:=Finset.sum_sdiff (Finset.subset_univ (pure D)) (f:=normalized D)
  change (∑ f∈kept D,normalized D f)+(∑ f∈pure D,normalized D f)=(∑ f : D.Face,normalized D f) at keptSum
  have O:=shoelace D
  rw [middle_shoelace D C hb] at O
  simp only [ownerCross,one_owner_side,Finset.sum_singleton,edgeCross,Finset.sum_div] at O
  simp only [measured,sub_div,Finset.sum_sub_distrib,inner,amount,Finset.sum_add_distrib]
  dsimp only [normalized,Minimality.B13OwnerArea.p] at A keptSum O ⊢
  linarith only [A,F,keptSum,O]

open B14.LeafRounding in
theorem credits (c : DiskCovering.N24.Lower.B16.Profile.Cut) (ok : Valid c) :
    -(∑ k : DiskCovering.N24.Lower.B16.Profile.I,(weight c k:ℝ)*(2*Real.pi))-(DiskCovering.N24.Lower.B16.CapIntervals.rate ⟨c.slope,ok.1⟩:ℝ)*(2*Real.pi)≤
      ((B14.Leaf.actual.circle c.slope:ℝ)+∑ k : DiskCovering.N24.Lower.B16.Profile.I,(B14.Leaf.actual.unary (DiskCovering.N24.Lower.B16.Profile.atSite c k):ℝ))/10^12 := by
  let rate : Fin 6:=⟨c.slope,ok.1⟩
  have circle := (negTurn_le (DiskCovering.N24.Lower.B16.CapIntervals.rate rate)).trans
    (show (negTurnUpper (DiskCovering.N24.Lower.B16.CapIntervals.rate rate):ℝ)≤(B14.Leaf.actual.circle c.slope:ℝ)/10^12 by
      exact_mod_cast rounding.1 rate)
  have unary (k : DiskCovering.N24.Lower.B16.Profile.I) : -(weight c k:ℝ)*(2*Real.pi)≤(B14.Leaf.actual.unary (DiskCovering.N24.Lower.B16.Profile.atSite c k):ℝ)/10^12 := by
    have a:=ok.2 k
    let i : Fin 14:=⟨DiskCovering.N24.Lower.B16.Profile.atSite c k,by split at a <;> omega⟩
    apply (negTurn_le _).trans
    have h := (Rat.cast_le (K := ℝ)).mpr (rounding.2 i)
    have eq : ((i.val : ℚ)-4)/8 = weight c k := rfl
    rw [eq] at h
    push_cast at h
    exact h
  have U:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>unary k)
  simp only [neg_mul,Finset.sum_neg_distrib,←Finset.sum_div] at U circle
  rw [add_div]
  linarith only [circle,U]

end
end DiskCovering.N24.Lower.B16.OuterLedger
