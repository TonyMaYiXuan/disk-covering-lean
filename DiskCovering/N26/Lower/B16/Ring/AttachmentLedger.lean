module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentCostModel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_sq sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain DiskCovering.N26.Lower.Residual.Star DiskCovering.N26.Lower.Residual.Star.RepeatArc
open DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
variable (cap : R≤workingUpper) (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap)))

private def normAt (v : Fin D.m) := length (scaledSite D.center v)
private def xm := normAt D A.root.val

private def chargeSite (p : Prices) (v : Fin D.m) : ℝ :=
  circleCost p (normAt D v) + (p.star:ℝ)*(if v∈neighbors D.center A.root.val then
      capMass (p.linear:ℝ) (p.quadratic:ℝ) (normAt D v)
        (length (vsub (scaledSite D.center v) (scaledSite D.center A.root.val))) (sqNorm (scaledSite D.center A.root.val))
    else 0)

private theorem core_sum (hz : deepSites D.center={A.root.val}) (f : Fin D.m → ℝ) :
    (∑ j∈originalBlock A.root,f j)=f A.root.val+∑ i : Fin A.rim.size,f (A.rim.vertex i) := by
  have split : originalBlock A.root=insert A.root.val (Finset.univ.image A.rim.vertex) := by
    rw [A.rim.vertex_image]
    ext i
    constructor
    · intro hi
      by_cases hs : i∈shellSites D.center
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hi,hs⟩)
      · have h : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hi,hs⟩
        rw [hz,Finset.mem_singleton] at h
        exact Finset.mem_insert.mpr (Or.inl h)
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact origin_mem A.root
      · exact (Finset.mem_inter.mp h).1
  have off : A.root.val∉Finset.univ.image A.rim.vertex := by
    rw [A.rim.vertex_image]
    exact fun h => A.rootDeep (Finset.mem_inter.mp h).2
  calc
    _ = ∑ j∈insert A.root.val (Finset.univ.image A.rim.vertex),f j :=
      congrArg (fun s : Finset (Fin D.m) => ∑ j∈s,f j) split
    _ = _ := by rw [Finset.sum_insert off,Finset.sum_image A.rim.vertex.injective.injOn]

private theorem owner_sum (f : Fin D.m → ℝ) :
    (∑ j∈unitBoundaryCells D.center,f j)=∑ o : Fin D.B,f (D.boundary.owner o) := by
  have eq : Finset.univ.image D.boundary.owner=unitBoundaryCells D.center := by
    ext j; simp only [Finset.mem_image,Finset.mem_univ,true_and,D.boundary.owner_range]
  rw [←eq,Finset.sum_image D.boundary.owner_injective.injOn]

private theorem reindex (e : Fin C.cycle.length ≃ Fin A.rim.size)
    (keys : ∀i,A.rim.vertex (e i)=C.cycle.vertex i) (f : Fin D.m → ℝ) :
    (∑ i : Fin A.rim.size,f (A.rim.vertex i))=∑ i : Fin C.cycle.length,f (C.cycle.vertex i) := by
  rw [←e.sum_comp (fun i => f (A.rim.vertex i))]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (keys i))

private theorem swap_sums {ι : Type*} {κ : Type*} [Fintype ι]
    (ks : List κ) (f : κ → ι → ℝ) :
    (ks.map (fun k => ∑ i,f k i)).sum=∑ i,(ks.map (fun k => f k i)).sum := by
  induction ks with
  | nil => simp
  | cons a ks ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem split_three {κ : Type*} (ks : List κ) (a b c d : κ → ℝ) :
    (ks.map (fun k => a k+b k+c k+d k)).sum=
      (ks.map a).sum+(ks.map b).sum+(ks.map c).sum+(ks.map d).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- The price of each test circle is split between the actual deep site, the
radial attachment, the original rim, and the sixteen individual boundary sites. -/
private theorem paid_sum (p : Prices) (hz : deepSites D.center={A.root.val})
    (e : Fin C.cycle.length ≃ Fin A.rim.size) (keys : ∀i,A.rim.vertex (e i)=C.cycle.vertex i)
    (paid : weighted D A p) :
    Real.pi*((p.outer:ℝ)+(p.star:ℝ)+(p.circles.map (fun q => (q.2:ℝ))).sum) ≤
      circleCost p (xm D A)+extraCost p+
      (∑ i : Fin C.cycle.length,chargeSite D A p (C.cycle.vertex i))+
      (∑ o : Fin D.B,ownerCost p (ownerRadius (D:=atCap D cap) o)) := by
  let w := fun q : Nat × Nat => (q.2:ℝ)
  let r := fun q : Nat × Nat => (q.1:ℝ)/40
  let a := fun (q : Nat × Nat) (j : Fin D.m) => testAperture (r q) (normAt D j)
  let g := fun q : Nat × Nat => if 1/workingUpper-2<r q then Real.arcsin (1/r q) else 0
  have ringAt (q : Nat × Nat) : w q*circleSum D A (r q)=
      w q*a q A.root.val+
      (∑ i : Fin C.cycle.length,w q*a q (C.cycle.vertex i))+
      (∑ o : Fin D.B,w q*a q (D.boundary.owner o))+w q*g q := by
    change w q*((∑ j∈originalBlock A.root,a q j)+(∑ j∈unitBoundaryCells D.center,a q j)+g q)=_
    rw [core_sum D A hz,owner_sum D,reindex D A cap C e keys]
    simp only [mul_add,Finset.mul_sum]
  have sums : (p.circles.map (fun q => w q*circleSum D A (r q))).sum=
      circleCost p (xm D A)+(∑ i : Fin C.cycle.length,circleCost p (normAt D (C.cycle.vertex i)))+
      (∑ o : Fin D.B,circleCost p (normAt D (D.boundary.owner o)))+extraCost p := by
    simp_rw [ringAt]
    rw [split_three,swap_sums,swap_sums]
    rfl
  let mass (v : Fin D.m) := if v∈neighbors D.center A.root.val then
    capMass (p.linear:ℝ) (p.quadratic:ℝ) (normAt D v)
      (length (vsub (scaledSite D.center v) (scaledSite D.center A.root.val))) (sqNorm (scaledSite D.center A.root.val))
    else 0
  have orig : (∑ j : Fin A.rim.size,shellMass D A p.linear p.quadratic j)=
      ∑ i,mass (C.cycle.vertex i) := reindex D A cap C e keys mass
  have own : (∑ o : Fin D.B,ownerCost p (ownerRadius (D:=atCap D cap) o))=
      ∑ o : Fin D.B,ownerCost p (normAt D (D.boundary.owner o)) := rfl
  change Real.pi*_≤(p.outer:ℝ)*(∑ j∈unitBoundaryCells D.center,testAperture (1/workingUpper) (normAt D j))+
    (p.star:ℝ)*(∑ j : Fin A.rim.size,shellMass D A p.linear p.quadratic j)+
    (p.circles.map (fun q => w q*circleSum D A (r q))).sum at paid
  rw [sums,owner_sum D,orig] at paid
  dsimp only [mass] at paid
  rw [own]
  simp only [chargeSite,ownerCost,Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [paid]

private def coeff (p : Prices) (rep : Bool) : ℝ := if rep then 1000000-(p.mix:ℝ) else 1000000

private def anchorFee (p : Prices) (rep : Bool) (o : Fin D.B) : ℝ :=
  if rep then (p.mix:ℝ)/2*ownerHalf (D:=atCap D cap) o else 0

private theorem as_half (o : Fin D.B) :
    Real.arcsin (2/ownerRadius (D:=atCap D cap) o)=ownerHalf (D:=atCap D cap) o := by
  unfold ownerHalf ownerRadius
  rw [scaled_length]
  congr 1
  ring

private theorem actual_cell (p : Prices) (fund : LocalBounds p (xm D A))
    (hz : deepSites D.center={A.root.val}) (i : Fin C.cycle.length) (d rep : Bool)
    (mult : multiplicity (ownerLabel C) (ownerLabel C i)=(if rep then 2 else 1)) :
    coeff p rep*angle (witness C i) (site C (shellSlot C i d))+anchorFee D cap p rep (ownerLabel C i)+
      chargeSite D A p (C.cycle.vertex (shellSlot C i d))+
      ownerCost p (ownerRadius (D:=atCap D cap) (ownerLabel C i))/(multiplicity (ownerLabel C) (ownerLabel C i):ℝ)
        ≤ (if rep then fund.double else fund.single) := by
  let a := originalAssociation C hz i d
  let j := shellSlot C i d
  have limit := fund.cell a rfl rep
  have mass : (if a.near then capMass p.linear p.quadratic a.T a.S (a.X^2) else 0)=
      (if C.cycle.vertex j∈neighbors D.center A.root.val then capMass p.linear p.quadratic
        (normAt D (C.cycle.vertex j)) (deepDist C A.root.val j) (sqNorm (scaledSite D.center A.root.val)) else 0) := by
    change (if nearFlag C A.root.val j then _ else _) = _
    simp only [nearFlag,decide_eq_true_eq]
    split_ifs <;> first | rfl | simp only [show a.X=length (scaledSite D.center A.root.val) from rfl,length_sq]; rfl
  unfold associationCost at limit
  rw [mass] at limit
  change (if rep then (1000000-(p.mix:ℝ))*angle (witness C i) (site C j)+
      (p.mix:ℝ)/2*Real.arcsin (2/ownerRadius (D:=atCap D cap) (ownerLabel C i))
      else 1000000*angle (witness C i) (site C j)) + _ + _ + _ ≤ _ at limit
  have half := as_half D cap (ownerLabel C i)
  have siteDist : a.T=normAt D (C.cycle.vertex j) := rfl
  have ownerDist : a.O=ownerRadius (D:=atCap D cap) (ownerLabel C i) := rfl
  have deep : deepDist C A.root.val j=
      length (vsub (scaledSite D.center (C.cycle.vertex j)) (scaledSite D.center A.root.val)) := rfl
  rw [half,siteDist,ownerDist,deep] at limit
  dsimp only [j] at limit
  rw [mult]
  cases rep
  · simp only [coeff,anchorFee,chargeSite,ite_false,Bool.false_eq_true,Nat.cast_one,div_one,add_zero] at limit ⊢
    linarith only [limit]
  · simp only [coeff,anchorFee,chargeSite,ite_true,Nat.cast_ofNat] at limit ⊢
    linarith only [limit]

private theorem settle (p : Prices) (fund : LocalBounds p (xm D A))
    (hz : deepSites D.center={A.root.val}) (marked : Fin C.cycle.length → Bool)
    (e : Fin C.cycle.length ≃ Fin A.rim.size) (keys : ∀i,A.rim.vertex (e i)=C.cycle.vertex i)
    (w : weighted D A p)
    (mult : ∀i,multiplicity (ownerLabel C) (ownerLabel C i)=(if marked i then 2 else 1))
    (wind : 2*1000000*Real.pi ≤ ∑ i,(coeff p (marked i)*endpointTotal C i+
      2*anchorFee D cap p (marked i) (ownerLabel C i)))
    (enough : (∑ i,if marked i then fund.double else fund.single)+
      (∑ o∈Finset.univ \ used (ownerLabel C),ownerCost p (ownerRadius (D:=atCap D cap) o)) ≤
      max (8*fund.single+8*fund.unused) (6*fund.single+2*fund.double+9*fund.unused)) : False := by
  let O := ownerLabel C
  let f := fun o => ownerCost p (ownerRadius (D:=atCap D cap) o)
  let cost := fun i => chargeSite D A p (C.cycle.vertex i)
  let l := fun i => if marked i then fund.double else fund.single
  have both (i : Fin C.cycle.length) :
      coeff p (marked i)*endpointTotal C i+2*anchorFee D cap p (marked i) (O i)+
        (cost i+cost (finRotate _ i))+2*(f (O i)/(multiplicity O (O i):ℝ)) ≤ 2*l i := by
    have left := actual_cell D A cap C p fund hz i false (marked i) (mult i)
    have right := actual_cell D A cap C p fund hz i true (marked i) (mult i)
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at left right
    unfold endpointTotal
    dsimp only [O,f,cost,l]
    linarith only [left,right]
  have totals := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => both i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,split_owner_cost O f] at totals
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at wind
  have lower := paid_sum D A cap C p hz e keys w
  have partition := Finset.sum_sdiff (f:=f) (Finset.subset_univ (used O))
  have strict := fund.surplus
  change (∑ i,l i)+(∑ o∈Finset.univ \ used O,f o)≤_ at enough
  change _≤circleCost p (xm D A)+extraCost p+(∑ i,cost i)+∑ o,f o at lower
  change 2*1000000*Real.pi≤_ at wind
  nlinarith only [lower,wind,totals,partition,enough,strict]

/-- Add both actual endpoint associations on each shell edge. The repeated
owner is charged exactly twice at half tariff; the remaining original owners
are charged once at the radial upper tariff. -/
theorem original_costs_exclude (hm : D.m=26) (hb : D.B=16) (s8 : A.rim.size=8)
    (p : Prices) (fund : LocalBounds p (length (scaledSite D.center A.root.val))) (hz : deepSites D.center={A.root.val})
    (paid : weighted D A p) (ep : paidEndpoints D cap C p) : False := by
  obtain ⟨e,key⟩ := rim_equiv_labels D A hb cap hm C
  have ids (i : Fin C.cycle.length) := (key i).1
  have size : C.cycle.length=A.rim.size := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have count : C.cycle.length=8 := size.trans s8
  let O := ownerLabel C
  let f := fun o => ownerCost p (ownerRadius (D:=atCap D cap) o)
  have outside : (∑ o∈Finset.univ \ used O,f o)≤((16-(used O).card:Nat):ℝ)*fund.unused := by
    calc
      _ ≤ ∑ _o∈Finset.univ \ used O,fund.unused :=
        Finset.sum_le_sum (fun o _ => fund.owner _ (original_owner_range (D:=atCap D cap) o))
      _ = _ := by
        have countOutside : (Finset.univ \ used O).card=16-(used O).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),Finset.card_univ,Fintype.card_fin]
          exact congrArg (·-(used O).card) hb
        rw [Finset.sum_const,nsmul_eq_mul,countOutside]
  rcases ep with ⟨eight,one,wind⟩|⟨seven,o,twice,one,wind⟩
  · apply settle D A cap C p fund hz (fun _ => false) e ids paid (fun i => one i)
    · simp only [coeff,anchorFee,Bool.false_eq_true,ite_false,mul_zero,add_zero,←Finset.mul_sum]
      linarith only [wind]
    · change (used O).card=8 at eight
      rw [eight,show 16-8=8 by decide,Nat.cast_ofNat] at outside
      simp only [Bool.false_eq_true,ite_false,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,count,Nat.cast_ofNat]
      apply le_trans _ (le_max_left _ _)
      change _+(∑ o∈Finset.univ \ used O,f o)≤_
      linarith only [outside]
  · change multiplicity O o=2 at twice
    have markedSum (v : ℝ) : (∑ i,if O i=o then v else 0)=2*v := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change (multiplicity O o:ℝ)*v=_
      rw [twice]; norm_num
    let flag := fun i => decide (O i=o)
    have on (i) (h : O i=o) : flag i=true := decide_eq_true h
    have off (i) (h : O i≠o) : flag i=false :=
      Bool.eq_false_of_not_eq_true (fun yes => h (of_decide_eq_true yes))
    have multi (i : Fin C.cycle.length) : multiplicity O (O i)=(if flag i then 2 else 1) := by
      by_cases same : O i=o
      · simpa [on i same,same] using twice
      · simpa [off i same] using one i same
    apply settle D A cap C p fund hz flag e ids paid multi
    · have factor (i) : coeff p (flag i)*endpointTotal C i=
          1000000*((if O i=o then 1-(p.mix:ℝ)/1000000 else 1)*endpointTotal C i) := by
        by_cases h : O i=o
        · simp [coeff,on i h,h]; ring
        · simp [coeff,off i h,h]
      have anchor (i) : 2*anchorFee D cap p (flag i) (O i)=
          if O i=o then (p.mix:ℝ)*ownerHalf (D:=atCap D cap) o else 0 := by
        by_cases h : O i=o
        · simp [anchorFee,on i h,h]; ring
        · simp [anchorFee,off i h,h]
      change _ ≤ ∑ i,(coeff p (flag i)*endpointTotal C i+2*anchorFee D cap p (flag i) (O i))
      simp_rw [factor,anchor]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,markedSum]
      change 2*Real.pi≤2*((p.mix:ℝ)/1000000)*ownerHalf (D:=atCap D cap) o+
        ∑ i,(if O i=o then 1-(p.mix:ℝ)/1000000 else 1)*endpointTotal C i at wind
      linarith only [wind]
    · have unit (i) : (if flag i then fund.double else fund.single)=
        fund.single+(if O i=o then fund.double-fund.single else 0) := by
        by_cases h : O i=o
        · simp [on i h,h]
        · simp [off i h,h]
      change (used O).card=7 at seven
      rw [seven,show 16-7=9 by decide,Nat.cast_ofNat] at outside
      simp_rw [unit]
      rw [Finset.sum_add_distrib,markedSum]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,count,Nat.cast_ofNat]
      apply le_trans _ (le_max_right _ _)
      change _+(∑ o∈Finset.univ \ used O,f o)≤_
      linarith only [outside]

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
