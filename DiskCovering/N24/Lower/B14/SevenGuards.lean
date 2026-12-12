module

public import DiskCovering.N24.Lower.B14.SingleDeepArea

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SevenGuards
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N24.Lower.B14.SupportCircle Minimality.SupportPrices Minimality.TangentData.SupportPrices
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

private theorem duplicates (hk : C.rim.size=8) (h7 : (used D C.rim).card=7) :
    ∃ x y : Fin C.rim.size,x≠y ∧ owner D C.rim x=owner D C.rim y ∧
      Set.InjOn (owner D C.rim) (↑(Finset.univ.erase x)) ∧
      Set.InjOn (owner D C.rim) (↑(Finset.univ.erase y)) ∧
      (Finset.univ.erase y).image (owner D C.rim)=used D C.rim := by
  let j := owner D C.rim
  have existsPair : ∃ x y,x≠y ∧ j x=j y := by
    by_contra! no
    have inj : Function.Injective j := fun a b h => by_contra (fun ne => no a b ne h)
    have card := Finset.card_image_of_injective Finset.univ inj
    change (used D C.rim).card=_ at card
    rw [h7,Finset.card_univ,Fintype.card_fin,hk] at card
    omega
  obtain ⟨x,y,ne,eq⟩ := existsPair
  have image {a b : Fin C.rim.size} (ab : a≠b) (e : j a=j b) :
      (Finset.univ.erase a).image j=used D C.rim := by
    ext h
    constructor
    · exact fun m => (Finset.image_subset_image (Finset.erase_subset _ _)) m
    · rintro m
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp m
      by_cases ka : k=a
      · exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨ab.symm,Finset.mem_univ _⟩,e.symm.trans (ka ▸ hk)⟩
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨ka,Finset.mem_univ _⟩,hk⟩
  have inj {a b : Fin C.rim.size} (ab : a≠b) (e : j a=j b) : Set.InjOn j (↑(Finset.univ.erase a)) := by
    apply Finset.card_image_iff.mp
    rw [image ab e,h7,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hk]
  exact ⟨x,y,ne,eq,inj ne eq,inj ne.symm eq.symm,image ne.symm eq.symm⟩

private theorem repeated_cap (hu : D.rho≤comparisonRadius) (k : Fin D.B) :
    Energy.SupportCapacity.G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) k) ≤
      253652255039/1000000000000 - (841376/1000000)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) k := by
  have cert := line_sound (tangent_checked 37) (Or.inr (Or.inl rfl)) (actual_arc_domain D hu k)
  change Energy.SupportCapacity.G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) k)≤
    ((tangent 37).intercept:ℝ)-((tangent 37).price:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) k at cert
  have b : (tangent 37).intercept=253652255039/1000000000000 := by decide +kernel
  have p : (tangent 37).price=841376/1000000 := by decide +kernel
  simpa only [b,p,Rat.cast_div,Rat.cast_ofNat] using cert

/-- Exactly two original edges have the repeated guard. Their contribution
is capped once. Every other edge contributes its individually measured
positive turn. -/
private theorem clipped {x y : Fin C.rim.size} (ne : x≠y) (eq : owner D C.rim x=owner D C.rim y)
    (inj : Set.InjOn (owner D C.rim) (↑(Finset.univ.erase y)))
    (image : (Finset.univ.erase y).image (owner D C.rim)=used D C.rim) (hu : D.rho≤comparisonRadius) :
    let t := fun i => DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (C.rim.vertex i))
      (D.center (C.rim.vertex (finRotate C.rim.size i)))
    1≤(∑ i∈(Finset.univ.erase y).erase x,max 0 (t i))+
      Energy.SupportCapacity.G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D C.rim x)) := by
  let j := owner D C.rim
  let E := (Finset.univ : Finset (Fin C.rim.size)).erase y
  let I := E.erase x
  let t := fun i => DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (C.rim.vertex i))
    (D.center (C.rim.vertex (finRotate C.rim.size i)))
  have holds (k) : j k∈used D C.rim := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  let weight (o : Fin D.B) := if h : o∈used D C.rim then
    (if (hits D C.rim o).card=1 then max 0 (t (oneEdge D C.rim ⟨o,h⟩))
      else Energy.SupportCapacity.G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) else 0
  have base := mixed_positive_widths D C.rim hu (C.winding hu)
  have amounts : 1≤∑ o∈used D C.rim,weight o := by
    rw [←Finset.sum_coe_sort (used D C.rim) weight]
    simpa [weight,t] using base
  rw [←image,Finset.sum_image inj] at amounts
  have xin : x∈E := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have wx : weight (j x)=Energy.SupportCapacity.G (rQ:ℝ) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (j x)) := by
    have bad : (hits D C.rim (j x)).card≠1 := by
      intro h
      exact ne (Finset.card_le_one.mp h.le x (by simp [hits,j]) y (by simp [hits,j,eq]))
    simp only [weight,dite_eq_left (holds x),ite_eq_right bad]
  have single (i : Fin C.rim.size) (hi : i∈I) : hits D C.rim (j i)={i} := by
    ext k
    simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro h
      have ie := (Finset.mem_erase.mp hi).2
      by_cases ky : k=y
      · have hxi : j x=j i := eq.trans (ky ▸ h)
        exact False.elim ((Finset.mem_erase.mp hi).1 (inj ie xin hxi.symm))
      · exact inj (Finset.mem_erase.mpr ⟨ky,Finset.mem_univ _⟩) ie h
    · rintro rfl; rfl
  have wi (i : Fin C.rim.size) (hi : i∈I) : weight (j i)=max 0 (t i) := by
    have sq := single i hi
    have hcard : (hits D C.rim (j i)).card=1 := by simp [sq]
    have h := chosen_owner D C.rim ⟨j i,holds i⟩
    have mem : oneEdge D C.rim ⟨j i,holds i⟩∈hits D C.rim (j i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [sq,Finset.mem_singleton] at mem
    simp only [weight,dite_eq_left (holds i),ite_eq_left hcard,mem]
  change 1≤∑ i∈E,weight (j i) at amounts
  rw [←Finset.sum_erase_add E _ xin,wx] at amounts
  change 1≤(∑ i∈I,weight (j i))+_ at amounts
  rwa [Finset.sum_congr rfl wi] at amounts


/-- A single deep site leaves eight central faces. Their area excludes
all seven-guard configurations, even when the two uses are nonadjacent. -/
theorem exclude (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) (h7 : (used D C.rim).card=7) : False := by
  obtain ⟨x,y,ne,eq,ix,iy,img⟩ := duplicates D C hk h7
  let E := (Finset.univ : Finset (Fin C.rim.size)).erase y
  let I := E.erase x
  let j := owner D C.rim
  let a := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (j i)
  let p := fun i => D.center (C.rim.vertex i)
  let next := finRotate C.rim.size
  let t := fun i => DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (next i))
  let δ := fun i => DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (next i))
  let area := fun i => cross (p i) (p (next i))/2/(250/1019:ℝ)^2
  let G := Energy.SupportCapacity.G (rQ:ℝ) (a x)
  have hu := D.rho_lt.le.trans hR
  have xm : x∈E := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have ec : E.card=7 := by simp [E,Finset.card_erase_of_mem,hk]
  have ic : I.card=6 := by simp [I,Finset.card_erase_of_mem xm,ec]
  have split (f : Fin C.rim.size → ℝ) : (∑ i,f i)=(∑ i∈I,f i)+f x+f y := by
    rw [Finset.sum_erase_add E _ xm,Finset.sum_erase_add Finset.univ _ (Finset.mem_univ y)]
  have capValue : (B15.Radial.SevenGapData.cap : ℝ) = 9861 / 125000 := by
    norm_num [B15.Radial.SevenGapData.cap]
  have arc (k : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) k ≤ 9861 / 125000 := by
    rw [← capValue]
    exact (B15.Radial.arc_domain D hu k).2.trans B15.Radial.arc_cap
  have mass := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (used D C.rim) (fun i _ => arc i)
  change 1-((D.B:ℝ)-((used D C.rim).card:ℝ))*(9861/125000)≤_ at mass
  have ownerCount : (D.B : ℝ) = 14 := by exact_mod_cast hb
  have guardCount : ((used D C.rim).card : ℝ) = 7 := by exact_mod_cast h7
  rw [ownerCount, guardCount, ← img, Finset.sum_image iy] at mass
  change 1-((14:ℝ)-7)*(9861/125000)≤∑ i∈E,a i at mass
  rw [←Finset.sum_erase_add E _ xm] at mass
  change 1-((14:ℝ)-7)*(9861/125000)≤(∑ i∈I,a i)+a x at mass
  have phys := clipped D C ne eq iy img hu
  change 1≤(∑ i∈I,max 0 (t i))+G at phys
  have g : G≤253652255039/1000000000000-(841376/1000000)*a x := repeated_cap D hu (j x)
  have f (i : Fin C.rim.size) : max 0 (t i)≤184551/1000000-(3/4)*a i := by
    have tang := Energy.SupportCapacity.TangentCertificate.sound_third B15.Radial.SevenRadiusData.checked
      (by norm_num [B15.Radial.SevenGapData.r]) (Or.inl rfl)
      B15.Radial.arc_cap (B15.Radial.arc_domain D hu (j i))
    have bound := (B15.Radial.face_turn_bound D C.rim hu i).trans tang
    have price : B15.Radial.SevenRadiusData.ordinary.price=3/4 := by decide +kernel
    have base : B15.Radial.SevenRadiusData.ordinary.intercept≤184551/1000000 := by decide +kernel
    have b : (B15.Radial.SevenRadiusData.ordinary.intercept:ℝ)≤184551/1000000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr base
      push_cast at h
      exact h
    have h : t i≤(B15.Radial.SevenRadiusData.ordinary.intercept:ℝ)-(3/4)*a i := by
      change t i ≤ (B15.Radial.SevenRadiusData.ordinary.intercept : ℝ) -
        (B15.Radial.SevenRadiusData.ordinary.price : ℝ) * a i at bound
      simpa only [price, Rat.cast_div, Rat.cast_ofNat] using bound
    have cap : a i≤9861/125000 := arc (j i)
    exact max_le (by linarith only [cap]) (by linarith)
  have ax : 0≤a x := ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (j x)).le
  have positive (k : Fin C.rim.size) (m : k∈I) : 0<t k := by
    by_contra! bad
    have P := phys
    rw [←Finset.sum_erase_add I _ m,max_eq_left bad,add_zero] at P
    have h := Finset.sum_le_sum (s:=I.erase k) (fun i _=>f i)
    rw [Finset.sum_sub_distrib,Finset.sum_const,←Finset.mul_sum,
      Finset.card_erase_of_mem m,ic,nsmul_eq_mul] at h
    have remain := Finset.sum_erase_add I a m
    have ak : a k≤9861/125000 := arc (j k)
    norm_num at h mass
    linarith only [P,h,g,remain,ak,mass,ax]
  have rest : (∑ i∈I,max 0 (t i))=∑ i∈I,t i :=
    Finset.sum_congr rfl (fun i hi=>max_eq_right (positive i hi).le)
  rw [rest] at phys
  have wt := C.winding hu
  change (∑ i,t i)=1 at wt
  rw [split t] at wt
  have pair : t x+t y≤G := by linarith
  have tx := DiskCovering.N24.Lower.B14.SingleDeepArea.turn_lower_of_seven_distinct D C hu hb hk x ix
  have ty := DiskCovering.N24.Lower.B14.SingleDeepArea.turn_lower_of_seven_distinct D C hu hb hk y iy
  change (43984480561/1000000000000:ℝ)≤t x at tx
  change (43984480561/1000000000000:ℝ)≤t y at ty
  have posGap (i : Fin C.rim.size) (h : 0≤t i) : 0≤δ i := by
    change 0≤δ i/(2*Real.pi) at h
    simpa using (le_div_iff₀ (by positivity : 0<2*Real.pi)).mp h
  have one (i : Fin C.rim.size) (m : i∈I) :
      (6548/100)*a i+(849/100)*δ i-9815/1000≤area i :=
    Minimality.B15Area.sector_price D C.rim (DiskCovering.N24.Lower.B14.EightAreaGrid.planeFor .single)
      (fun hi hp => DiskCovering.N24.Lower.B14.EightAreaGrid.tree_sound DiskCovering.N24.Lower.B14.EightAreaGrid.single_accepted hi hp) hR i
      (posGap i (positive i m).le)
  have two (i : Fin C.rim.size) (h : 0≤t i) :
      (1502/100)*a i+(179/100)*δ i-1325/1000≤area i :=
    Minimality.B15Area.sector_price D C.rim (DiskCovering.N24.Lower.B14.EightAreaGrid.planeFor .double)
      (fun hi hp => DiskCovering.N24.Lower.B14.EightAreaGrid.tree_sound DiskCovering.N24.Lower.B14.EightAreaGrid.double_accepted hi hp) hR i (posGap i h)
  have s := Finset.sum_le_sum (s:=I) one
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,ic,nsmul_eq_mul] at s
  have X := two x (by linarith only [tx])
  have Y := two y (by linarith only [ty])
  have ay : a y=a x := congrArg (Energy.Analytic.RadialStrictVoronoiCover.arc D) eq.symm
  rw [ay] at Y
  have e (i : Fin C.rim.size) : δ i=(2*Real.pi)*t i := by
    dsimp only [δ,t,DiskCovering.Geometry.Basic.SignedAngle.turn]; field_simp [Real.pi_ne_zero]
  have fullGap : (∑ i∈I,δ i)+δ x+δ y=2*Real.pi := by
    simp only [e,←Finset.mul_sum]; linear_combination (2*Real.pi)*wt
  have bound : δ x+δ y ≤ (2*Real.pi)*(253652255039/1000000000000-(841376/1000000)*a x) := by
    rw [e,e,←mul_add]
    exact mul_le_mul_of_nonneg_left (pair.trans g) (by positivity)
  have comp : -(2*Real.pi)*((841376/1000000)*a x)≤
      -(2*(314159/100000:ℝ))*((841376/1000000)*a x) := by
    have h := mul_le_mul_of_nonneg_right
      (show 2*(314159/100000:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d20])
      (mul_nonneg (by norm_num : (0:ℝ)≤841376/1000000) ax)
    linarith only [h]
  have low : (10393/1000:ℝ)<∑ i,area i := by
    rw [split area]
    have ac : a x≤9861/125000 := arc (j x)
    linarith only [s,X,Y,mass,fullGap,bound,comp,ac,ax,Real.pi_gt_d20,Real.pi_lt_d20]
  have upper := actual_shell_area D.normalizedCover C.rim
  rw [DiskCovering.N24.Lower.B14.SingleDeepArea.card_eight D C hk hd] at upper
  have rh : D.rho≤250/1019 := hu.trans (by norm_num [comparisonRadius,comparisonQ])
  have sq := (sq_le_sq₀ D.radius_nonneg (by norm_num : 0≤(250/1019:ℝ))).mpr rh
  have hfac : 0≤8*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by dsimp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A]; positivity
  have hi : (∑ i,area i)≤8*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    dsimp only [area,p,next]
    rw [←Finset.sum_div,←Finset.sum_div]
    apply (div_le_iff₀ (by norm_num)).mpr
    exact upper.trans (mul_le_mul_of_nonneg_left sq hfac)
  linarith only [low,hi,coarse_A]

end
end DiskCovering.N24.Lower.B14.SevenGuards
