module

public import DiskCovering.N26.Lower.B16.K9.Radial.SharedCells

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Basic (length length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Ring.Residual.B16Ring.AttachmentCosts (circleCost ownerCost associationCost weight piLower)
open DiskCovering.N26.Lower.Residual.Star DiskCovering.N26.Lower.Residual.Star.RepeatArc DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity.AngleIncrement DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.Exact.Interval (Contains)
open scoped BigOperators Classical
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem pair_remove {ι : Type*} [Fintype ι] [DecidableEq ι] {p i : ι} (ne : p≠i) (F : ι → ℝ) :
    (∑ j∈Finset.univ \ {p,i},F j)+F p+F i=∑ j,F j := by
  have s := Finset.sum_sdiff (f:=F) (Finset.subset_univ ({p,i}:Finset ι))
  simpa only [Finset.sum_insert (by simpa using ne : p∉({i}:Finset ι)),Finset.sum_singleton,add_assoc] using s

private theorem paired_total {k : Nat} {p i : Fin k} (back : finRotate k p=i) (ne : p≠i) (F : Fin k → ℝ) :
    (∑ j∈Finset.univ \ {p,i},(F j+F (finRotate k j)))+F p+2*F i+F (finRotate k i)=2*∑ j,F j := by
  have h := pair_remove ne (fun j => F j+F (finRotate k j))
  have rot : (∑ j,F (finRotate k j))=∑ j,F j := Equiv.sum_comp (finRotate k) F
  simp only [back,Finset.sum_add_distrib,rot] at h
  rw [Finset.sum_add_distrib]
  linarith only [h]

private theorem ordinary_bound (g : Shared) (ok : SharedBounds g) {z : Fin D.m}
    (single : deepSites D.center={z}) (hx : length (scaledSite D.center z)∈Set.Icc (g.base.lo:ℝ) (g.base.hi:ℝ))
    (i : Fin C.cycle.length) (d : Bool) :
    let j := shellSlot C i d
    1000000*angle (witness C i) (site C j)+charge C g.base z j+
      ownerCost g.base.price (ownerRadius (D:=D) (ownerLabel C i)) ≤ g.base.limit (nearFlag C z j) := by
  have h := ok.ordinary (originalAssociation C single i d) hx
  dsimp only [associationCost,originalAssociation,charge,DiskCovering.N26.Lower.Residual.Star.Six.Row.mass,Row.starRow,deepDist,
    shellRadius,nearFlag] at h ⊢
  rw [length_sq] at h
  simpa only [Bool.false_eq_true,ite_false,decide_eq_true_eq,add_assoc] using h

private theorem common_bound (g : Shared) (ok : SharedBounds g) {z : Fin D.m}
    (single : deepSites D.center={z}) (hx : length (scaledSite D.center z)∈Set.Icc (g.base.lo:ℝ) (g.base.hi:ℝ))
    (o : Fin D.B) (i : Fin C.cycle.length) (left : ownerLabel C ((finRotate _).symm i)=o) (right : ownerLabel C i=o) :
    1000000*(twoSteps C i/2)+charge C g.base z i+ownerCost g.base.price (ownerRadius (D:=D) o)≤
      g.special.limit (nearFlag C z i) := by
  let a := originalAssociation C single i false
  have cert : Window a (twoSteps C i/2) := by
    intro box t op ho ht
    apply window_actual C o i left right op _ ht
    change Contains box (ownerRadius (D:=D) (ownerLabel C i)) at ho
    rwa [right] at ho
  have h := ok.common a hx (twoSteps C i/2) cert
  dsimp only [a,Shared.special,sharedCost,originalAssociation,shellSlot,Bool.false_eq_true,ite_false,
    charge,DiskCovering.N26.Lower.Residual.Star.Six.Row.mass,Row.starRow,deepDist,shellRadius,nearFlag] at h ⊢
  simp only [length_sq,right] at h
  simpa only [Bool.false_eq_true,ite_false,decide_eq_true_eq,add_assoc] using h

private theorem endpoint_paid (g : Shared) (ok : SharedBounds g) {z : Fin D.m} (j : Fin C.cycle.length)
    (off : nearFlag C z j=false) : charge C g.base z j≤(g.outerEnd:ℝ) := by
  have no : C.cycle.vertex j∉neighbors D.center z := of_decide_eq_false off
  simpa only [charge,DiskCovering.N26.Lower.Residual.Star.Six.Row.mass,ite_eq_right no,mul_zero,add_zero] using
    ok.outer _ (original_shell_range C j)

private theorem paid_once {ι ω : Type*} [Fintype ι] [Fintype ω] [DecidableEq ι] [DecidableEq ω]
    (O : ι → ω) (p i : ι) (ne : p≠i) (o : ω) (l : O p=o) (r : O i=o)
    (nine : Fintype.card ι=9) (eight : (used O).card=8) (f : ω → ℝ) :
    (∑ j∈Finset.univ \ {p,i},f (O j))+f o=∑ b∈used O,f b := by
  let E := (Finset.univ : Finset ι) \ {p,i}
  have count : E.card=7 := by simp [E,Finset.card_sdiff_of_subset (Finset.subset_univ _),ne,nine]
  have ho : o∈used O := r ▸ used_mem O i
  have erase : ((used O).erase o).card=7 := by simp [Finset.card_erase_of_mem ho,eight]
  have sub : (used O).erase o⊆E.image O := by
    intro b h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h : b∈used O)
    have no := (Finset.mem_erase.mp h).1
    have lp : j≠p := fun e => no (hj.symm.trans ((congrArg O e).trans l))
    have rp : j≠i := fun e => no (hj.symm.trans ((congrArg O e).trans r))
    exact Finset.mem_image.mpr ⟨j,by simp [E,lp,rp],hj⟩
  have eq : (used O).erase o=E.image O := Finset.eq_of_subset_of_card_le sub
    ((Finset.card_image_le).trans (by omega))
  have size : (E.image O).card=E.card := by rw [←eq,erase,count]
  have factor : (∑ j∈E,f (O j))=∑ b∈(used O).erase o,f b := by
    rw [eq,Finset.sum_image (Finset.card_image_iff.mp size)]
  change (∑ j∈E,f (O j))+f o=_
  rw [factor,Finset.sum_erase_add (s:=used O) _ ho]

/-- Evaluate the common lens at the actual repeated pair. The midpoint
keeps its true deep-neighbor status. Each of the two distinct outer ends
receives its single-circle half-share. -/
theorem shared_excludes (g : Shared) (ok : SharedBounds g) (nine : C.cycle.length=9) (hb : D.B=16)
    {z : Fin D.m} (single : deepSites D.center={z}) (wall : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (five : (neighbors D.center z).card≤5) (eight : (used (ownerLabel C)).card=8)
    (mid : Fin C.cycle.length) (o : Fin D.B) (left : ownerLabel C ((finRotate _).symm mid)=o) (right : ownerLabel C mid=o)
    (farL : nearFlag C z ((finRotate _).symm mid)=false) (farR : nearFlag C z (finRotate _ mid)=false)
    (hx : length (scaledSite D.center z)∈Set.Icc (g.base.lo:ℝ) (g.base.hi:ℝ)) : False := by
  let O := ownerLabel C
  let f := fun b : Fin D.B => ownerCost g.base.price (ownerRadius (D:=D) b)
  let rot := finRotate C.cycle.length
  let p := rot.symm mid
  let E := (Finset.univ : Finset (Fin C.cycle.length)) \ {p,mid}
  let delta := fun j => signedIncrement (site C j) (site C (rot j))
  let F := charge C g.base z
  let H := fun i => g.base.limit (nearFlag C z i)
  let n := (g.base.near:ℝ)
  let t := (g.base.far:ℝ)
  have back : rot p=mid := rot.apply_symm_apply _
  have neq : p≠mid := by
    have size : 1<C.cycle.length := by omega
    intro eq
    have fixed : finRotate C.cycle.length mid=mid := by simpa only [←eq] using back
    have shifted := congrArg Fin.val fixed
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at shifted
    by_cases e : mid.val+1=C.cycle.length
    · rw [e,Nat.mod_self] at shifted; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at shifted; omega
  have each (j : Fin C.cycle.length) :
      1000000*delta j+(F j+F (rot j))+2*f (O j)≤H j+H (rot j) := by
    have l := ordinary_bound C g ok single hx j false
    have h := ordinary_bound C g ok single hx j true
    have angle := (le_abs_self _).trans (endpoint_bound C j)
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l h
    dsimp only [delta,F,f,O,H,rot,endpointTotal] at angle ⊢
    linarith only [l,h,angle]
  have sums := Finset.sum_le_sum (s:=E) (fun j _ => each j)
  have siteEq := paired_total back neq F
  have roleEq := paired_total back neq H
  have angleEq := pair_remove neq delta
  have ownEq := paid_once O p mid neq o left right (by simp [nine]) eight f
  change (∑j∈E,delta j)+delta p+delta mid=∑j,delta j at angleEq
  change (∑j∈E,f (O j))+f o=∑b∈used O,f b at ownEq
  change (∑j∈E,(F j+F (rot j)))+F p+2*F mid+F (rot mid)=2*∑j,F j at siteEq
  change (∑j∈E,(H j+H (rot j)))+H p+2*H mid+H (rot mid)=2*∑j,H j at roleEq
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sums siteEq roleEq
  have wind := mul_le_mul_of_nonneg_right (DiskCovering.N26.Lower.Residual.ShellTurns.winding C) (by positivity : 0≤2*Real.pi)
  rw [one_mul,Finset.sum_mul] at wind
  simp_rw [←physical_delta C] at wind
  change 2*Real.pi≤∑j,delta j at wind
  have main := common_bound C g ok single hx o mid left right
  have step : twoSteps C mid=delta p+delta mid := by simp only [twoSteps,delta,p,rot,Equiv.apply_symm_apply]
  rw [step] at main
  change 1000000*((delta p+delta mid)/2)+F mid+f o≤_ at main
  have eL : F p≤(g.outerEnd:ℝ) := endpoint_paid C g ok p farL
  have eR : F (rot mid)≤(g.outerEnd:ℝ) := endpoint_paid C g ok _ farR
  have rateL : H p=t := by simp only [H,Row.limit,show nearFlag C z p=false from farL,Bool.false_eq_true,ite_false,t]
  have rateR : H (rot mid)=t := by simp [H,t,Row.limit,show nearFlag C z (rot mid)=false from farR]
  rw [rateL,rateR] at roleEq
  have lower := paid C g.base ok.toCircleInputs single wall hx
  change _≤(∑b,f b)+∑j,F j at lower
  have limited := limit_count C g.base ok.higher nine 5 five
  norm_num1 at limited
  change (∑j,H j)≤5*n+4*t at limited
  have outside : (∑b∈Finset.univ \ used O,f b)≤8*(g.base.unused:ℝ) := by
    calc
      _ ≤ ∑ _b∈Finset.univ \ used O,(g.base.unused:ℝ) := Finset.sum_le_sum (fun b _ => ok.owner _ (original_owner_range (D:=D) b))
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),O,eight,hb]
  have partition := Finset.sum_sdiff (f:=f) (Finset.subset_univ (used O))
  let w := 1000000+g.base.price.outer+g.base.price.star+weight g.base.price.circles
  have strict : (g.cap:ℝ)<(piLower:ℝ)*(w:ℝ) := by dsimp [w]; exact_mod_cast ok.gap
  have high := strict.trans_le (mul_le_mul_of_nonneg_right
    (show (piLower:ℝ)≤Real.pi by norm_num [piLower]; linarith only [Real.pi_gt_d20]) (Nat.cast_nonneg w))
  have ww : (w:ℝ)=1000000+(g.base.price.outer:ℝ)+(g.base.price.star:ℝ)+
      (g.base.price.circles.map (fun q => (q.2:ℝ))).sum := by simp [w,weight_cast]
  rw [ww] at high
  have c1 : 8*(g.base.unused:ℝ)+g.outerEnd+(4*n+3*t+g.near)≤(g.cap:ℝ) := by
    simp [Shared.cap,n,t,Nat.cast_max]
  have c2 : 8*(g.base.unused:ℝ)+g.outerEnd+(5*n+2*t+g.far)≤(g.cap:ℝ) := by
    simp [Shared.cap,n,t,Nat.cast_max]
  cases hn : nearFlag C z mid with
  | false =>
    have id : H mid=t := by simp [H,t,hn,Row.limit]
    rw [id] at roleEq
    simp only [Row.limit,hn,Bool.false_eq_true,ite_false,Shared.special] at main
    nlinarith only [eL,eR,main,sums,siteEq,roleEq,angleEq,ownEq,wind,lower,limited,outside,partition,high,c2]
  | true =>
    have id : H mid=n := by simp [H,n,hn,Row.limit]
    rw [id] at roleEq
    simp only [Row.limit,hn,ite_true,Shared.special] at main
    nlinarith only [eL,eR,main,sums,siteEq,roleEq,angleEq,ownEq,wind,lower,limited,outside,partition,high,c1]

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
