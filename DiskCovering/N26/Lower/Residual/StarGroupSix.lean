module

public import DiskCovering.N26.Lower.Residual.StarGroupSources

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (length length_nonneg length_sq)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.RepeatArc
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

theorem select_owner (eight : C.cycle.length=8) (seven : (used (ownerLabel C)).card=7) :
    ∃ o : Fin D.B,multiplicity (ownerLabel C) o=2 ∧ ∀ i,
      ownerLabel C i≠o → multiplicity (ownerLabel C) (ownerLabel C i)=1 := by
  let O := ownerLabel C
  have length : Fintype.card (Fin C.cycle.length)=8 := by simp [eight]
  have units : Fintype.card (Fin C.cycle.length)≤(used O).card+1 := by
    rw [length,show (used O).card=7 from seven]
  have qty := repeated_count O units
  rw [length,show (used O).card=7 from seven] at qty
  obtain ⟨i,h⟩ : ∃ i,multiplicity O (O i)=2 := by
    by_contra! all
    simp only [ite_eq_right (all _),Finset.sum_const_zero] at qty
    norm_num at qty
  let o := O i
  have ho : o∈used O := used_mem O i
  refine ⟨o,h,?_⟩
  intro j other
  let q := O j
  have hq : q∈(used O).erase o := Finset.mem_erase.mpr ⟨other,used_mem O j⟩
  have rest := Finset.sum_le_sum (s:=((used O).erase o).erase q) (fun x hx =>
    Nat.succ_le_of_lt (mult_pos O (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))))
  have five : 5≤∑ x∈((used O).erase o).erase q,multiplicity O x := by
    simpa [Finset.card_erase_of_mem hq,Finset.card_erase_of_mem ho,show (used O).card=7 from seven] using rest
  have e1 := Finset.sum_erase_add (s:=used O) (multiplicity O) ho
  have e2 := Finset.sum_erase_add (s:=(used O).erase o) (multiplicity O) hq
  rw [summed_mult,length] at e1
  have base : multiplicity O o=2 := h
  have p := mult_pos O (used_mem O j)
  change multiplicity O q=1
  change 0<multiplicity O q at p
  omega

def Price.ownerCharge (r : Price) (o : Fin D.B) (i : Fin C.cycle.length) (z : Fin D.m) : ℝ :=
  let p := r.base.owner (ownerRadius (D:=D) (ownerLabel C i))
  if ownerLabel C i=o then p/2+(r.group:ℝ)*r.wide (D:=D) z o/2 else p

def Price.extra (r : Price) (z : Fin D.m) (o : Fin D.B) (i : Fin C.cycle.length) : ℝ :=
  r.base.charge C z i+(r.group:ℝ)*r.outside C z o i

def Price.anchor (r : Price) (o : Fin D.B) (i : Fin C.cycle.length) : ℝ :=
  if ownerLabel C i=o then (r.mix:ℝ)*ownerHalf (D:=D) o/2 else 0

def Price.factor (r : Price) (o : Fin D.B) (i : Fin C.cycle.length) : ℝ :=
  if ownerLabel C i=o then 1-(r.mix:ℝ) else 1

private theorem half_eq (o : Fin D.B) : Real.arcsin (2/ownerRadius (D:=D) o)=ownerHalf (D:=D) o := by
  unfold ownerHalf ownerRadius
  rw [scaled_length]
  congr 1
  ring

private theorem charged {r : Price} {z : Fin D.m} (hz : deepSites D.center={z}) (o : Fin D.B)
    (i : Fin C.cycle.length) (d : Bool) :
    let j := shellSlot C i d
    r.cost (original C hz o i d)=r.factor C o i*angle (witness C i) (site C j)+
      r.anchor C o i+r.extra C z o j+r.ownerCharge C o i z := by
  let j := shellSlot C i d
  let a := original C hz o i d
  have mass : r.base.star a.toAssociation=r.base.mass (D:=D) z (C.cycle.vertex j) := by
    change (if nearFlag C z j then _ else _) = _
    simp only [Six.Row.mass,nearFlag,decide_eq_true_eq]
    split_ifs
    · rw [←length_sq (scaledSite D.center z)]
      rfl
    · rfl
  have area : wideMass (r.base.β:ℝ) (r.base.γ:ℝ) a.O a.delta (a.X^2)=r.wide (D:=D) z (ownerLabel C i) := by
    change wideMass _ _ _ _ (length (scaledSite D.center z)^2)=_
    rw [length_sq]; rfl
  change r.cost a=_
  unfold Price.cost
  rw [mass,area]
  change (if flag C o i then _ else _)=_
  simp only [Price.factor,Price.anchor,Price.extra,Price.ownerCharge,Six.Row.charge,Price.outside]
  have ow : a.O=ownerRadius (D:=D) (ownerLabel C i) := rfl
  have sw : a.w=witness C i := rfl
  have sx : a.x=site C j := rfl
  have st : a.T=shellRadius C j := rfl
  by_cases label : ownerLabel C i=o
  · have tag : flag C o i=true := decide_eq_true label
    have guardedSlot : guarded (flag C o) (shellSlot C i d)=true := by
      cases d
      · exact Bool.or_eq_true_iff.mpr (.inl tag)
      · change guarded (flag C o) (finRotate C.cycle.length i)=true
        unfold guarded
        rw [Equiv.symm_apply_apply]
        exact Bool.or_eq_true_iff.mpr (.inr tag)
    simp only [tag,ite_true,guardedSlot,mul_zero,add_zero,ow,sw,sx,st,half_eq,label]
    ring
  · have untagged : ¬flag C o i=true := fun h => label (of_decide_eq_true h)
    simp only [ite_eq_right untagged,ite_eq_right label,one_mul,add_zero,ow,sw,sx,st]
    have ag : a.guarded=guarded (flag C o) (shellSlot C i d) := rfl
    rw [ag]
    by_cases g : guarded (flag C o) (shellSlot C i d)=true
    · simp only [ite_eq_left g,mul_zero,add_zero]
      ring
    · simp only [ite_eq_right g]
      ring

theorem table_contradiction (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex)
    (seven : (used (ownerLabel C)).card=7) (o : Fin D.B) (m2 : multiplicity (ownerLabel C) o=2)
    (m1 : ∀ i,ownerLabel C i≠o → multiplicity (ownerLabel C) (ownerLabel C i)=1)
    (r : Price) {owners shells : Exact.Certificate.CompactStream.Payload} (verified : r.verify owners shells=true)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ))
    (gap : r.gap (nearFlag C z) (flag C o)) : False := by
  let n := nearFlag C z
  let b := flag C o
  obtain ⟨good,unused,source⟩ := r.verified verified
  have base := all_lower C r.base good.1 hz shell near hx
  have group := true_group C r good hz near hx o
  have g0 : (0:ℝ)≤r.group := by exact_mod_cast good.2.2.1
  have theta : (r.mix:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨by exact_mod_cast good.2.2.2.1,by exact_mod_cast good.2.2.2.2⟩
  have wind := blended C o theta
  change 2*Real.pi≤2*(r.mix:ℝ)*ownerHalf (D:=D) o+∑ i,r.factor C o i*endpointTotal C i at wind
  let pc := fun o' : Fin D.B => r.base.owner (ownerRadius (D:=D) o')
  let O := ownerLabel C
  have twice (w : ℝ) : (∑ i,if O i=o then w else 0)=2*w := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change (multiplicity O o:ℝ)*w=_
    rw [show multiplicity O o=2 from m2]; norm_num
  have shares (i : Fin C.cycle.length) : r.ownerCharge C o i z=
      pc (O i)/(multiplicity O (O i):ℝ)+(if O i=o then (r.group:ℝ)*r.wide (D:=D) z o/2 else 0) := by
    by_cases h : O i=o
    · simp [Price.ownerCharge,pc,O] at h ⊢
      simp only [h,m2,ite_true,Nat.cast_ofNat]
    · have k := m1 i h
      simp [Price.ownerCharge,pc,O,show ownerLabel C i≠o from h,k]
  have own : (∑ i,r.ownerCharge C o i z)=(∑ u∈used O,pc u)+(r.group:ℝ)*r.wide (D:=D) z o := by
    simp_rw [shares]
    rw [Finset.sum_add_distrib,split_owner_cost O pc,twice]
    ring
  have anch : (∑ i,r.anchor C o i)=(r.mix:ℝ)*ownerHalf (D:=D) o := by
    change (∑ i,if O i=o then _ else 0)=_
    rw [twice]; ring
  have pair (i : Fin C.cycle.length) :
      r.factor C o i*endpointTotal C i+2*r.anchor C o i+
      (r.extra C z o i+r.extra C z o (finRotate _ i))+2*r.ownerCharge C o i z ≤
      (r.limit (role n b i false):ℝ)+(r.limit (role n b i true):ℝ) := by
    have left := source (original C hz o i false) hx
    have right := source (original C hz o i true) hx
    rw [charged C hz o i false] at left
    rw [charged C hz o i true] at right
    change _≤(r.limit (role n b i false):ℝ) at left
    change _≤(r.limit (role n b i true):ℝ) at right
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at left right
    dsimp only [endpointTotal]
    linarith only [left,right]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pair i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,own,anch] at sum
  have un : (∑ u∈Finset.univ \ used O,pc u)≤10*(r.base.unused:ℝ) := by
    calc
      _≤∑ _u∈Finset.univ \ used O,(r.base.unused:ℝ) :=
        Finset.sum_le_sum (fun u _ => unused _ (original_owner_range (D:=D) u))
      _=_ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),O,seven,hb]
  have owners := Finset.sum_sdiff (f:=pc) (Finset.subset_univ (used O))
  have shellCharges : (∑ i,r.extra C z o i)=(∑ i,r.base.charge C z i)+(r.group:ℝ)*∑ i,r.outside C z o i := by
    simp [Price.extra,Finset.sum_add_distrib,Finset.mul_sum]
  rw [shellCharges] at sum
  have enough := mul_le_mul_of_nonneg_left group g0
  change _≤(∑ o,pc o)+_ at base
  have wp : (0:ℝ)≤∑ i,(r.base.w i:ℝ) := Finset.sum_nonneg (fun i _ => by exact_mod_cast good.1.2.2.2.2.2.2.1 i)
  have pp : (0:ℝ)≤r.base.p := by exact_mod_cast good.1.2.2.2.2.1
  have mp : (0:ℝ)≤r.base.μ := by exact_mod_cast good.1.2.2.2.2.2.1
  have tp : 0≤(r.base.total:ℝ)+(r.group:ℝ) := by unfold Six.Row.total; push_cast; linarith only [wp,pp,mp,g0]
  have g : (r.upper n b:ℝ)<(Six.Row.piLo:ℝ)*((r.base.total:ℝ)+(r.group:ℝ)) := by exact_mod_cast gap
  have final := g.trans_le (mul_le_mul_of_nonneg_right
    (show (Six.Row.piLo:ℝ)≤Real.pi by norm_num [Six.Row.piLo]; linarith only [Real.pi_gt_d20]) tp)
  unfold Price.upper Six.Row.total at final
  push_cast at final
  rw [Finset.sum_add_distrib] at final
  nlinarith only [wind,sum,un,owners,base,enough,final]

theorem six_repeated_impossible (hm : D.m=26) (hb : D.B=17) {z : Fin D.m}
    (hz : deepSites D.center={z}) (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (six : (neighbors D.center z).card=6) (seven : (used (ownerLabel C)).card=7) : False := by
  have eight := ((shell_cases C hm).2.2.2 hb).1
  obtain ⟨mask,bind,_,_,_⟩ := seventeen_deep_mask D le_rfl C z eight hz shell
  have card : mask.card=6 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective] at six; exact six
  have near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex := by
    rw [←bind]; exact Finset.image_subset_image (Finset.subset_univ mask)
  obtain ⟨o,m2,m1⟩ := select_owner C eight seven
  let n := nearFlag C z
  let b := flag C o
  have cn : count n=6 := by
    have eq : Finset.univ.filter (fun j => n j=true)=mask := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,n,nearFlag,decide_eq_true_eq,←bind]
      constructor
      · intro mem
        obtain ⟨i,hi,h⟩ := Finset.mem_image.mp mem
        exact C.cycle.vertex_injective h ▸ hi
      · exact Finset.mem_image_of_mem _
    rw [count,eq,card]
  have cb : count b=2 := by simpa only [count,b,flag,decide_eq_true_eq,multiplicity,fiber] using m2
  let X := length (scaledSite D.center z)
  have hX : X≤(E:ℝ) := (deep_radius D le_rfl hz).trans (by norm_num [E,workingUpper])
  obtain ⟨j,hx,gap⟩ := Data.select eight n b cn cb (length_nonneg _) hX
  exact table_contradiction C hb hz shell near seven o m2 m1 (Data.row j) (Data.accept j) hx gap

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
