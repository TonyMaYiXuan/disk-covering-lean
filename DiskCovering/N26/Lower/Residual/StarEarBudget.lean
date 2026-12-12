module

public import DiskCovering.N26.Lower.Residual.StarEarData

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.EarArc
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (blend length length_nonneg length_sq)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.RepeatArc
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def Price.factor (r : Price) (m : Bool) : ℝ := if m then 1-(r.mix:ℝ) else 1
def fraction (m near : Bool) : ℝ := if m then (if near then 3/2 else 1/2) else 1
def reserve (m near : Bool) (s : ℝ) : ℝ := if m && near then Real.arcsin (1/s) else 0

theorem Price.slot_bound (r : Price) {z : Fin D.m} (hz : deepSites D.center={z})
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ))
    (all : ∀ a : Association,a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ) → ∀m : Bool,(a.near=false → m=true) →
      r.cost m a≤(r.cap m a.near:ℝ)) (j : Fin C.cycle.length) (d m : Bool)
    (required : nearFlag C z (shellSlot C j d)=false → m=true) :
    let k := shellSlot C j d
    let near := nearFlag C z k
    r.factor m*angle (witness C j) (site C k)+(r.mix:ℝ)*reserve m near (shellRadius C k)+r.charge C z k+
      fraction m near*r.owner (ownerRadius (D:=D) (ownerLabel C j))≤(r.cap m near:ℝ) := by
  let k := shellSlot C j d
  let a := originalAssociation C hz j d
  have localBound := all a hx m required
  change r.factor m*angle (witness C j) (site C k)+(r.mix:ℝ)*reserve m (nearFlag C z k) (shellRadius C k)+
    r.charge C z k+fraction m (nearFlag C z k)*r.owner (ownerRadius (D:=D) (ownerLabel C j))≤
    (r.cap m (nearFlag C z k):ℝ)
  have mass : r.star a=r.mass (D:=D) z (C.cycle.vertex k) := by
    change (if nearFlag C z k then _ else _)=_
    simp only [Six.Row.mass,nearFlag,decide_eq_true_eq]
    split_ifs
    · rw [←length_sq (scaledSite D.center z)]
      rfl
    · rfl
  unfold Price.cost at localBound
  rw [mass] at localBound
  change (if m then (1-(r.mix:ℝ))*angle (witness C j) (site C k)+r.phi (shellRadius C k)+
      (r.μ:ℝ)*r.mass (D:=D) z (C.cycle.vertex k)+(if nearFlag C z k then
        3/2*r.owner (ownerRadius (D:=D) (ownerLabel C j))+(r.mix:ℝ)*Real.arcsin (1/shellRadius C k)
        else 1/2*r.owner (ownerRadius (D:=D) (ownerLabel C j))) else
      angle (witness C j) (site C k)+r.phi (shellRadius C k)+(r.μ:ℝ)*r.mass (D:=D) z (C.cycle.vertex k)+
        r.owner (ownerRadius (D:=D) (ownerLabel C j)))≤(r.cap m (nearFlag C z k):ℝ) at localBound
  cases m <;> cases nt : nearFlag C z k <;>
    simp only [Price.factor,reserve,fraction,Six.Row.charge,nt,Bool.false_eq_true,ite_false,ite_true,
      Bool.true_and,Bool.false_and,mul_zero,add_zero,one_mul] at localBound ⊢ <;> linarith only [localBound]

private theorem indicators {n : ℕ} {p i : Fin n} (di : p≠i) (u v : ℝ) :
    (∑ j : Fin n,if j=p then u else if j=i then v else 0)=u+v := by
  have eq (j : Fin n) : (if j=p then u else if j=i then v else 0)=
      (if j=p then u else 0)+(if j=i then v else 0) := by
    by_cases h : j=p <;> simp_all
  simp_rw [eq]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem excludes {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex) (eight : C.cycle.length=8)
    (hb : D.B=17) (distinct : (used (ownerLabel C)).card=8)
    (i : Fin C.cycle.length) (T : Chart C i) (mask : ∀ j,nearFlag C z j=decide (j≠i)) : False := by
  let R := finRotate C.cycle.length
  let p := R.symm i
  have back : R p=i := R.apply_symm_apply i
  have ne : p≠i ∧ R i≠i := by
    have f {n : ℕ} (h : n=8) : ∀ j : Fin n,(finRotate n).symm j≠j ∧ finRotate n j≠j := by subst n; decide +kernel
    exact f eight i
  let mark := fun j => decide (j=p ∨ j=i)
  let O := ownerLabel C
  have hX : length (scaledSite D.center z)≤(E:ℝ) := (deep_radius D le_rfl hz).trans (by norm_num [E,workingUpper])
  obtain ⟨row,hx⟩ := Data.slice (length_nonneg _) hX
  let r := Data.row row
  obtain ⟨good,gap,unused,prices⟩ := r.bounds (Data.accept row)
  let pc := fun o : Fin D.B => r.owner (ownerRadius (D:=D) o)
  let half := fun j => Real.arcsin (1/shellRadius C j)
  let charge := fun j => if j=p then half p else if j=i then half (R i) else 0
  have labels (j : Fin C.cycle.length) : O j=ownerLabel C j := rfl
  have nearP : nearFlag C z p=true := by simp [mask,ne.1]
  have nearI : nearFlag C z i=false := by simp [mask]
  have nearR : nearFlag C z (R i)=true := by simp [mask,ne.2]
  have next_ne (j : Fin C.cycle.length) (out : j≠p) : R j≠i := fun eq => out (R.injective (eq.trans back.symm))
  have forced (j : Fin C.cycle.length) (d : Bool) : nearFlag C z (shellSlot C j d)=false → mark j=true := by
    intro bad
    have eq : shellSlot C j d=i := by simpa [mask] using bad
    apply decide_eq_true
    cases d with
    | false => exact Or.inr eq
    | true => exact Or.inl (R.injective (eq.trans back.symm))
  have per (j : Fin C.cycle.length) :
      r.factor (mark j)*endpointTotal C j+(r.mix:ℝ)*charge j+(r.charge C z j+r.charge C z (R j))+
        2*pc (O j)≤2*(r.near:ℝ)+(if j=p then (r.shoulder:ℝ)+(r.far:ℝ)-2*(r.near:ℝ)
          else if j=i then (r.shoulder:ℝ)+(r.far:ℝ)-2*(r.near:ℝ) else 0) := by
    have l := r.slot_bound C hz hx prices j false (mark j) (forced j false)
    have h := r.slot_bound C hz hx prices j true (mark j) (forced j true)
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l h
    change _≤(r.cap (mark j) (nearFlag C z (R j)):ℝ) at h
    dsimp only [endpointTotal,pc,O]
    by_cases jp : j=p
    · subst j
      have a : mark p=true := by simp [mark]
      simp only [show finRotate C.cycle.length p=i from back,back,ne.1,a,nearP,nearI,Price.factor,
        reserve,fraction,Price.cap,charge,half,ite_eq_left rfl,ite_false,ite_true,Bool.true_and,Bool.false_eq_true,
        mul_zero,add_zero] at l h ⊢
      linarith only [l,h]
    · by_cases ji : j=i
      · subst j
        have a : mark i=true := by simp [mark]
        have nr : nearFlag C z (finRotate _ i)=true := nearR
        simp only [a,nearI,nearR,nr,ne.1.symm,Price.factor,reserve,fraction,Price.cap,charge,half,
          ite_false,ite_true,Bool.true_and,Bool.false_eq_true,mul_zero,add_zero] at l h ⊢
        linarith only [l,h]
      · have a : mark j=false := by simp [mark,jp,ji]
        have no : nearFlag C z j=true := by simp [mask,ji]
        have nr : nearFlag C z (R j)=true := (mask (R j)).trans (decide_eq_true (next_ne j jp))
        have rot : nearFlag C z (finRotate C.cycle.length j)=true := nr
        simp only [a,no,nr,rot,jp,ji,Price.factor,reserve,fraction,Price.cap,
          charge,half,ite_false,ite_true,Bool.false_and,Bool.false_eq_true,mul_zero,add_zero,one_mul] at l h ⊢
        linarith only [l,h]
  have mult (o : Fin D.B) (ho : o∈used O) : multiplicity O o=1 := by
    have rest : ((used O).erase o).card≤∑ a∈(used O).erase o,multiplicity O a := by
      calc
        _ = ∑ _a∈(used O).erase o,(1:ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun a ha => mult_pos O (Finset.mem_of_mem_erase ha))
    have eq := Finset.sum_erase_add (s:=used O) (multiplicity O) ho
    rw [summed_mult,Fintype.card_fin] at eq
    rw [Finset.card_erase_of_mem ho] at rest
    have c : (used O).card=8 := distinct
    have pos := mult_pos O ho
    omega
  have own : (∑ i,pc (O i))=∑ o∈used O,pc o := by
    rw [group O]
    exact Finset.sum_congr rfl (fun o ho => by rw [mult o ho,one_nsmul])
  have blend : 2*Real.pi≤(r.mix:ℝ)*(∑ j,charge j)+(∑ j,r.factor (mark j)*endpointTotal C j) := by
    have ep := mul_le_mul_of_nonneg_left (endpoint_winding C) (sub_nonneg.mpr (by exact_mod_cast good.2.2) :
      0≤1-(r.mix:ℝ))
    have mesh := T.winding ne.1
    have pCap := T.cap p T.left
    have nCap := T.cap (R i) T.right
    have cert : 2*Real.pi≤half p+half (R i)+∑ j,if j=p ∨ j=i then 0 else endpointTotal C j :=
      mesh.trans (add_le_add (add_le_add pCap nCap) (le_refl _))
    have ear := mul_le_mul_of_nonneg_left cert (show (0:ℝ)≤r.mix by exact_mod_cast good.2.1)
    have fee : (∑ j,charge j)=half p+half (R i) := indicators ne.1 _ _
    have split (j : Fin C.cycle.length) : r.factor (mark j)*endpointTotal C j=
        (r.mix:ℝ)*(if j=p ∨ j=i then 0 else endpointTotal C j)+(1-(r.mix:ℝ))*endpointTotal C j := by
      by_cases h : j=p ∨ j=i
      · simp [mark,Price.factor,h]
      · simp [mark,Price.factor,h]
        ring
    simp_rw [split]
    rw [fee,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    change _≤(1-(r.mix:ℝ))*∑ j,endpointTotal C j at ep
    linarith only [ear,ep]
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,own,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,eight,nsmul_eq_mul,indicators ne.1] at sums
  have total := all_lower C r.toRow good.1 hz shell near hx
  have un : (∑ o∈Finset.univ \ used O,pc o)≤9*(r.unused:ℝ) := by
    calc
      _≤∑ _o∈Finset.univ \ used O,(r.unused:ℝ) :=
        Finset.sum_le_sum (fun o _ => unused _ (original_owner_range (D:=D) o))
      _=_ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),O,distinct,hb]
  have os := Finset.sum_sdiff (f:=pc) (Finset.subset_univ (used O))
  change _≤(∑ o,pc o)+_ at total
  have rpos : (0:ℝ)≤∑ j,(r.w j:ℝ) := Finset.sum_nonneg (fun j _ => by exact_mod_cast good.1.2.2.2.2.2.2.1 j)
  have pp : (0:ℝ)≤r.p := by exact_mod_cast good.1.2.2.2.2.1
  have mp : (0:ℝ)≤r.μ := by exact_mod_cast good.1.2.2.2.2.2.1
  have pos : 0≤(r.total:ℝ) := by unfold Six.Row.total; push_cast; linarith only [rpos,pp,mp]
  have raw : 6*(r.near:ℝ)+(r.shoulder:ℝ)+(r.far:ℝ)+9*(r.unused:ℝ)<(Six.Row.piLo:ℝ)*(r.total:ℝ) := by exact_mod_cast gap
  have final := raw.trans_le (mul_le_mul_of_nonneg_right
    (show (Six.Row.piLo:ℝ)≤Real.pi by norm_num [Six.Row.piLo]; linarith only [Real.pi_gt_d20]) pos)
  unfold Six.Row.total at final
  push_cast at final
  let budget := 6*(r.near:ℝ)+(r.shoulder:ℝ)+(r.far:ℝ)
  have paid : Real.pi+(∑ j,r.charge C z j)+(∑ o∈used O,pc o)≤budget := by
    norm_num at sums
    dsimp only [budget]
    linarith only [blend,sums]
  have lower :
      Real.pi*(1+(r.p:ℝ)+(r.μ:ℝ)+∑ j,(r.w j:ℝ)) ≤
        Real.pi+(∑ j,r.charge C z j)+(∑ o∈used O,pc o)+(∑ o∈Finset.univ \ used O,pc o) := by
    calc
      _ = Real.pi+Real.pi*((r.p:ℝ)+(r.μ:ℝ)+∑ j,(r.w j:ℝ)) := by ring
      _ ≤ Real.pi+((∑ o,pc o)+(∑ j,r.charge C z j)) := add_le_add (le_refl _) total
      _ = _ := by rw [←os]; ring
  have bounded := add_le_add paid un
  change budget+9*(r.unused:ℝ)<_ at final
  exact lt_irrefl _ (final.trans_le (lower.trans bounded))

end
end DiskCovering.N26.Lower.Residual.Star.EarArc
