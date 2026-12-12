module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderPopulation
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderPopulation

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_sq sqNorm vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open Geometry.Basic.OrthogonalPhase Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at target_sum_at)
open scoped BigOperators Classical
def normFloor (m shown:Nat) (u:Fin 3):ℚ:=
  ((shown:ℚ)-(m:ℚ))*(q-1)^2+
  (3141592/1000000-(17-(m:ℚ))*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.alpha-(m:ℚ)*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.c (u.val+8))/Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p (u.val+8)

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv}

theorem squared (W:Drawn C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (E:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.EarOffset (origins D hb) C.frame C.cumulative) (J:Finset Slot10)
    (coversAll:J.image (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose)=Finset.univ.image (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose)) (u:Fin 3) :
    (normFloor (population C) J.card u:ℝ)≤∑ j∈J,sqNorm (W.V (ownerNode j)):=by
  let owner:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose
  let B:=Finset.univ.image owner
  let O:=positiveOwners d
  let rad:=fun v=>radialAt B18.Classification.Eighteen.Chord.q d v
  let foot:=fun v=>footprintAt B18.Classification.Eighteen.Chord.q d v
  let base:=((B18.Classification.Eighteen.Chord.q:ℝ)-1)^2
  have mem (j:Slot10):owner j∈O:=by
    unfold owner Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner O
    rw [owner_at_pose,←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub:B⊆O:=by rintro v h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact mem j
  have qr:(B18.Classification.Eighteen.Chord.q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q])).trans (by norm_num [B18.Classification.Eighteen.Chord.q,Root.cap])
  have radii (v) (m:v∈O): (B18.Classification.Eighteen.Chord.q:ℝ)-1≤rad v ∧ rad v≤(B18.Classification.Eighteen.Chord.q:ℝ):=owner_domain_at (by norm_num [B18.Classification.Eighteen.Chord.q]) M qr m
  have band (v) (m:v∈O):=Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.local_cap (radii v m).1 (radii v m).2
  have pop:population C=B.card:=counted C E
  have remain:((O\B).card:ℝ)=17-(B.card:ℝ):=by
    have eq:=Finset.card_sdiff_add_card_eq_card sub
    change (O\B).card+B.card=(positiveOwners d).card at eq
    rw [hb] at eq;apply eq_sub_of_add_eq;exact_mod_cast eq
  have un:=Finset.sum_le_sum (s:=O\B) (fun v hv=>(band _ (Finset.mem_sdiff.mp hv).1).1)
  change (∑ v∈O\B,foot v)≤∑ _v∈O\B,(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.alpha:ℝ) at un
  rw [Finset.sum_const,nsmul_eq_mul,remain] at un
  have used:=Finset.sum_le_sum (s:=B) (fun v h=>(band _ (sub h)).2 u)
  change (∑ v∈B,foot v)≤∑ v∈B,((Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.c (u.val+8):ℝ)+(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p (u.val+8):ℝ)*(rad v)^2) at used
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at used
  have coverEq : J.image owner = B := coversAll
  have dup : (∑ v∈B,((rad v)^2-base))≤∑ j∈J,((rad (owner j))^2-base):=by
    rw [←coverEq]
    apply Finset.sum_image_le_of_nonneg
    intro v hv
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num [B18.Classification.Eighteen.Chord.q]) (radii v (sub (coverEq ▸ hv))).1 2)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const] at dup
  simp only [nsmul_eq_mul] at dup
  have total:=Finset.sum_sdiff (f:=foot) sub
  have need:Real.pi≤∑ v∈O,foot v:=target_sum_at (R:=B18.Classification.Eighteen.Chord.q) (by norm_num [B18.Classification.Eighteen.Chord.q]) M qr
  have identity (j:Slot10):sqNorm (W.V (ownerNode j))=(rad (owner j))^2:=by
    rw [W.raw _ (lt_trans (node_index.1 j).1 (by decide)),(original_sites C).1,←length_sq,reflected_length]
    have qeq : B17Unit22.DeepCircle.Q = (B18.Classification.Eighteen.Chord.q : ℝ) := by
      norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
    rw [B17Unit22.SecondFrontier.rho,qeq]
    change (length (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d (owner j))))^2=_
    rw [length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])];rfl
  simp_rw [identity]
  have pr : 0<(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p (u.val+8):ℝ):=by fin_cases u <;> norm_num [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p]
  rw [normFloor,pop];push_cast
  have extra:=mul_le_mul_of_nonneg_right dup pr.le
  dsimp only [base] at extra
  have price : (3141592/1000000-(17-(B.card:ℝ))*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.alpha:ℝ)-
        B.card*(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.c (u.val+8):ℝ))/(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p (u.val+8):ℝ) ≤
      (∑ j∈J,(rad (owner j))^2)-((J.card:ℝ)-(B.card:ℝ))*((q:ℝ)-1)^2:=by
    apply (div_le_iff₀ pr).mpr
    nlinarith only [extra,need,total,un,used,Real.pi_gt_d6]
  linarith only [price]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv}

def theoretical (m:Nat) (phase:ℝ) := 2*((q:ℝ)-1)^2*
    ((10-(m:ℝ))*penalty phase 0+(singleCount m:ℝ)*penalty phase (ownerStepCap:ℝ)+
     ((m:ℝ)-(singleCount m:ℝ))*penalty phase (mean m:ℝ))

theorem counts : ∀ m:Fin 11,7≤m.val →
    0≤ownerStepCap ∧ ownerStepCap≤mean m.val ∧ mean m.val≤ownerCap ∧ ownerCap≤1/4 ∧
      (singleCount m.val:ℚ)*ownerStepCap+((m.val:ℚ)-(singleCount m.val:ℚ))*mean m.val=1:=by native_decide

private theorem zones (P L:Finset Slot10) (sub:L⊆P) (a b:ℝ) (f:ℝ→ℝ) :
    (∑ j:Slot10,f (if j∈L then a else if j∈P then b else 0))=
    (10-(P.card:ℝ))*f 0+L.card*f a+((P.card:ℝ)-(L.card:ℝ))*f b:=by
  have id (j:Slot10):f (if j∈L then a else if j∈P then b else 0)=
      f 0+(if j∈P then f b-f 0 else 0)+(if j∈L then f a-f b else 0):=by
    by_cases h:j∈L
    · simp [h,sub h]
    · by_cases g:j∈P <;> simp [h,g]
  have indicator (s:Finset Slot10) (z:ℝ):(∑j:Slot10,if j∈s then z else 0)=(s.card:ℝ)*z:=by
    rw [←Finset.sum_filter];simp [nsmul_eq_mul]
  simp_rw [id,Finset.sum_add_distrib,indicator]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring

theorem variance (W:Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels Q)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (hn:n=29) (full:Q=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (phase:ℝ) (range:0≤phase ∧ phase≤(ownerCap:ℝ)):
    theoretical (population C) phase≤variation (owners W) phase:=by
  let k:=population C
  have pop:=sizes C M A E hn full coarse cap
  obtain ⟨L,sub,size,ones⟩:=select C E
  let c:ℝ:=ownerStepCap;let mu:ℝ:=mean k
  have h:=counts (⟨k,by omega⟩:Fin 11) pop.1
  have A0:0≤c:=by
    simpa only [Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h.1
  have Am:c≤mu:=(Rat.cast_le (K:=ℝ)).mpr h.2.1
  have AH:mu≤(ownerCap:ℝ):=(Rat.cast_le (K:=ℝ)).mpr h.2.2.1
  have small : (ownerCap:ℝ)≤1/4:=by norm_num [ownerCap]
  have mass:(singleCount k:ℝ)*c+((k:ℝ)-(singleCount k:ℝ))*mu=1:=by
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x:ℝ)) h.2.2.2.2
  let base:=fun j:Slot10=>if j∈L then c else if j∈live C then mu else 0
  let price:=slopeAt phase mu
  have inside (v:ℝ) (l:0≤v) (r:v≤(ownerCap:ℝ)):|v-phase|≤1/4:=by
    apply abs_le.mpr;constructor <;> linarith only [l,r,range.1,range.2,small]
  have valid (j):|base j-phase|≤1/4:=by
    dsimp only [base];split_ifs <;> apply inside <;> linarith only [A0,Am,AH,range.1,range.2]
  have monotone:slopeAt phase c≤price:=by
    dsimp only [price,slopeAt]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have cI:=abs_le.mp (inside c A0 (Am.trans AH));have mI:=abs_le.mp (inside mu (A0.trans Am) AH)
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith only [mul_le_mul_of_nonneg_left cI.1 Real.pi_pos.le]
    · nlinarith only [mul_le_mul_of_nonneg_left mI.2 Real.pi_pos.le]
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right Am _) (by positivity)
  have deviations (j):0≤(slopeAt phase (base j)-price)*(ownerGap W j-base j):=by
    by_cases x:j∈L
    · rw [show base j=c from ite_eq_left x]
      have limit:=width_cap W M coarse cap E short j
      change ownerGap W j≤(advances C j:ℝ)*c at limit
      rw [ones j x,Nat.cast_one,one_mul] at limit
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr monotone) (sub_nonpos.mpr limit)
    by_cases p:j∈live C
    · simp [base,x,p,price]
    · have zero:advances C j=0:=by simpa [live] using p
      have limit:=width_cap W M coarse cap E short j
      change ownerGap W j≤(advances C j:ℝ)*c at limit
      rw [zero,Nat.cast_zero,zero_mul] at limit
      have eq:=le_antisymm limit ((edge_bill W M coarse cap E short).1 j).1
      simp [base,x,p,eq]
  have src:=aggregate W M coarse cap E short phase price base valid range deviations
  have costs:=zones (live C) L sub c mu (fun z=>penalty phase z)
  have mass':=zones (live C) L sub c mu id
  change (∑ j,base j)=(10-(k:ℝ))*0+(L.card:ℝ)*c+((k:ℝ)-(L.card:ℝ))*mu at mass'
  rw [size] at mass' costs
  have sum:(∑ j,base j)=1:=by linarith only [mass',mass]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sum,mul_one] at src
  change (∑ j,penalty phase (base j))=_ at costs
  change (∑ j,penalty phase (base j)) =
    (10-(k:ℝ))*penalty phase 0+(singleCount k:ℝ)*penalty phase c+
      ((k:ℝ)-(singleCount k:ℝ))*penalty phase mu at costs
  rw [costs] at src
  rw [add_sub_cancel] at src
  exact src

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
