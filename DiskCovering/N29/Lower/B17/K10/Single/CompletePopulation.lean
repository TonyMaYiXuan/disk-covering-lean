module

public import DiskCovering.N29.Lower.B17.K10.Single.CompleteContacts
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderInvoice
meta import DiskCovering.N29.Lower.B17.K10.Single.CompleteContacts
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderInvoice
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg sqNorm)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem signed_error {x y e R:ℝ} (hx:|x|≤e) (hy:|y|≤R) : x*y≤e*R:=by
  calc
    x*y≤|x*y|:=le_abs_self _
    _=|x| * |y|:=abs_mul _ _
    _≤e*R:=mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem variation_charge (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3) (i:Fin 5):
    let p:=rotationPrices.get i
    eval W.V (negVariation i)≤(error i:ℝ)-DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments.variation (owners W) p.phase:=by
  let p:=rotationPrices.get i;let a:=2*Real.pi*(p.phase:ℝ);let top:ℝ:=441631/100000
  obtain ⟨ct,st,_,_⟩:=rotation_valid i
  have ec:|(p.cosine:ℝ)-Real.cos a|≤(p.ce:ℝ):=by
    have x:=DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound ct
    change ((p.cosine-p.ce:ℚ):ℝ)≤Real.cos _ ∧ Real.cos _≤((p.cosine+p.ce:ℚ):ℝ) at x
    push_cast at x
    have id:Real.pi*(2*(p.phase:ℝ))=a:=by dsimp [a];ring
    rw [id] at x;exact abs_le.mpr ⟨by linarith only [x.2],by linarith only [x.1]⟩
  have es:|(p.sine:ℝ)-Real.sin a|≤(p.se:ℝ):=by
    have x:=DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound st
    change ((p.sine-p.se:ℚ):ℝ)≤Real.sin _ ∧ Real.sin _≤((p.sine+p.se:ℚ):ℝ) at x
    push_cast at x
    have id:Real.pi*(2*(p.phase:ℝ))=a:=by dsimp [a];ring
    rw [id] at x;exact abs_le.mpr ⟨by linarith only [x.2],by linarith only [x.1]⟩
  have pos (j:Slot10) (f:ℝ) (bounded:|f|≤1):|length (owners W j)*length (owners W (j+1))*f|≤top^2:=by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _)),pow_two]
    exact (mul_le_mul_of_nonneg_left bounded (mul_nonneg (length_nonneg _) (length_nonneg _))).trans (by
      rw [mul_one];exact mul_le_mul (ar_radii W M coarse cap j).1.2 (ar_radii W M coarse cap (j+1)).1.2 (length_nonneg _) (by norm_num [top]))
  let item (j:Slot10):=let u:=owners W j;let v:=owners W (j+1);
    -sqNorm u-sqNorm v+2*(p.cosine:ℝ)*dot u v+2*(p.sine:ℝ)*cross u v
  let realItem (j:Slot10):=let u:=owners W j;let v:=owners W (j+1)
    sqNorm u+sqNorm v-2*(Real.cos a*dot u v+Real.sin a*cross u v)
  have each(j:Slot10):item j+realItem j≤2*top^2*((p.ce:ℝ)+(p.se:ℝ)):=by
    obtain ⟨realD,realC⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments.current W M coarse cap E short j
    have dabs:|dot (owners W j) (owners W (j+1))|≤top^2:=by
      rw [realD];exact pos j _ (Real.abs_cos_le_one _)
    have cabs:|cross (owners W j) (owners W (j+1))|≤top^2:=by
      rw [realC];exact pos j _ (Real.abs_sin_le_one _)
    have v:=signed_error ec dabs
    have z:=signed_error es cabs
    dsimp only [item,realItem];linarith only [v,z]
  have wallet:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [Finset.sum_add_distrib,Finset.sum_const] at wallet
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at wallet
  have flux:eval W.V (negVariation i)=∑ j:Slot10,item j:=by
    rw [negVariation,eval_list,←List.ofFn_eq_map,List.sum_ofFn]
    apply Finset.sum_congr rfl;intro j _
    simp [item,p,owners,eval_add,eval_times,re_value,im_value,norm_value]; ring
  rw [flux];change _≤(error i:ℝ)-∑ j:Slot10,realItem j
  dsimp only [error];push_cast;dsimp only [top,p] at wallet;linarith only [wallet]

theorem variation_nonneg (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3) (phase:ℝ) :
    0≤DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments.variation (owners W) phase:=by
  have fee:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments.spent W M coarse cap E short phase
  exact (mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _=>sub_nonneg.mpr (Real.cos_le_one _)))).trans fee

theorem shell_balance (W:Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29)
    (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (one:(origins D hb).card=1)
    (key:C.key=421) : (shellFloor:ℝ)≤eval W.V (rimTerms allShell):=by
  let rule:Rule:=⟨40,0,0,0,[],-shellFloor,false⟩
  have floor:=surface_price W M A hn full coarse cap one rule (by rw [key]; dsimp only [rule]; decide +kernel) (by decide)
  simp [rule,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Rule.holds,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Rule.terms,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Rule.cost,eval_times,key] at floor
  have test:DiskCovering.Energy.Schur.Exact.HermitianSchur.check (rimTerms allShell++times (-1) (allCore 421))=true:=by native_decide
  have comparison:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ test W.V
  rw [eval_add,eval_times] at comparison
  norm_num only [Rat.cast_neg,Rat.cast_one,neg_one_mul] at comparison
  linarith only [floor,comparison]

theorem weighted (W:Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S) (hn:n=29)
    (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (one:(origins D hb).card=1)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (key:C.key=421) (j:Fin 12) :
    let (a,b,c):=rays.get j
    eval W.V (times (-a) (rimTerms allShell)++times (-b) providerNorm++times c (negVariation 2))
      ≤(-(rayFloor j)+c*error 2:ℚ) :=by
  let a:=(rays.get j).1;let b:=(rays.get j).2.1;let c:=(rays.get j).2.2
  let t:=min b (2*c)
  have rationalFees : ∀ i : Fin 12,
      let (x,y,z) := rays.get i
      let u := min y (2*z)
      0≤x ∧ 0≤u ∧ 0≤y-u ∧ 0≤z-u/2 ∧ 0≤z := by decide +kernel
  obtain ⟨ha, ht, hb', hc', hc⟩ := rationalFees j
  have lift {x : ℚ} (h : 0 ≤ x) : 0 ≤ (x : ℝ) :=
    Rat.cast_nonneg.mpr h
  have fees:0≤(a:ℝ) ∧ 0≤(t:ℝ) ∧ 0≤((b-t:ℚ):ℝ) ∧ 0≤((c-t/2:ℚ):ℝ) ∧ 0≤(c:ℝ):=
    ⟨lift ha, lift ht, lift hb', lift hc', lift hc⟩
  have showN:eval W.V providerNorm=∑ i:Slot10,sqNorm (owners W i):=by
    rw [providerNorm,eval_list,←List.ofFn_eq_map,List.sum_ofFn];simp only [norm_value,owners]
  let V:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments.variation (owners W) (1/10)
  have N : (normalFloor:ℝ)≤∑ i:Slot10,sqNorm (owners W i) := by
    norm_num [normalFloor, owners]
    exact radial_moment W M A hn full coarse cap
  have J : (jointFloor:ℝ)≤(∑ i:Slot10,sqNorm (owners W i))+1/2*V := by
    norm_num [jointFloor]
    exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments.joint W M A E short hn full coarse cap
  have sph:=shell_balance W M A hn full coarse cap one key
  have var:=variation_charge W M coarse cap E short (2:Fin 5)
  have phase : ((rotationPrices.get (2 : Fin 5)).phase : ℝ) = 1/10 := by
    have eq : (rotationPrices.get (2 : Fin 5)).phase = (1/10 : ℚ) := by decide +kernel
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      congrArg (fun x : ℚ => (x : ℝ)) eq
  dsimp only at var
  rw [phase] at var
  change eval W.V (negVariation 2)≤(error 2:ℝ)-V at var
  have zero:=variation_nonneg W M coarse cap E short (1/10:ℝ)
  change 0≤V at zero
  have h0:=mul_le_mul_of_nonneg_left sph fees.1
  have h1:=mul_le_mul_of_nonneg_left J fees.2.1
  have h2:=mul_le_mul_of_nonneg_left N fees.2.2.1
  have h3:=mul_nonneg fees.2.2.2.1 zero
  have h4:=mul_le_mul_of_nonneg_left var fees.2.2.2.2
  change eval W.V (times (-a) (rimTerms allShell)++times (-b) providerNorm++times c (negVariation 2)) ≤ _
  rw [eval_add,eval_add,eval_times,eval_times,eval_times,showN]
  change _ ≤ ((-(a*shellFloor+(b-t)*normalFloor+t*jointFloor)+c*error 2:ℚ):ℝ)
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] at *
  linarith only [h0,h1,h2,h3,h4]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
