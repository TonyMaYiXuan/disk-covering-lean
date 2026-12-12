module

public import DiskCovering.N30.Lower.Classification.B16Profile.ShellPrice
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Seventeen
public import DiskCovering.N30.Lower.Classification.ShortCapsLeafParent
meta import DiskCovering.N30.Lower.Classification.B16Profile.ShellPrice
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Seventeen
meta import DiskCovering.N30.Lower.Classification.ShortCapsLeafParent

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps
open scoped BigOperators Classical
noncomputable section

def tariff (selected : Bool) : Switch.SeventeenProfile.Tariff :=
  ⟨9.3,if selected then 2.374 else 1.826,if selected then 0.638 else 0⟩

private theorem accepted (s : Bool) :
    Switch.SeventeenProfile.check (t:=tariff s) 22 true ⟨0,2048,0,2048⟩=true := by
  cases s <;> native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev receives := B16Profile.SixteenProfile.Shell.receives D

abbrev otherFaces := B16Profile.SixteenProfile.Shell.otherFaces D

private theorem local_outer (hU : D.rho<upperRadius) (Y : Finset (Fin D.m)) (sub : Y⊆Q D)
    (i : Fin D.B) (hi : face D i∈layer D (Q D) 1) :
    area (face D i) upperRadius+sector D Y (face D i)*0.638+
      9.3*edgeTurn D i≤edgeCross D i/(2*upperRadius^2)+
        (if receives D Y (face D i) then 2.374 else 1.826) := by
  let f:=face D i
  have H:=(Finset.mem_filter.mp hi).2
  obtain ⟨a,b,ne⟩:=boundary_labels D i
  have chord:=chord_of_pair D H ne a b (out D _) (out D _) upperRadius
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  let W:= (Switch.SeventeenProfile.physical D i hU).some
  have bill (s : Bool) := Switch.SeventeenProfile.affine_of_check (tariff s)
    (by cases s <;> norm_num [tariff]) (by cases s <;> norm_num [tariff]) (accepted s) W
  by_cases h : receives D Y f
  · obtain ⟨z,hz⟩:=show (f.val∩Y).Nonempty from h
    have tq : f.val∩Y ⊆ f.val∩Q D:=Finset.inter_subset_inter_left sub
    have eq : f.val∩Y=f.val∩Q D := Finset.eq_of_subset_of_card_le tq (by
      rw [H]; exact Finset.card_pos.mpr ⟨z,hz⟩)
    have sect : sector D Y f=sector D (Q D) f:=by rw [sector_on D Y,sector_on D (Q D),eq]
    have faceBill:=one_face D (0.638) U hU.le hi
    rw [chord] at faceBill
    have paid : 9.3*edgeTurn D i-2.374≤edgeCross D i/(2*upperRadius^2)-chordCapacity (0.638) (Switch.SeventeenProfile.chord D i) := by
      convert bill true using 1 <;> norm_num [tariff,edgeTurn,edgeCross,Switch.SeventeenProfile.chord]
    change area f upperRadius+(0.638)*sector D (Q D) f≤chordCapacity (0.638) (Switch.SeventeenProfile.chord D i) at faceBill
    change area f upperRadius+sector D Y f*0.638+_≤_+(if receives D Y f then _ else _)
    rw [ite_eq_left h,sect]; linarith only [paid,faceBill]
  · have empty : f.val∩Y=∅:=Finset.not_nonempty_iff_eq_empty.mp h
    have sect : sector D Y f=0:=by rw [sector_on,empty,Finset.sum_empty]
    have faceBill:=one_face D 0 U hU.le hi
    rw [chord,zero_mul,add_zero] at faceBill
    have paid : 9.3*edgeTurn D i-1.826≤edgeCross D i/(2*upperRadius^2)-chordCapacity 0 (Switch.SeventeenProfile.chord D i) := by
      convert bill false using 1 <;> norm_num [tariff,edgeTurn,edgeCross,Switch.SeventeenProfile.chord]
    change area f upperRadius≤chordCapacity 0 (Switch.SeventeenProfile.chord D i) at faceBill
    change area f upperRadius+sector D Y f*0.638+_≤_+(if receives D Y f then _ else _)
    rw [ite_eq_right h,sect]; linarith only [paid,faceBill]

private theorem ear_support {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x+(0.638:ℝ)*x≤2.052 := by
  have h:=check_sound (k:=0.638) (cap:=2.052) 18 (a:=0) (b:=3.142) (x:=x) (by native_decide)
    (by norm_num; exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d6]⟩)
  norm_num at h ⊢
  exact h

private theorem local_inside (hU : D.rho<upperRadius) (Y : Finset (Fin D.m)) (f : D.Face)
    (unique : ∀ x∈f.val∩Y,∀ y∈f.val∩Y,x=y) :
    area f upperRadius+sector D Y f*0.638≤1.29904+(if receives D Y f then 0.75296 else 0) := by
  have pr:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have scale : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
    (by positivity) (by have hh:=pow_le_pow_left₀ D.radius_nonneg hU.le 2; linarith only [hh])
  rw [sector_on]
  by_cases h : receives D Y f
  · obtain ⟨z,hz⟩:=show (f.val∩Y).Nonempty from h
    have e : f.val∩Y={z}:=by
      ext y; simp only [Finset.mem_singleton]; exact ⟨fun hm=>unique y hm z hz,fun eq=>eq.symm ▸ hz⟩
    rw [e,Finset.sum_singleton,ite_eq_left h]
    have mem:=(Finset.mem_inter.mp hz).1
    linarith only [scale,face_bound D.normalizedCover pr f mem,ear_support (angle_domain mem)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,ite_eq_right h]
    have t:=DiskCovering.N30.Lower.B16.TwoFiveStars.tax_nonneg D.normalizedCover pr f
    have s : Real.sqrt 3≤1.732052:=by
      nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    unfold DiskCovering.N30.Lower.B16.TwoFiveStars.tax DiskCovering.N30.Lower.B16.TwoFiveStars.maximumArea at t
    linarith only [scale,t,s]

theorem singles_of_no_ear_span (span : MixedSpan D) (none : ears D=0) :
    Finset.univ.image (face D)=layer D (Q D) 1 := by
  ext f
  constructor
  · intro H
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp H
    let v:=face D i
    obtain ⟨a,b,ab⟩:=boundary_labels D i
    have pair : ({O D i,O D (N D i)}:Finset _)⊆v.val\Q D:=by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_sdiff.mpr ⟨a,out D i⟩,Finset.mem_sdiff.mpr ⟨b,out D _⟩⟩
    have le:=Finset.card_le_card pair
    rw [Finset.card_pair ab] at le
    have pos : (v.val∩Q D).card≠0:=by
      intro zero
      have mem : v∈layer D (Q D) 0:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩
      rw [show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp none] at mem
      exact Finset.notMem_empty _ mem
    have ct:=Finset.card_sdiff_add_card_inter v.val (Q D)
    have cf:=v.card
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (v.val∩Q D).card=1; omega⟩
  · intro H
    obtain ⟨i,hi|h⟩:=bundle D span H
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    · exact (((boundary_labels D i).2.2) (congrArg (O D) ((DiskCovering.N30.Lower.Classification.ThreeEdge.no_ears_injective D none) h.same).symm)).elim

theorem singles_of_no_ear (hn : D.m≤30) (hb : D.B=17) (none : ears D=0) (hU : D.rho<upperRadius) :
    Finset.univ.image (face D)=layer D (Q D) 1 :=
  singles_of_no_ear_span D (mixed_span_seventeen D hb (by omega) hU) none

theorem singles_of_empty (hn : D.m=29) (hb : D.B=17) (none : ears D=0) (hU : D.rho<upperRadius) :
    Finset.univ.image (face D)=layer D (Q D) 1 := singles_of_no_ear D (by omega) hb none hU

/-- Two nonadjacent actual interior sites cannot together receive at most four outer-edge faces
and at most six other faces when the seventeen-owner 29-site annulus has no pure owner face. -/
theorem pair (hn : D.m=29) (hb : D.B=17) (none : ears D=0) (hU : D.rho<upperRadius)
    (Y : Finset (Fin D.m)) (sub : Y⊆Q D) (two : Y.card=2)
    (ind : ∀ f : D.Face,∀ x∈f.val∩Y,∀ y∈f.val∩Y,x=y) :
    5≤(Finset.univ.filter (fun i : Fin D.B=>receives D Y (face D i))).card ∨
    7≤((otherFaces D).filter (receives D Y)).card := by
  let T:=Finset.univ.filter fun i : Fin D.B=>receives D Y (face D i)
  let F:=otherFaces D
  let cost:=fun f : D.Face=>area f upperRadius+sector D Y f*0.638
  let L:=layer D (Q D) 1
  by_contra! bad
  have t : (T.card:ℝ)≤4:=by exact_mod_cast (show T.card≤4 by dsimp only [T]; omega)
  have u : ((F.filter (receives D Y)).card:ℝ)≤6:=by
    exact_mod_cast (show (F.filter (receives D Y)).card≤6 by dsimp only [F]; omega)
  have map:=singles_of_empty D hn hb none hU
  have injection:=DiskCovering.N30.Lower.Classification.ThreeEdge.no_ears_injective D none
  have countL : L.card=17:=by
    dsimp only [L]; rw [←map,Finset.card_image_of_injective _ injection,Finset.card_univ,Fintype.card_fin,hb]
  have countF : F.card=22:=by
    have C:=(diagram_faces D).2
    have A:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ,show Fintype.card D.Face=D.faces.card from Fintype.card_coe _] at A
    change F.card+L.card=D.faces.card at A
    omega
  have U (i : Fin D.B) : face D i∈L:=by dsimp only [L]; rw [←map]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have outside:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>local_outer D hU Y sub i (U i))
  have bound (i : Fin D.B) : (if receives D Y (face D i) then (2.374:ℝ) else 1.826)=
      1.826+(if receives D Y (face D i) then 0.548 else 0):=by split_ifs <;> norm_num
  have calcOut : (∑ i,cost (face D i))+9.3*(2*Real.pi) ≤
      DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+17*1.826+(T.card:ℝ)*0.548 := by
    have LHS : (∑ i,(cost (face D i)+9.3*edgeTurn D i))=(∑ i,cost (face D i))+9.3*(2*Real.pi):=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,full_turns D]
    have off : (∑ i : Fin D.B,(if receives D Y (face D i) then (2.374:ℝ) else 1.826))=
        17*1.826+(T.card:ℝ)*0.548:=by
      simp_rw [bound]
      simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,Fintype.card_fin,hb,Nat.cast_ofNat,T]
    have RHS : (∑ i,(edgeCross D i/(2*upperRadius^2)+(if receives D Y (face D i) then (2.374:ℝ) else 1.826)))=
        DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+17*1.826+(T.card:ℝ)*0.548 := by
      rw [Finset.sum_add_distrib,←Finset.sum_div,off,add_assoc,show (∑ i,edgeCross D i)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D from rfl]
    change (∑ i,(cost (face D i)+9.3*edgeTurn D i))≤_ at outside
    exact LHS ▸ RHS ▸ outside
  have inside:=Finset.sum_le_sum (s:=F) (fun f _=>local_inside D hU Y f (ind f))
  change (∑ f∈F,cost f)≤_ at inside
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,countF,Nat.cast_ofNat] at inside
  have total' : (∑ f∈F,cost f)+(∑ i,cost (face D i))=∑ f:D.Face,cost f := by
    have eq : (∑ f∈L,cost f)=∑ i,cost (face D i):=by
      dsimp only [L]; rw [←map,Finset.sum_image injection.injOn]
    rw [←eq]
    exact Finset.sum_sdiff (Finset.subset_univ L)
  have sec : (∑ f:D.Face,sector D Y f)=(Y.card:ℝ)*(2*Real.pi):=by
    unfold sector
    rw [Finset.sum_comm]
    have a (z : Fin D.m) (hz : z∈Y) : (∑ f:D.Face,angleAt z f)=2*Real.pi :=
      all_angles D.normalizedCover (mem_interiorSites.mp (sub hz)) (Finset.subset_univ _)
    rw [Finset.sum_congr rfl a,Finset.sum_const,nsmul_eq_mul]
  have tc : (∑ f:D.Face,cost f)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+2.552*Real.pi := by
    simp only [cost,Finset.sum_add_distrib,←Finset.sum_mul,Outer.SeventeenProfile.total,sec,two,Nat.cast_ofNat]
    ring
  rw [tc] at total'
  linarith only [t,u,total',calcOut,inside,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice
