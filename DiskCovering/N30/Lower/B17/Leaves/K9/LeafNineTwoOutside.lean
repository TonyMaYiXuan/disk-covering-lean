module

public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar
meta import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTwoOutside
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps.LeafEar DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
private def demand (j : Fin D.B) := 1.584*edgeTurn D j-edgeCross D j

private theorem all : (∑j,demand D j)+(∑f,faceAmount D f)=1.584*(2*Real.pi) := by
  have flux:=full_flux D
  change (∑f,faceAmount D f)=_ at flux
  rw [flux];simp only [demand,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns]
  ring

private theorem standard (hu : D.rho<upperRadius) (j : Fin D.B) : demand D j≤0.3261 := by
  obtain ⟨a,b,c,h,eq⟩:=switch_angle_budget D hu j
  have t:=Classification.AngleSupport.affine_support valid.2.2 (by norm_num) (by norm_num) a b c h
  unfold demand edgeTurn;rw [show edgeCross D j=_ from eq];linarith only [t]

private theorem leaf {i : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k))
    (hb : D.B=17) (hk : k=2 ∨ k=3) (hu : D.rho<upperRadius) :
    (∑j∈steps D i k,demand D j)+(∑f∈capFaces D C,faceAmount D f)<((leafPrice k).loss:ℝ) := by
  have cap:=cap_area D (by omega) (by omega) C
  change (∑f∈capFaces D C,faceAmount D f)=_ at cap
  have accepted : (leafPrice k).accepted=true:=hk.elim (fun h=>h ▸ valid.1) (fun h=>h ▸ valid.2.1)
  have p:=Classification.ShortCaps.RodPrice.marked_rods D C hk hu (leafPrice k) accepted rfl
  change 1.584*DiskCovering.Geometry.Basic.SignedAngle.value _ _-((leafPrice k).loss:ℝ)<_ at p
  simp only [demand,Finset.sum_sub_distrib,←Finset.mul_sum,steps_turn D C (by omega) (by omega) hu,
    arc_cross_sum D (by omega : k≤D.B),cap]
  linarith only [p]

structure EarData {i : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k)) (e : D.Face) where
  j : Fin D.B
  f : D.Face
  bridge : Bridge D j (path D j 2)
  ear : Ear D f j
  first : face D j=e
  inner : f∈layer D (Q D) 1
  outside : f∈outsideFaces D C
  chord : VoronoiAdjacent D.center (O D j) (O D (path D j 2))

private theorem recipient {i : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k)) {e : D.Face}
    (he : e∈outsideFaces D C) (pure : IsOwnerFace D e) (span : MixedSpan D) : Nonempty (EarData D C e) := by
  obtain ⟨f,adj,mix⟩:=owner_touch_mixed D span ⟨C.middle,C.inside⟩ e pure
  have hf:=layer_of_link D pure adj mix
  obtain ⟨j,ordinary|ear⟩:=bundle D span hf
  · exact (single_no_ear D hf ordinary pure adj).elim
  have eq:=double_ear_unique D hf ear pure adj
  obtain ⟨z,zf,non⟩:=Finset.not_subset.mp mix
  have zne (v : Fin D.B) : z≠O D v:=fun h=>non (h ▸ D.boundary.owner_boundary _)
  have step : path D j 2=N D (N D j):=by rw [path_step D j 1,path_step D j 0]; rfl
  have a:=ear.endpoints.1
  have b : O D (path D j 2)∈f.val:=step ▸ ear.endpoints.2
  have chord:=original_pair D (step ▸ ear.distinct : O D j≠O D (path D j 2)) a b
  let B : Bridge D j (path D j 2):=⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,non⟩,
    original_pair D (zne _).symm a zf,original_pair D (zne _) zf b⟩
  exact ⟨⟨j,f,B,ear,eq.symm,hf,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    fun h=>(Finset.mem_sdiff.mp he).2 (eq.symm ▸ (same_side D C ear mix).mp h)⟩,chord⟩⟩

private theorem ear_charge {i : Fin D.B} {k : ℕ} {C : Bridge D i (path D i k)} {e : D.Face}
    (A : EarData D C e) (hb : D.B=17) (hu : D.rho<upperRadius) :
    (∑j∈steps D A.j 2,demand D j)+faceAmount D e+faceAmount D A.f<
      (allowance:ℝ)+2*(intercept 1.978 6.656:ℝ)*upperRadius^2 := by
  let a:=point D A.j 0
  let b:=point D A.j 2
  have step : path D A.j 2=N D (N D A.j):=by rw [path_step D A.j 1,path_step D A.j 0]; rfl
  have price:=ear_price D A.bridge hu A.chord
  change 1.584*DiskCovering.Geometry.Basic.SignedAngle.value a b<cross a b+(rate:ℝ)*sqDist a b+(allowance:ℝ) at price
  have paid:=named_tangent D (s:=1.978) (u:=6.656) (by norm_num) (by norm_num) A.f A.ear.distinct
    A.ear.endpoints.1 A.ear.endpoints.2 hu
  rw [←step] at paid
  change faceAmount D A.f≤2*(intercept 1.978 6.656:ℝ)*upperRadius^2+
    2*(coefficient 1.978 6.656:ℝ)*sqDist a b at paid
  rw [show (rate:ℝ)= -2*(coefficient 1.978 6.656:ℝ) from by simp [rate]] at price
  have amount : faceAmount D e=2*upperRadius^2*B16.StarFaceGeometry.area (face D A.j) upperRadius:=by
    rw [congrArg (faceAmount D) A.first.symm,show faceAmount D (face D A.j)=_ from Classification.OwnerAreaBudget.face_flux_eq D _,B16.StarFaceGeometry.area,
      B16.StarFaceGeometry.area]
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  have flux : faceAmount D e=arcCross D A.j 0 2-cross a b:=by
    rw [amount,ear_identity D A.ear]
    simp only [arcCross,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    simp only [a,b,point,path_step]
    dsimp only [O,N,path]
    rfl
  simp only [demand,Finset.sum_sub_distrib,←Finset.mul_sum,steps_turn D A.bridge (by omega) (by decide) hu,
    arc_cross_sum D (by omega : 2≤D.B),flux]
  linarith only [price,paid]

private theorem partition {T : Type*} [Fintype T] [DecidableEq T] (g : T→ℝ) (u v w : Finset T)
    (uv : Disjoint u v) (uw : Disjoint u w) (vw : Disjoint v w) (cost : ℝ) (cap : ∀t,g t≤cost) :
    let rem:=Finset.univ\(u∪v∪w)
    rem.card+u.card+v.card+w.card=Fintype.card T ∧
    (∑t,g t)≤(rem.card:ℝ)*cost+(∑i∈u,g i)+(∑j∈v,g j)+(∑k∈w,g k) := by
  let S:=u∪v∪w
  let X:=Finset.univ\S
  have both : Disjoint (u∪v) w:=Finset.disjoint_union_left.mpr ⟨uw,vw⟩
  have card:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have rest:=Finset.sum_sdiff (f:=g) (Finset.subset_univ S)
  change X.card+S.card=_ at card
  change (∑i∈X,g i)+(∑i∈S,g i)=_ at rest
  have bound:=Finset.sum_le_sum (s:=X) (fun i _=>cap i)
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  rw [show S.card=u.card+v.card+w.card from by dsimp only [S]; rw [Finset.card_union_of_disjoint both, Finset.card_union_of_disjoint uv],
    Finset.card_univ] at card
  rw [show (∑i∈S,g i)=(∑i∈u,g i)+(∑i∈v,g i)+(∑i∈w,g i) from by
    dsimp only [S]; rw [Finset.sum_union both, Finset.sum_union uv]] at rest
  exact ⟨by change X.card+u.card+v.card+w.card=Fintype.card T;omega,
    by change _≤(X.card:ℝ)*cost+_+_+_;linarith only [rest,bound]⟩

/-- Two different exterior OOO faces of an occupied original cap would each require a
separate pair of boundary edges and a separate mixed receiver. Their combined cost exceeds
the whole original circle even if adjacent ears share an endpoint. -/
theorem at_most_one {i : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k)) (hk : k=2 ∨ k=3)
    (hb : D.B=17) (hn : D.m≤30) (hu : D.rho<upperRadius) (occupied : (insideSites D C).Nonempty)
    {e g : D.Face} (eout : e∈outsideFaces D C) (gout : g∈outsideFaces D C)
    (ep : IsOwnerFace D e) (gp : IsOwnerFace D g) : e=g := by
  by_contra diff
  let span:=mixed_span_seventeen D hb hn hu
  obtain ⟨A⟩:=recipient D C eout ep span
  obtain ⟨B⟩:=recipient D C gout gp span
  have am:=mixed D A.f A.inner
  have bm:=mixed D B.f B.inner
  have pureA : face D A.j=e:=A.first
  have pureB : face D B.j=g:=B.first
  have ag : A.f≠g:=fun eq=>am (eq ▸ gp)
  have ae : A.f≠e:=fun eq=>am (by rw [eq]; exact ep)
  have bg : B.f≠g:=fun eq=>bm (by rw [eq]; exact gp)
  have be : B.f≠e:=fun eq=>bm (eq ▸ ep)
  have neq : A.f≠B.f:=by
    intro eq
    have link:=B.ear.linked
    rw [B.first,←eq] at link
    exact diff ((double_ear_unique D A.inner A.ear gp link).trans A.first).symm
  have ea:=no_overlap D C (by omega) A.ear (A.first.symm ▸ eout)
  have eb:=no_overlap D C (by omega) B.ear (B.first.symm ▸ gout)
  have read {j : Fin D.B} {f : D.Face} (h : Ear D f j) {t : Fin D.B} (touch : t∈steps D j 2) :
      face D t=face D j:=by
    obtain ⟨a,ar,rfl⟩:=Finset.mem_image.mp touch
    have al:=Finset.mem_range.mp ar
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · rfl
    · rw [path_step D j 0];exact h.same
  have disE : Disjoint (steps D A.j 2) (steps D B.j 2):=Finset.disjoint_left.mpr fun t ha hb'=>
    diff (pureA.symm.trans (((read A.ear ha).symm.trans (read B.ear hb')).trans pureB))
  have edge:=partition (demand D) _ _ _ ea eb disE 0.3261 (standard D hu)
  let X:=Finset.univ\(steps D i k∪steps D A.j 2∪steps D B.j 2)
  change X.card+_+_+_= _ ∧ _≤(X.card:ℝ)*_+_+_+_ at edge
  obtain ⟨ec,epaid⟩:=edge
  rw [steps_card D i (by omega),steps_card D A.j (by omega),steps_card D B.j (by omega),Fintype.card_fin] at ec
  have xc : X.card=13-k:=by have ec' : X.card+k+2+2=17:=ec.trans hb; omega
  rw [xc] at epaid
  let U:=(capFaces D C : Finset D.Face)
  have split (f : D.Face) (h : f∈outsideFaces D C) : f∉U:=(Finset.mem_sdiff.mp h).2
  have partA : Disjoint U {e,A.f}:=by
    apply Finset.disjoint_left.mpr;intro t ht inA
    rcases Finset.mem_insert.mp inA with z|z
    · exact split e eout (z ▸ ht)
    · exact split _ A.outside (Finset.mem_singleton.mp z ▸ ht)
  have partB : Disjoint U {g,B.f}:=by
    apply Finset.disjoint_left.mpr;intro t ht inB
    rcases Finset.mem_insert.mp inB with z|z
    · exact split g gout (z ▸ ht)
    · exact split _ B.outside (Finset.mem_singleton.mp z ▸ ht)
  have partAB : Disjoint ({e,A.f}:Finset D.Face) {g,B.f}:=by
    apply Finset.disjoint_left.mpr;intro t ha hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hg
    rcases ha with ha|ha <;> rcases hg with hg|hg
    · exact diff (ha.symm.trans hg)
    · exact be (hg.symm.trans ha)
    · exact ag (ha.symm.trans hg)
    · exact neq (ha.symm.trans hg)
  have fee:=partition (faceAmount D) _ _ _ partA partB partAB (Classification.AngleSupport.charge:ℝ)
    (fun f=>face_charge_le D hu f)
  let Y:=(Finset.univ : Finset D.Face)\(U∪{e,A.f}∪{g,B.f})
  change Y.card+_+_+_= _ ∧ _≤(Y.card:ℝ)*_+_+_+_ at fee
  obtain ⟨fc,fpaid⟩:=fee
  rw [Finset.card_pair ae.symm,Finset.card_pair bg.symm] at fc
  rw [Finset.sum_pair ae.symm,Finset.sum_pair bg.symm] at fpaid
  obtain ⟨z,hz⟩:=occupied
  have occ:=one_inside_count D (by omega) (by omega) C hz
  have faces:=(diagram_faces D).2
  have total : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  have ybound : Y.card≤35-k:=by change _≤U.card at occ;omega
  have rem:=mul_le_mul_of_nonneg_right (show (Y.card:ℝ)≤((35-k:ℕ):ℝ) by exact_mod_cast ybound)
    (by norm_num [Classification.AngleSupport.charge,upperRadiusQ] : 0≤(Classification.AngleSupport.charge:ℝ))
  have paidLeaf:=leaf D C hb hk hu
  have paidA:=ear_charge D A hb hu
  have paidB:=ear_charge D B hb hu
  have gap : ((13-k:ℕ):ℝ)*0.3261+((leafPrice k).loss:ℝ)+2*(allowance:ℝ)+
      ((35-k:ℕ):ℝ)*(Classification.AngleSupport.charge:ℝ)+4*(intercept 1.978 6.656:ℝ)*upperRadius^2<1.584*(2*Real.pi) := by
    rcases hk with rfl|rfl <;> norm_num [allowance,leafPrice,Classification.AngleSupport.charge,intercept,upperRadius,upperRadiusQ] <;>
      linarith only [Real.pi_gt_d6]
  change (∑f,faceAmount D f)≤_+(∑f∈capFaces D C,faceAmount D f)+_+_ at fpaid
  linarith only [all D,epaid,fpaid,rem,paidLeaf,paidA,paidB,gap]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTwoOutside
