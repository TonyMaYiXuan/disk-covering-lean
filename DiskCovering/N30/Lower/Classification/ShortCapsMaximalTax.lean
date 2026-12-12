module

public import DiskCovering.N30.Lower.Classification.ShortCapsMaximalPrice
public import DiskCovering.N30.Lower.Classification.OwnerTriangle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps.MaxPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.Classification.BoundaryFacePrices
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem exterior_face {i j : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) (hk : k≤D.B)
    (hj : j∉steps D i k) : face D j∈outsideFaces D P := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro h
  have e : outerPair D j∈capRim D P := Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨_,h,directed D j⟩,fun hg=> (Finset.mem_filter.mp (all_outer D j)).2
      (by obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hg; exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hf⟩)⟩
  have no (t : Fin D.B) : D.boundary.owner t≠P.middle := fun H=>(Finset.mem_sdiff.mp P.inside).2
    (H ▸ D.boundary.owner_boundary t)
  rcases cap_rim_support D hk P e with ⟨v,hv,eq⟩|(eq|eq)|(eq|eq)
  · exact hj (D.boundary.owner_injective (congrArg Prod.fst eq) ▸ hv)
  · exact no _ (congrArg Prod.snd eq)
  · exact no _ (congrArg Prod.fst eq)
  · exact no _ (congrArg Prod.snd eq)
  · exact no _ (congrArg Prod.fst eq)

def ix (i : Fin D.B) (j : Fin 13) := path D i (3+j.val)
def goods (i : Fin D.B) := Finset.univ.image (fun j : Fin 13=>face D (ix D i j))

private theorem listed {i : Fin D.B} (P : Bridge D i (path D i 3)) (h16 : D.B=16)
    (no : (∀ f∈outsideFaces D P,¬IsOwnerFace D f) ∨ Function.Injective (face D)) :
    goods D i⊆outsideFaces D P ∧ Function.Injective (fun j : Fin 13=>face D (ix D i j)) := by
  have inj := path_injOn D i (k:=16) (by omega)
  have out (j : Fin 13) : face D (ix D i j)∈outsideFaces D P := by
    apply exterior_face D P (by omega)
    rintro e
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp e
    have hlt := Finset.mem_range.mp ht
    have equal := inj (Finset.mem_range.mpr (by omega : t<16))
      (Finset.mem_range.mpr (by have := j.isLt; omega : 3+j.val<16)) et
    omega
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact out j
  · intro j v e
    have h : ix D i j=ix D i v := no.elim (fun n=>equal_owner_edge D e (Finset.not_subset.mp (n _ (out j)))) (fun n=>n e)
    have eq := inj (Finset.mem_range.mpr (by have := j.isLt; omega : 3+j.val<16))
      (Finset.mem_range.mpr (by have := v.isLt; omega : 3+v.val<16)) h
    exact Fin.ext (by omega)

private theorem cut_charge (a p b : Point) :
    cross a b-cross a p-cross p b+(chord:ℝ)*sqDist a b ≤
      (tau:ℝ)/2*(sqDist p a+sqDist p b) := by
  let e := vsub b a
  let v := vsub p (Energy.SupportCapacity.SupportCapacityGeometry.edgeMidpoint a b)
  have ht : 0<(tau:ℝ) := by norm_num [tau,coefficient]
  have H := cross_le e v ht
  have E : sqNorm e=sqDist a b := by dsimp [e,sqNorm,vsub,sqDist]; ring
  have V : sqNorm v=(sqDist p a+sqDist p b)/2-sqDist a b/4 := by
    dsimp [v,Energy.SupportCapacity.SupportCapacityGeometry.edgeMidpoint,sqNorm,vsub,sqDist]; ring
  have X : cross a b-cross a p-cross p b=cross e v := by
    dsimp [e,v,Energy.SupportCapacity.SupportCapacityGeometry.edgeMidpoint,cross,vsub]; ring
  rw [E,V] at H
  rw [X]
  have c : (chord:ℝ)=((tau:ℝ)-1/(tau:ℝ))/4 := by simp [chord]
  calc
    _ ≤ ((tau:ℝ)*((sqDist p a+sqDist p b)/2-sqDist a b/4)+sqDist a b/(4*(tau:ℝ)))+(chord:ℝ)*sqDist a b := by linarith only [H]
    _ = _ := by rw [c]; field_simp [ht.ne']; ring

private theorem thirteen (i : Fin D.B) (hU : D.rho<upperRadius) :
    1.434*arcTurn D i 3 13 -2*(1.434-0.8592)*nearby D i-11*0.28542-2*0.06518 ≤
      arcCross D i 3 13 - (∑ j : Fin 13,faceAmount D (face D (ix D i j)))+
        26*(intercept 1.612 1.363:ℝ)*upperRadius^2 := by
  let T : Fin 13 → ℝ := fun j=>turn D i (3+j.val)
  let X : Fin 13 → ℝ := fun j=>edgeCross D (ix D i j)
  let F : Fin 13 → ℝ := fun j=>faceAmount D (face D (ix D i j))
  let A := 2*(intercept 1.612 1.363:ℝ)*upperRadius^2
  let S := ((Finset.univ : Finset (Fin 13)).erase 0).erase 12
  have sc : S.card=11 := by decide
  have add (f : Fin 13→ℝ) : (∑ u∈S,f u)+f 0+f 12=∑ u,f u := by
    have H := Finset.sum_erase_add (Finset.univ.erase (0:Fin 13)) f (by decide : (12:Fin 13)∈Finset.univ.erase 0)
    have J := Finset.sum_erase_add (Finset.univ : Finset (Fin 13)) f (Finset.mem_univ 0)
    change (∑u∈S,f u)+f 12=_ at H
    linarith only [H,J]
  have ord (j : Fin 13) (c : Bool) :
      ((row c).m:ℝ)*T j-((row c).q:ℝ)≤X j-F j+A := by
    have h := outer_edge D (ix D i j) c hU
    simpa only [T,X,F,A,ix,turn,point,path_step,edgeTurn] using h
  have hsum := Finset.sum_le_sum (s:=S) (fun j _=>ord j true)
  have hmT : ((row true).m : ℝ) = 1.434 := by norm_num [row]
  have hqT : ((row true).q : ℝ) = 0.28542 := by norm_num [row]
  have hmF : ((row false).m : ℝ) = 0.8592 := by norm_num [row]
  have hqF : ((row false).q : ℝ) = 0.06518 := by norm_num [row]
  simp only [hmT,hqT,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,sc,nsmul_eq_mul] at hsum
  have h₀ : 0.8592*T 0-0.06518≤X 0-F 0+A := by simpa only [hmF,hqF] using ord 0 false
  have h₁ : 0.8592*T 12-0.06518≤X 12-F 12+A := by simpa only [hmF,hqF] using ord 12 false
  have sumT : (∑j,T j)=arcTurn D i 3 13 := Fin.sum_univ_eq_sum_range (fun j=>turn D i (3+j)) 13
  have sumX : (∑j,X j)=arcCross D i 3 13 := by
    simp only [X,ix,edgeCross,arcCross,point,path_step]
    exact Fin.sum_univ_eq_sum_range (fun j =>
      cross (D.center (D.boundary.owner (path D i (3+j))))
        (D.center (D.boundary.owner (D.boundary.next (path D i (3+j)))))) 13
  have near : T 0+T 12=2*nearby D i := by dsimp [T,nearby]; ring
  change _ ≤ arcCross D i 3 13-(∑j,F j)+_
  dsimp only [A] at hsum h₀ h₁
  linarith only [hsum,h₀,h₁,add T,add X,add F,sumT,sumX,near]

/-- A maximal three-step cap with no outer pure triangle on its residual side has
at least 38 residual faces. The thirteen original boundary faces and the two cut
faces are proved pairwise distinct before their full individual bounds are added. -/
theorem residual_count {i : Fin D.B} (P : Bridge D i (path D i 3)) (h16 : D.B=16)
    (hN : D.m≤30) (hU : D.rho<upperRadius) (no : (∀ f∈outsideFaces D P,¬IsOwnerFace D f) ∨ Function.Injective (face D)) :
    37<(outsideFaces D P).card := by
  obtain ⟨f,hf,g,hg,fg,hp,hq,ha,hb,onlyA,onlyB⟩ := maximal_side_faces D P h16 hN hU
  obtain ⟨sub,inj⟩ := listed D P h16 no
  have fresh (q : D.Face) (u : Fin D.B) (one : ∀ j,D.boundary.owner j∈q.val → j=u) : q∉goods D i := by
    intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    obtain ⟨_,_,aa,bb,ab,_⟩ := directed_edge_owners D.normalizedCover _ (directed D (ix D i j))
    rw [eq] at aa bb
    exact ab (congrArg D.boundary.owner ((one _ aa).trans (one _ bb).symm))
  have nf := fresh f i onlyA
  have ng := fresh g (path D i 3) onlyB
  let I := insert f (insert g (goods D i))
  have subI : I⊆outsideFaces D P := Finset.insert_subset hf (Finset.insert_subset hg sub)
  have countI : I.card=15 := by
    dsimp only [I]
    rw [Finset.card_insert_of_notMem (by simp [fg,nf]),Finset.card_insert_of_notMem ng,
      goods,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have sumI : (∑ t∈I,faceAmount D t) = faceAmount D f+faceAmount D g+
      ∑j : Fin 13,faceAmount D (face D (ix D i j)) := by
    dsimp only [I]
    rw [Finset.sum_insert (by simp [fg,nf]),Finset.sum_insert ng,goods,Finset.sum_image inj.injOn]
    ring
  by_contra! hn
  have cnt : (outsideFaces D P \ I).card≤22 := by rw [Finset.card_sdiff_of_subset subI,countI]; omega
  have sumR := Finset.sum_le_sum (s:=outsideFaces D P \ I) (fun t _=>face_charge_le D hU t)
  change (∑t∈outsideFaces D P \ I,faceAmount D t)≤_ at sumR
  simp only [Finset.sum_const,nsmul_eq_mul] at sumR
  have hpart := Finset.sum_sdiff subI (f:=faceAmount D)
  rw [sumI] at hpart
  have flux := outside_flux D (by omega : 3+13=D.B) (by decide) (by omega) P
  change _ = ∑ t∈outsideFaces D P,faceAmount D t at flux
  have E := thirteen D i hU
  rw [remaining_turn D P (by omega : 3+13=D.B) (by decide) hU] at E
  have C := priced_endpoint D P h16 hU
  have ca := named_tangent D (s:=1.99) (u:=8.53) (by norm_num) (by norm_num) f P.left.1.symm hp ha hU
  have cb := named_tangent D (s:=1.99) (u:=8.53) (by norm_num) (by norm_num) g P.right.1 hq hb hU
  let a := point D i 0
  let b := point D i 3
  let p := D.center P.middle
  change faceAmount D f≤2*(intercept 1.99 8.53:ℝ)*upperRadius^2+
      2*(coefficient 1.99 8.53:ℝ)*sqDist p a at ca
  change faceAmount D g≤2*(intercept 1.99 8.53:ℝ)*upperRadius^2+
      2*(coefficient 1.99 8.53:ℝ)*sqDist p b at cb
  have K := cut_charge a p b
  have rel : (tau:ℝ)/2= -2*(coefficient 1.99 8.53:ℝ) := by simp [tau]; ring
  rw [rel] at K
  have bnd := mul_le_mul_of_nonneg_right (show ((outsideFaces D P \ I).card:ℝ)≤22 by exact_mod_cast cnt)
    (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  have price : (loss:ℝ)+11*0.28542+2*0.06518+22*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+
      (26*(intercept 1.612 1.363:ℝ)+4*(intercept 1.99 8.53:ℝ))*upperRadius^2 <1.434*(2*Real.pi) := by
    norm_num [loss,DiskCovering.N30.Lower.Classification.AngleSupport.charge,intercept,upperRadius,upperRadiusQ]
    linarith only [Real.pi_gt_d6]
  change 1.434*DiskCovering.Geometry.Basic.SignedAngle.value a b+2*(1.434-0.8592)*nearby D i<cross a b+(chord:ℝ)*sqDist a b+(loss:ℝ) at C
  change 1.434*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value a b)-_ -_ -_ ≤ _ at E
  change arcCross D i 3 13+cross a p+cross p b=_ at flux
  linarith only [sumR,hpart,flux,E,C,K,ca,cb,bnd,price]

/-- Three original outer steps cannot be served by two rods in the 29-site,
sixteen-owner diagram. In a full 30-site diagram an occupied three-step cap forces
a pure owner face on its exterior. -/
theorem physical {i : Fin D.B} (P : Bridge D i (path D i 3)) (h16 : D.B=16)
    (hN : D.m≤30) (hU : D.rho<upperRadius) :
    D.m≠29 ∧ ((insideSites D P).Nonempty → ∃ f∈outsideFaces D P,IsOwnerFace D f) := by
  have ct : (outsideFaces D P).card+(capFaces D P).card=D.faces.card := by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have tot := (diagram_faces D).2
  constructor
  · intro h
    have H := residual_count D P h16 hN hU (Or.inr (DiskCovering.N30.Lower.Classification.OwnerTriangle.faces_injective D h h16 hU))
    have cap := span_le_cap_faces D (by decide) (by omega) P
    omega
  · rintro ⟨z,hz⟩
    by_contra! none
    have H := residual_count D P h16 hN hU (Or.inl none)
    have cap := one_inside_count D (by decide) (by omega) P hz
    omega

end
end DiskCovering.N30.Lower.Classification.ShortCaps.MaxPrice
