module

public import DiskCovering.N28.Lower.B17.FourCutPayment
meta import DiskCovering.N28.Lower.B17.FourCutPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FourCut
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.FiveStar
open Minimality.OwnerEdgeTax
open B16.OwnerCaps.Radial (rad cell_for pair_polar polar_edge posrad footprint_edge)
open B16.OwnerCaps.Radial.Grid (Cell band r R ang radii_ok)
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier DiskCovering.N28.Lower.B17.FanSpan
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators Classical
noncomputable section

private theorem symmetric : ∀ i j : Cell,ordinary i j=ordinary j i ∧ plain i j=plain j i := by native_decide

private def front (k : Nat) : Fin 13 := Fin.ofNat 13 k
private def back (k : Nat) : Fin 13 := Fin.ofNat 13 (12-k)
private def L (k : Nat) : Fin 14 := Fin.ofNat 14 k
private def Rv (k : Nat) : Fin 14 := Fin.ofNat 14 (13-k)

private theorem maps :
    (∀k:Fin 6,(front k.val).castSucc=L k.val ∧ (front k.val).succ=L (k.val+1)) ∧
    (∀k:Fin 7,(back k.val).succ=Rv k.val ∧ (back k.val).castSucc=Rv (k.val+1)) ∧
    (∀k l:Fin 6,front k.val=front l.val → k=l) ∧
    (∀k l:Fin 7,back k.val=back l.val → k=l) ∧
    (∀(k:Fin 6)(l:Fin 7),front k.val≠back l.val) := by decide

private theorem split_path (g : Fin 13 → ℝ) :
    ∑ i,g i=(∑ j∈Finset.range 6,g (front j))+(∑ j∈Finset.range 7,g (back j)) := by
  simp [front,back,Fin.sum_univ_succ,Finset.sum_range_succ,Fin.ofNat]
  ring

theorem corridor (v : Fin 14 → Cell) (cost : Fin 13 → ℝ) (gap : Fin 13 → Bool)
    (unique : ∀ {i j},gap i=true → gap j=true → i=j)
    (ok : ∀ k : Fin 13,((if gap k then plain (v k.castSucc) (v k.succ) else ordinary (v k.castSucc) (v k.succ)):ℝ)≤cost k) :
    (profit (band (v 0) (v 13)):ℝ)≤∑ k,cost k := by
  obtain ⟨fr,bk,ifwd,ibwd,sep⟩:=maps
  let has:=decide (∃ i:Fin 6,gap (front i.val)=true)
  have left (k) (hk:k<6) (h:gap (front k)=true) : has=true:=decide_eq_true ⟨⟨k,hk⟩,h⟩
  have right (k) (hk:k<7) (h:gap (back k)=true) : (!has)=true := by
    have none : ¬∃ i:Fin 6,gap (front i.val)=true := by
      rintro ⟨i,hi⟩; exact sep i ⟨k,hk⟩ (unique hi h)
    simp [has,none]
  have frontBound:=path 6 (by decide) (v ∘ L) (cost ∘ front) (gap ∘ front) has left
    (fun i hi j hj x y=>congrArg Fin.val (ifwd ⟨i,hi⟩ ⟨j,hj⟩ (unique x y)))
    (fun k hk=>by simpa only [Function.comp_apply,←(fr ⟨k,hk⟩).1,←(fr ⟨k,hk⟩).2] using ok (front k))
  have flip (k : Fin 13) : ((if gap k then plain (v k.succ) (v k.castSucc) else ordinary (v k.succ) (v k.castSucc)):ℝ)≤cost k := by
    rw [(symmetric _ _).1,(symmetric (v k.succ) (v k.castSucc)).2]; exact ok k
  have backBound:=path 7 (by decide) (v ∘ Rv) (cost ∘ back) (gap ∘ back) (!has) right
    (fun i hi j hj x y=>congrArg Fin.val (ibwd ⟨i,hi⟩ ⟨j,hj⟩ (unique x y)))
    (fun k hk=>by simpa only [Function.comp_apply,←(bk ⟨k,hk⟩).1,←(bk ⟨k,hk⟩).2] using flip (back k))
  have endBound:(profit (band (v 0) (v 13)):ℝ)≤(value 6 has (v 0):ℝ)+(value 7 (!has) (v 13):ℝ) := by
    obtain ⟨_,_,p,q⟩:=end_data (v 0) (v 13)
    cases has <;> first | exact_mod_cast p | exact_mod_cast q
  rw [split_path]
  exact endBound.trans (add_le_add frontBound backBound)

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A hQ E)

private theorem eqVisit (h17 : C.count=17) (a : Fin C.count) : visit a 17=a := by
  have h := visit_succ a 16
  change visit a 17 = C.next (visit a (16 : Fin 17).val) at h
  rw [visit_rotate h17 a (16 : Fin 17), rotate_next] at h
  change visit a 17 = rotate h17 a 0 at h
  simpa [rotate, DiskCovering.N28.Lower.B17.FanSpan.shift, finCongr] using h

private theorem lens_identity (o p s : Point) :
    let z:=sqDist o p/4
    let w:=(sqDist o s+sqDist p s)/2
    z≤w ∧ (faceArea o p s)^2≤z*(w-z) := by
  dsimp only
  constructor
  · dsimp [sqDist]; nlinarith only [sq_nonneg (o.1+p.1-2*s.1),sq_nonneg (o.2+p.2-2*s.2)]
  · have eq : 16*(faceArea o p s)^2+(sqDist o s-sqDist p s)^2=
        sqDist o p*(2*(sqDist o s+sqDist p s)-sqDist o p) := by dsimp [faceArea,cross,sqDist]; ring
    nlinarith only [eq,sq_nonneg (sqDist o s-sqDist p s)]

theorem four_cut (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) (shell : Fin 28)
    (tax : Fin 13 → ℝ) (hole : Fin 13 → Bool)
    (taxeq : ∀k,tax k=if hole k then 0 else Minimality.OwnerEdgeTax.A-Minimality.TwoSideCapacity.value (row hn (rotate h17 a (slotOut k))))
    (one : ∀ {j k},hole j=true → hole k=true → j=k)
    (x y : Leg) (xs:x.squared=sqDist (node a 0) (point (d shell))) (ys:y.squared=sqDist (node a 4) (point (d shell)))
    (hull : (∑ k : Fin 13,(ownerCost C (rotate h17 a (slotOut k))+tax k))+cross (node a 0) (node a 4)/2-
       faceArea (node a 0) (node a 4) (point (d shell))+(2*Minimality.OwnerEdgeTax.A-x.area-y.area)≤33*Minimality.OwnerEdgeTax.A) : False := by
  let s:=point (d shell)
  let o:=node a 0
  let p:=node a 4
  let θ:=turn a 4
  let z:=sqDist o p/4
  let index (k:Fin 14):=visit a (4+k.val)
  choose v lower upper angle using fun k : Fin 14=>cell_for C hn (index k)
  have start (k:Fin 13) : index k.castSucc=rotate h17 a (slotOut k):=visit_rotate h17 a (slotOut k)
  have step (k:Fin 13) : index k.succ=C.next (rotate h17 a (slotOut k)) := by
    change visit a (4+(k.val+1))=_
    rw [←Nat.add_assoc,visit_succ,←start]; rfl
  let delta':=fun k:Fin 13=>delta C (rotate h17 a (slotOut k))
  let charge:=fun k:Fin 13=>ownerCost C (rotate h17 a (slotOut k))+tax k
  have localBound (k : Fin 13) :
      ((if hole k then plain (v k.castSucc) (v k.succ) else ordinary (v k.castSucc) (v k.succ)):ℝ)≤
        charge k-(price:ℝ)*delta' k := by
    have l:=lower k.castSucc
    have u:=upper k.castSucc
    have e:=angle k.castSucc
    rw [start] at l u e
    have l':=lower k.succ
    have u':=upper k.succ
    have e':=angle k.succ
    rw [step] at l' u' e'
    have θ':=(footprint_edge hn (rotate h17 a (slotOut k))).trans (add_le_add e e')
    cases h : hole k
    · simpa [charge,taxeq,h,delta',add_sub_assoc] using cost_of_edge hn _ _ (row_edge hn (rotate h17 a (slotOut k)))
        (v k.castSucc) (v k.succ) ⟨l,u⟩ ⟨l',u'⟩ θ'
    · simpa [charge,taxeq,h,delta'] using plain_edge hn _ (v k.castSucc) (v k.succ) l l' θ'
  have paid:=corridor v _ hole one localBound
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at paid
  have turns:=turn_all hn h17 a
  change turn a (4+13)=_ at turns
  rw [turn,Finset.sum_range_add,←Fin.sum_univ_eq_sum_range (f:=fun j=>delta C (visit a (4+j)))] at turns
  have rest : (∑ j:Fin 13,delta C (visit a (4+j.val)))=∑ j : Fin 13,delta' j := by
    apply Finset.sum_congr rfl; intro j _; exact congrArg (delta C) (start j)
  rw [rest] at turns
  change θ+_=2*Real.pi at turns
  change x.squared=sqDist o s at xs
  change y.squared=sqDist p s at ys
  have near0:=xs ▸ x.cap
  have near4:=ys ▸ y.cap
  have xs0:0≤θ:=Finset.sum_nonneg (fun j _=>(DiskCovering.N28.Lower.B17.FanSpan.gap hn _).1)
  have xs1:=short hn a (by decide:4≤6) shell near0 near4
  obtain ⟨u,ph⟩:=phase hn a
  have left:=ph 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at left
  obtain ⟨orient,dist⟩:=pair_polar left (ph 4)
  let prod:=rad C (visit a 4)*rad C a
  have dist':sqDist o p=(rad C a-rad C (visit a 4))^2+4*prod*(Real.sin (θ/2))^2 := by
    change sqDist o p = (rad C a - rad C (visit a 4))^2 +
      4 * rad C a * rad C (visit a 4) * Real.sin (θ/2)^2 at dist
    dsimp only [prod]
    rw [dist]
    ring
  have baseR: index 13=a :=eqVisit h17 a
  have q:=lower (13:Fin 14)
  rw [baseR] at q
  have pBound:(r (v 0):ℝ)*(r (v 13):ℝ)≤prod := mul_le_mul (lower 0) q (by exact_mod_cast (radii_ok _).1.le)
    (by linarith only [posrad hn (visit a 4)])
  have massL : prod*(Real.sin (θ/2))^2≤z := by dsimp only [z]; linarith only [dist',sq_nonneg (rad C a-rad C (visit a 4))]
  obtain ⟨zw,ha⟩:=lens_identity o p s
  rw [←xs,←ys] at zw ha
  have impossible:=cut (v 0) (v 13) x y xs0 xs1 pBound massL
    (div_nonneg (Geometry.Radial.RadialCapCore.sqDist_nonneg o p) (by norm_num)) zw ha
  change (∑k,charge k)+cross o p/2-faceArea o p s+(2*Minimality.OwnerEdgeTax.A-_-_)≤_ at hull
  change cross o p=rad C a*rad C (visit a 4)*Real.sin θ at orient
  have cross':cross o p=prod*Real.sin θ := by rw [orient]; dsimp [prod]; ring
  rw [cross'] at hull
  nlinarith only [paid,turns,impossible,hull,congrArg (fun u:ℝ=>(price:ℝ)*u) turns]

/-- Exclusion of four consecutive original owner steps in a real single-ear
diagram. Every paid ordinary boundary face and both endpoint SSO faces are
different. The chord and mean leg-square use the same actual shell point. -/
theorem no_four (hn : NormalizedCover d upperRadius) (h17 : C.count=17)
    (hE : Fintype.card (OwnerFace d)=1) (i : Fin A.rim.size) (h4:T.advances i=4) : False := by
  obtain ⟨x,y,xs,ys,xa,ya⟩:=legs A T hn i h4
  apply four_cut hn h17 (DiskCovering.N28.Lower.B17.FanSpan.base A i) (A.rim.vertex i) (taxOf A T hn h17 i) (waived A T h17 i)
    (fun _=>rfl) (fun hu hv=>unique_waived A T h17 i hu hv) x y xs ys
  rw [xa,ya]
  exact taxed_budget A T hn h17 hE i h4

end
end DiskCovering.N28.Lower.B17.FourCut
