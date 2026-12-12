module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge
open FullStars.FullStarPolygon FullStars.FullStarRates FullStars.FullStarModel FullStars.FullStarPort DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners DiskCovering.N30.Lower.B17.Curvature.CurvatureMass DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence
open DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenWord Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

def quote (m:Fin 1038) (w:Code) (t:Tile):ℚ:=
  (((FullStars.FullStarLookup.price rate m w t).getD 0:ℤ):ℚ)/FullStars.Faces.FullFaceGrid.den

def flat (m:Fin 1038) (t:Tile):ℚ:=
  if t∈innerFaces m then (Faces.CurvatureFaceBank.coreMaximum:ℚ)/FullStars.Faces.FullFaceGrid.den+
    (countSides t:ℚ)*((rate.span:ℚ)/100000)
  else (Faces.CurvatureFaceBank.rimMaximum:ℚ)/FullStars.Faces.FullFaceGrid.den

def ceiling (m:Fin 1038) (w:Code) (t:Tile):ℚ:=flat m t+
    ∑i:Fin 13,if FullStars.FullStarCoreLedger.lift i∈t then unit (key m w i) else 0

def edgeBase (w:Code) (z:Outer w):ℚ:=
  if cut w z then basePrices 2 else if touches w (start w z) || touches w (stop w z) then basePrices 1 else basePrices 0

def registered (m:Fin 1038) (w:Code):Prop:=
  regular w ∧ (∀t∈tiles m,(FullStars.FullStarLookup.price rate m w t).isSome=true ∧ quote m w t≤ceiling m w t) ∧
    (∑z:Outer w,edgeBase w z)=boundaryBase
instance (m:Fin 1038) (w:Code):Decidable (registered m w):=by unfold registered;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem constants:∀i:Fin 664,(∑t∈tiles (Unmarked.Eleven.ZeroElevenBase.native i),flat (Unmarked.Eleven.ZeroElevenBase.native i) t)=tileBase:=by
  native_decide

theorem ceiling_sum (m:Fin 664) (w:Code):
    let b:=Unmarked.Eleven.ZeroElevenBase.native m
    (∑t∈tiles b,ceiling b w t)=tileBase+∑i:Fin 13,(internal b i:ℚ)*unit (key b w i):=by
  let b:=Unmarked.Eleven.ZeroElevenBase.native m
  dsimp only [b]
  simp only [ceiling,Finset.sum_add_distrib,constants]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,internal]

theorem shell_sum (K:Fin 13→Key) (w:Code):
    (∑z:Outer w,unit (K (FullStars.FullStarOwners.shellId z.1)))=∑i:Fin 13,(supplied w i:ℚ)*unit (K i):=by
  let e:Fin 13≃Whole.Eleven.ElevenGraph.Vertex:=(finSumFinEquiv (m:=11) (n:=2)).symm
  let f:Whole.Eleven.ElevenGraph.Vertex→ℚ:=Sum.elim (fun j=>(widthAt w j:ℚ)*unit (K (FullStars.FullStarOwners.shellId j))) (fun _=>0)
  have labels:(∀i:Fin 13,Unmarked.ZeroTaxOriginal.decode i=e i) ∧
      (∀j:Whole.Eleven.ElevenGraph.Rim,e.symm (.inl j)=FullStars.FullStarOwners.shellId j):=by decide +kernel
  have atSite (i:Fin 13):(supplied w i:ℚ)*unit (K i)=f (e i):=by
    cases h:e i with
    | inl j=>
      have id:i=FullStars.FullStarOwners.shellId j:=(e.symm_apply_apply i).symm.trans ((congrArg e.symm h).trans (labels.2 j))
      simp only [supplied,labels.1 i,h,f,Sum.elim_inl]
      rw [id]
    | inr d=>simp only [supplied,labels.1 i,h,f,Sum.elim_inr,Nat.cast_zero,zero_mul]
  simp only [atSite,Equiv.sum_comp e f,Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const_zero,add_zero,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

/-- A registered local tile is the actual triangle of the model. Its credit can be
regrouped by the original vertex before computing the dispersion of all thirteen stars. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (place:Placed (g M P hk two) p) (reg:registered p.model w):
    energy (key p.model w)≤21:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have id:Unmarked.Eleven.ZeroElevenBase.native m=p.model:=Fin.ext rfl
  have I:=named m;rw [id] at I
  have K:=FullStars.FullStarModel.degree_at M P hk two hm hb whole p lim place w H
  have sumDeg:(∑i:Fin 13,degree (key p.model w i))=77:=by
    simp only [fun i=>(K i).2]
    exact total_degree M P hk p whole w H one lim
  have turn:(∑i:Fin 13,deviation (key p.model w i))= -1:=by
    unfold deviation
    simp only [Finset.sum_sub_distrib,←Nat.cast_sum,sumDeg,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num
  apply at_most _ (fun i=>(K i).1) turn
  let b:=fun z:Outer w=>paid (price 0) (price 1) (price 2) p.model w z
  have pay (z:Outer w):b z=edgeBase w z+unit (key p.model w (FullStars.FullStarOwners.shellId z.1)):=by
    have h:=fun n:Fin 3=>edge_credit n _ (K (FullStars.FullStarOwners.shellId z.1)).1
    by_cases cutHere:cut w z=true
    · simpa only [b,FullStars.FullStarPort.paid,edgeBase,cutHere,ite_true,keyOf] using h 2
    · by_cases near:(touches w (start w z) || touches w (stop w z))=true
      · simpa only [b,FullStars.FullStarPort.paid,edgeBase,ite_eq_right cutHere,ite_eq_left near,keyOf] using h 1
      · simpa only [b,FullStars.FullStarPort.paid,edgeBase,ite_eq_right cutHere,ite_eq_right near,keyOf] using h 0
  have f:=DiskCovering.N30.Lower.B17.Curvature.CurvaturePhysical.physical M P hk two p whole hm hb one w H lim place
  have real:FullStars.FullStarZero.required rate p.model w≤(∑t∈tiles p.model,quote p.model w t)+∑z:Outer w,b z:=by
    by_contra! small
    have rejects:DiskCovering.N30.Lower.B17.Curvature.CurvaturePhysical.fails p.model w=true:=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true reg.1,
        (Finset.checkAll_eq_true _ _).mpr (fun t h => (reg.2.1 t h).1)⟩, decide_eq_true small⟩
    simp only [f,Bool.false_eq_true] at rejects
  have cost:=Finset.sum_le_sum (s:=tiles p.model) (fun t h=>(reg.2.1 t h).2)
  have cs:=ceiling_sum m w;rw [id] at cs
  simp only [pay,Finset.sum_add_distrib,reg.2.2,shell_sum] at real
  rw [cs] at cost
  have book:(∑i:Fin 13,(degree (key p.model w i):ℚ)*unit (key p.model w i))=
      (∑i:Fin 13,(internal p.model i:ℚ)*unit (key p.model w i))+
        ∑i:Fin 13,(supplied w i:ℚ)*unit (key p.model w i):=by
    simp only [fun i=>(K i).2,degree_split,I.2.2.2.1,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  rw [book]
  change FullStars.FullStarZero.required rate p.model w≤_
  unfold shared
  linarith only [real,cost]

end
end DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge
