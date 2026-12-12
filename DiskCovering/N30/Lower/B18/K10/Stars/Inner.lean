module

public import DiskCovering.N30.Lower.B18.K10.Stars.Local
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxScalar

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Radial.RadialNormalization
open B17.FullStars B17.FullStars.FullStarRates DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCorners DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarLocal
open scoped BigOperators Classical

def covers (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) :=
  F.checkAll fun t=>(price r q F t).isSome
def fare (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : Tile) :=
  (price r q F t).getD 0
def upper (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) : ℚ :=
  (∑t∈F,((fare r q F t):ℚ))/B17.FullStars.Faces.FullFaceGrid.den

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
variable {S : Finset Tile} (A : Chart M T hb S)

def tax (r : Rate) (F : Finset Tile) (t : Tile) :=
  ∑v∈t,((transfer r F t v:ℝ)/100000)*bond M T hb (t.erase v)

theorem neutral (r : Rate) (F : Finset Tile) : (∑t∈F,tax M T hb r F t)=0:=by
  let part:=fun (t : Tile) (v : Site) (s : Tile) (u : Site)=>
    ((pairFee r t v s u:ℝ)/100000)*bond M T hb (t.erase v)
  let exchange:=fun (t s : Tile)=>∑v∈t,∑u∈s,part t v s u
  have reverse (t : Tile) (v : Site) (s : Tile) (u : Site) : part t v s u= -part s u t v:=by
    by_cases h:t.erase v=s.erase u
    · simp only [part,pairFee,h,↓reduceIte]
      rw [sideFee_swap r (kind t) (kind s),Int.cast_neg];ring
    · simp [part,pairFee,h,Ne.symm h]
  have anti (t s : Tile) : exchange t s= -exchange s t:=by
    change (∑v∈t,∑u∈s,part t v s u)= -(∑u∈s,∑v∈t,part s u t v)
    calc
      _=∑u∈s,∑v∈t,part t v s u:=Finset.sum_comm
      _=∑u∈s,∑v∈t,-part s u t v:=Finset.sum_congr rfl (fun u _=>Finset.sum_congr rfl (fun v _=>reverse t v s u))
      _=_:=by simp only [Finset.sum_neg_distrib]
  have charge (t : Tile) : tax M T hb r F t=∑s∈F,exchange t s:=by
    simp only [tax,transfer,Int.cast_sum,Finset.sum_div,Finset.sum_mul,exchange,part]
    rw [Finset.sum_comm]
  simp_rw [charge]
  exact B17.DeepGeometry.Flux.DeepFluxScalar.exchange F exchange (fun t _ s _=>anti t s)

theorem face_identity (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (F : Finset Tile) (t : ↥S) (ret : 2≤rank t.val) :
    bill M T hb A r q F t=faceCost M T hb q (r.flux/100000) (A.face t)+tax M T hb r F t.val:=by
  let f:=A.face t
  let a:=area f upperRadius
  let θ:=fun v=>angleAt (I v) f
  let B:=fun v=>bond M T hb (t.val.erase v)
  let δ:=fun v : Site=>((named v q).angle:ℝ)/100000*θ v+((named v q).square:ℝ)/100000*B v-
    ((named v q).polygon:ℝ)/100000*a
  have term (i : Interior) :
      B17.FullStars.FullStarLedger.line D (I (.inr i)) ((q i).angle/100000) ((q i).polygon/100000) ((q i).square/100000) f=
      if Sum.inr i∈t.val then δ (.inr i) else 0:=by
    by_cases on:Sum.inr i∈t.val
    · have hm : I (.inr i) ∈ f.val := (membership M T hb A t (.inr i)).mpr on
      have ho : B17.FullStars.FullStarLedger.side D (I (.inr i)) f = B (.inr i) := opposite M T hb A t (.inr i) on
      simp only [B17.FullStars.FullStarLedger.line,on,hm,↓reduceIte,ho]; rfl
    · have hm : I (.inr i) ∉ f.val := (membership M T hb A t (.inr i)).not.mpr on
      simp only [B17.FullStars.FullStarLedger.line,on,hm,↓reduceIte]
  have hdef : (default : DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) = ⟨0, 0, 0⟩ := rfl
  have every (v : Site) : (if inside v=true then δ v else 0)=δ v:=by
    rcases v with o|i <;> simp [δ,named,inside,hdef]
  have charges (v : Site) : ((angle v q r.flux:ℤ):ℝ)/100000*θ v=
      ((named v q).angle:ℝ)/100000*θ v-(r.flux/100000:ℝ)*(if inside v=true then 0 else θ v):=by
    rcases v with o|i <;> simp [angle,inside,named,hdef]; ring
  have entry (v : Site) : ((squareFee r F q t.val v:ℤ):ℝ)/100000*B v=
      ((named v q).square:ℝ)/100000*B v+((transfer r F t.val v:ℝ)/100000)*B v:=by
    unfold squareFee;push_cast;ring
  change (mass q t.val/100000:ℝ)*a+∑v∈t.val,((angle v q r.flux/100000:ℝ)*θ v+
      (squareFee r F q t.val v/100000:ℝ)*B v)=
    (a+B17.FullStars.FullStarAccount.turn M (r.flux/100000:ℝ) f+
      ∑i : Interior, B17.FullStars.FullStarLedger.line D (I (.inr i)) ((q i).angle/100000) ((q i).polygon/100000) ((q i).square/100000) f)+
      tax M T hb r F t.val
  simp_rw [term,select_sum,every,charges,entry]
  rw [DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCorners.turn M T hb A t ret]
  dsimp only [TenStarGeometry.mass,δ,tax]
  push_cast
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_div]
  ring

theorem original (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (C : Finset Tile) (sub : C⊆S)
    (allInner : ∀t∈C,2≤rank t) (caps : covers r q C=true) :
    (∑i : ↥C,faceCost M T hb q (r.flux/100000) (A.face ⟨i.val,sub i.property⟩))≤(upper r q C:ℝ):=by
  let f:=fun i : ↥C=>(⟨i.val,sub i.property⟩:↥S)
  have each (i : ↥C) : faceCost M T hb q (r.flux/100000) (A.face (f i))+tax M T hb r C i.val≤
      ((fare r q C i.val:ℝ)/B17.FullStars.Faces.FullFaceGrid.den):=by
    have found:=(Finset.checkAll_eq_true _ _).mp caps i.val i.property
    have hit : price r q C i.val=some (fare r q C i.val):=by
      cases eq:price r q C i.val <;> simp [eq,fare] at found ⊢
    rw [←face_identity M T hb A r q C (f i) (allInner i.val i.property)]
    exact paid M T hb A r q C (f i) _ hit
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  have cancel : (∑i : ↥C,tax M T hb r C i.val)=0:=
    (Finset.sum_coe_sort C (tax M T hb r C)).trans (neutral M T hb r C)
  rw [Finset.sum_add_distrib,cancel,add_zero,←Finset.sum_div,
    Finset.sum_coe_sort C (fun i=>(fare r q C i:ℝ))] at all
  simpa [upper,f] using all

end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner
