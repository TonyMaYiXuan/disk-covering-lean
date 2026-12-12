module

public import DiskCovering.N30.Lower.B18.K10.Stars.CutPay

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutBoundary
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring Classification.ShortCaps
open B17.FullStars B17.FullStars.FullStarRates B17.DeepGeometry.Flux.DeepFlux DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarPorts
open scoped BigOperators Classical

def quote (w : Word) (e : Fin 18) (o n c : Fin 10→ℚ) (p : Slot w) : ℚ :=
  if cut w p then c p.1 else if (contact w p e).isSome then n p.1 else o p.1

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "I" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb
local notation "C" => B17.FullStars.FullStarAccount.edgeCost M
local notation "fee" => B17.DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D

def edgeCharge (r : Rate) (p : Slot W) := ∑i : Fin 18,(edgeUse W p i:ℝ)*C (r.turn/100000:ℝ) (J i)
def endCharge (r : Rate) (e : Fin 18) (p : Slot W) :=
  (B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*∑i : Fin 18,(endUse W p e i:ℝ)*fee (J i)

theorem sum_edges (r : Rate) (e : Fin 18) (reg : regular W e=true) :
    (∑p : Slot W,edgeCharge M T hb r p)=∑j,C (r.turn/100000:ℝ) j:=by
  unfold edgeCharge;rw [Finset.sum_comm]
  have eq (i : Fin 18) : (∑p : Slot W,(edgeUse W p i:ℝ))=1:=by exact_mod_cast (of_decide_eq_true reg).2.1 i
  simp only [←Finset.sum_mul,eq,one_mul]
  exact Equiv.sum_comp J _

theorem sum_ends (r : Rate) (e : Fin 18) (reg : regular W e=true) :
    (∑p : Slot W,endCharge M T hb r e p)=0:=by
  unfold endCharge;rw [←Finset.mul_sum,Finset.sum_comm]
  have eq (i : Fin 18) : (∑p : Slot W,(endUse W p e i:ℝ))=0:=by exact_mod_cast (of_decide_eq_true reg).2.2.1 i
  simp only [←Finset.sum_mul,eq,zero_mul,Finset.sum_const_zero,mul_zero]

theorem port (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (k : Fin 10→B17.FullStars.FullStarPolygon.Key)
    (fit : ∀i,q (.inl i)=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.tariff r (k i)) (e : Fin 18) (p : Slot W)
    (one : ears D=1) (pure : M.diagram.Face) (hp : pure∈layer D (Q D) 0) (o n c : Fin 10→ℚ)
    (vo : ∀i,B17.FullStars.FullStarSwitch.checkAll r (k i) (o i)=true)
    (vn : ∀i,B17.FullStars.FullStarNeighbor.checkAll r (k i) (n i)=true)
    (vc : ∀i,B17.FullStars.FullStarCut.checkAll r (k i) (c i)=true) :
    faceCost M T hb q (r.flux/100000) (actual M T p).val+(if cut W p then area pure upperRadius else 0)+
      edgeCharge M T hb r p+endCharge M T hb r e p≤(quote W e o n c p:ℝ):=by
  let a:=first W p
  let j:=J a
  let f:=actual M T p
  have hit:=shell_hit M T hb p
  have succ:J (a+1)=N D j:=owner_next M T hb a
  have twice:J (a+2)=N D (N D j):=by
    rw [show a+2=(a+1)+1 by rw [add_assoc]; rfl,owner_next M T hb,succ]
  by_cases isCut : cut W p=true
  · have ea: Ear D f.val j:=(named M T hb p).2 isCut
    have eq:face D j=pure:=Finset.card_le_one.mp one.le _ ((pure_iff D _).mp ea.pure) _ hp
    have ed:edgeCharge M T hb r p=C (r.turn/100000:ℝ) j+C (r.turn/100000:ℝ) (N D j):=by
      simp only [edgeCharge,edgeUse,isCut,true_and,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [←succ]
    have en:endCharge M T hb r e p=(B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(fee j+fee (N D (N D j))):=by
      simp only [endCharge,endUse,next,isCut,ite_true,Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,
        add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ]
      rw [←twice]
    have pay:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutPay.double M T hb r q (k p.1) (.inl p.1) (fit _) j f ea hit _ (vc _)
    rw [ed,en,←eq]
    simpa only [quote,isCut,ite_true] using pay
  · have no:cut W p=false:=Bool.eq_false_iff.mpr isCut
    have orig:face D j=f.val:=(named M T hb p).1 no
    have member:face D j∈layer D (Q D) 1:=by rw [orig];exact f.property
    have on:I (.inr (.inl p.1))∈(face D j).val:=by rw [orig];exact hit
    have ed:edgeCharge M T hb r p=C (r.turn/100000:ℝ) j:=by simp [edgeCharge,edgeUse,isCut,j,a,ite_mul]
    rw [ed]
    change faceCost M T hb q (r.flux/100000) f.val+_+_+_≤_
    rw [←orig]
    simp only [quote,ite_eq_right isCut,add_zero]
    cases near:contact W p e with
    | none=>
      have en:endCharge M T hb r e p=0:=by simp [endCharge,endUse,isCut,near]
      simpa only [en,add_zero,near,Option.isSome_none,Bool.false_eq_true,ite_false] using
        DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.ordinary M T hb q r (k p.1) (.inl p.1) (fit _) j member on _ (vo _)
    | some g=>
      have atEnd:g=a ∨ g=next W p:=by
        unfold contact at near
        split at near
        · exact Or.inl (Option.some.inj near).symm
        · split at near
          · exact Or.inr (Option.some.inj near).symm
          · contradiction
      have rel:J g=j ∨ J g=N D j:=by
        rcases atEnd with yes|yes
        · exact Or.inl (congrArg J yes)
        · exact Or.inr (by rw [yes];change J (a+(if cut W p then 2 else 1))=_;rw [ite_eq_right isCut,succ])
      have en:endCharge M T hb r e p= -(B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*fee (J g):=by
        simp [endCharge,endUse,isCut,near,ite_mul,mul_neg]
      have pay:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutPay.adjacent M T hb r q (k p.1) (.inl p.1) (fit _) j (J g) rel member on _ (vn _)
      simp only [en,Option.isSome_some,ite_true]
      linarith only [pay]

theorem boundary (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (k : Fin 10→B17.FullStars.FullStarPolygon.Key)
    (fit : ∀i,q (.inl i)=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.tariff r (k i)) (e : Fin 18) (one : ears D=1)
    (reg : regular W e=true) (o n c : Fin 10→ℚ)
    (vo : ∀i,B17.FullStars.FullStarSwitch.checkAll r (k i) (o i)=true)
    (vn : ∀i,B17.FullStars.FullStarNeighbor.checkAll r (k i) (n i)=true)
    (vc : ∀i,B17.FullStars.FullStarCut.checkAll r (k i) (c i)=true) :
    (∑f∈layer D (Q D) 0,faceCost M T hb q (r.flux/100000) f)+(∑f∈layer D (Q D) 1,faceCost M T hb q (r.flux/100000) f)+
      (∑j,C (r.turn/100000:ℝ) j)≤∑p : Slot W,(quote W e o n c p:ℝ):=by
  obtain ⟨pure,unique⟩:=Finset.card_eq_one.mp one
  have has:pure∈layer D (Q D) 0:=unique ▸ Finset.mem_singleton_self _
  let bill:=faceCost M T hb q (r.flux/100000)
  have every := Finset.sum_le_sum (s:=Finset.univ) (fun p _=>port M T hb r q k fit e p one pure has o n c vo vn vc)
  have cut_sum:(∑p : Slot W,if cut W p then area pure upperRadius else 0)=area pure upperRadius:=by
    have count:(∑p : Slot W,(if cut W p then 1 else 0:ℝ))=1:=by exact_mod_cast (of_decide_eq_true reg).2.2.2
    simpa only [Finset.sum_mul,ite_mul,one_mul,zero_mul] using congrArg (fun v:ℝ=>v*area pure upperRadius) count
  have allFaces : (∑p : Slot W,bill (actual M T p).val)=∑f∈layer D (Q D) 1,bill f:=by
    rw [Equiv.sum_comp (actual M T) (fun f=>bill f.val)]
    exact (Finset.sum_subtype _ (fun _=>Iff.rfl) _).symm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,cut_sum,allFaces,
    sum_edges M T hb r e reg,sum_ends M T hb r e reg,add_zero] at every
  rw [unique,Finset.sum_singleton,DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutPay.pure_bill M T hb r q has]
  linarith only [every]

end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutBoundary
