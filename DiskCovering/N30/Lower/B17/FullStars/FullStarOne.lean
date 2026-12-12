module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarOne
open Root (upperRadius)
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering DiskCovering.N30.Lower.B17.FullStars.FullStarPort DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarModel DiskCovering.N30.Lower.B17.FullStars.FullStarRates DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped Classical BigOperators

def rejects (r:Rate) (o n e:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ) (m:Fin 1038) (w:Code):Bool:=
  let ts:=tiles m
  let price:=DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price r m w
  decide (regular w) && ts.checkAll (fun t=>(price t).isSome) &&
    decide ((∑t∈ts,((price t).getD 0:ℚ)/Faces.FullFaceGrid.den)+(∑z:Outer w,paid o n e m w z)<
      DiskCovering.N30.Lower.B17.FullStars.FullStarZero.required r m w)

abbrev fails := rejects oneEar

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (hb:M.diagram.B=17)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "bill₀" => bill M P hk two p

include hb in
theorem boundary {w:Code} (H:Synchronized M P hk p whole w) (one:ears D=1)
    (reg:regular w) (r:Rate) (o n e:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ)
    (vo:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll r k (o k)=true) (vn:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.checkAll r k (n k)=true)
    (ve:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarCut.checkAll r k (e k)=true):
    (∑f∈layer D (Q D) 0,bill₀ r w f)+(∑f∈layer D (Q D) 1,bill₀ r w f)+
      (∑j,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) j)≤∑z:Outer w,(paid o n e p.model w z:ℝ):=by
  obtain ⟨pure,unique⟩:=Finset.card_eq_one.mp one
  have has:pure∈layer D (Q D) 0:=unique ▸ Finset.mem_singleton_self _
  have outer (z:Outer w):=DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.port M P hk two hb p whole z r H one reg pure has o n e vo vn ve
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>outer z)
  have cut_sum:(∑z:Outer w,if cut w z then area pure upperRadius else 0)=area pure upperRadius:=by
    have ct:(∑z:Outer w,(if cut w z then 1 else 0:ℝ))=1:=by exact_mod_cast reg.2.2.2
    have mul:=congrArg (fun v:ℝ=>v*area pure upperRadius) ct
    simpa only [Finset.sum_mul,ite_mul,one_mul,zero_mul] using mul
  have s1:(∑z:Outer w,bill₀ r w (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H z).val)=∑f∈layer D (Q D) 1,bill₀ r w f:=by
    rw [Equiv.sum_comp (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H) (fun f=>bill₀ r w f.val)]
    exact (Finset.sum_subtype _ (fun _=>Iff.rfl) _).symm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,cut_sum,s1,
    DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.sum_edges M P hk hb p r w reg,DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.sum_ends M P hk hb p r w reg,add_zero] at all
  rw [unique,Finset.sum_singleton,DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger.pure_bill M P hk two p r w has]
  linarith only [all]

include hb in
theorem at_rate (hm:M.diagram.m=30) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p) (r:Rate) (ok:valid r=true) (noInterface:r.interface=0) (o n e:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ)
    (vo:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll r k (o k)=true) (vn:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.checkAll r k (n k)=true)
    (ve:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarCut.checkAll r k (e k)=true):rejects r o n e p.model w=false:=by
  cases x:rejects r o n e p.model w with
  | false=>rfl
  | true=>
    obtain ⟨h1,hlt⟩:=Bool.and_eq_true_iff.mp x
    obtain ⟨hreg,hpres⟩:=Bool.and_eq_true_iff.mp h1
    have regularity:=of_decide_eq_true hreg
    have present:∀t∈tiles p.model,(DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price r p.model w t).isSome=true:=
      (Finset.checkAll_eq_true _ _).mp hpres
    have lt:=of_decide_eq_true hlt
    let money:=fun t=>(DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price r p.model w t).getD 0
    have each (t:Tile) (h:t∈tiles p.model):DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price r p.model w t=some (money t):=by
      have has:=present t h
      cases g:DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price r p.model w t <;> simp [money,g] at *
    have T:=DeepGeometry.Flux.DeepFlux.chart M P hk two p whole (Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole) placed
    have central:=DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.inner_upper M P hk two p T r w money each
    have no (t:Tile):DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.interfaceCost M P hk two p r w t=0:=by simp [DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.interfaceCost,noInterface]
    simp only [no,Finset.sum_const_zero,add_zero] at central
    have ext:=boundary M P hk two hb p whole H one regularity r o n e vo vn ve
    have min:=DiskCovering.N30.Lower.B17.FullStars.FullStarModel.lower M P hk two hm hb whole p lim placed w H r
      ok
    have dis:Disjoint (layer D (Q D) 3) (layer D (Q D) 2):=by
      apply Finset.disjoint_left.mpr;intro f a b
      have h:=(Finset.mem_filter.mp a).2;have l:=(Finset.mem_filter.mp b).2;omega
    have parts:=Classification.B17Profile.Outer.SeventeenProfile.layers D (bill₀ r w)
    rw [DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.joint,Finset.sum_union dis] at central
    have R:(DiskCovering.N30.Lower.B17.FullStars.FullStarZero.required r p.model w:ℝ)≤((r.flux/100000:ℝ)+(r.turn/100000:ℝ)+
        ∑i:Fin 13,(Fee r (key p.model w i)/100000:ℝ))*(2*Real.pi):=by
      have f:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>DiskCovering.N30.Lower.B17.FullStars.FullStarZero.lower_price (Fee r (key p.model w i)))
      have a:=DiskCovering.N30.Lower.B17.FullStars.FullStarZero.lower_price (r.turn+r.flux)
      simp only [DiskCovering.N30.Lower.B17.FullStars.FullStarZero.required,Rat.cast_add,Rat.cast_sum,Int.cast_add,add_div,add_mul,Finset.sum_mul] at *
      linarith only [f,a]
    have strict:(((∑t∈tiles p.model,money t:ℤ):ℝ)/Faces.FullFaceGrid.den)+
        (∑z:Outer w,(paid o n e p.model w z:ℝ))<(DiskCovering.N30.Lower.B17.FullStars.FullStarZero.required r p.model w:ℝ):=by
      have hq := (Rat.cast_lt (K:=ℝ)).mpr lt
      simpa only [money,Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_intCast,Rat.cast_natCast,
        ←Finset.sum_div,←Int.cast_sum] using hq
    have lower:((r.flux/100000:ℝ)+(r.turn/100000:ℝ)+∑i:Fin 13,(Fee r (key p.model w i)/100000:ℝ))*(2*Real.pi)≤
        (∑f:M.diagram.Face,bill₀ r w f)+∑j,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) j:=by
      unfold FullStarCoreLedger.bill
      have hname : (fun j : Fin 13 => coord M P hk two p (lift j)) = Whole.Eleven.ElevenCatalog.name M P hk two p ∘ Unmarked.ZeroTaxOriginal.decode := by
        funext j; exact DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name M P hk two p j
      simpa only [hname] using min
    linarith only [R,lower,parts,central,ext,strict]

include hb in
theorem actual (hm:M.diagram.m=30) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p) (o n e:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ)
    (vo:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll oneEar k (o k)=true) (vn:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.checkAll oneEar k (n k)=true)
    (ve:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarCut.checkAll oneEar k (e k)=true):fails o n e p.model w=false:=
  at_rate M P hk two hb p whole hm one w H lim placed oneEar
    (List.all_eq_true.mp checked oneEar (by simp)) rfl o n e vo vn ve

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarOne
