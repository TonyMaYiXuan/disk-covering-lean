module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarOwners

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarZero
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarModel DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B16.StarFaceGeometry Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B18.Caps.Quad.B18Actual.QuadLedger
open Classification.BoundaryFacePrices Classification.ShortCaps
open scoped BigOperators Classical

/-- Lower rounding is termwise, as in the original integer account; both signs of the angular price are allowed. -/
def lowerQ (i:ℤ):ℚ:=(i/100000:ℚ)*2*(if 0 ≤ i then 3.14159265358979323846 else 3.14159265358979323847)
theorem lower_price (i:ℤ):(lowerQ i:ℝ)≤(i/100000:ℝ)*(2*Real.pi):=by
  by_cases s:0 ≤ i
  · have sign:0≤(i/100000:ℝ):=by positivity
    simp only [lowerQ,ite_eq_left s,Rat.cast_ofScientific,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d20.le sign]
  · have sign:(i/100000:ℝ)≤0:=div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge s) (by norm_num)
    simp only [lowerQ,ite_eq_right s,Rat.cast_ofScientific,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
    linarith only [mul_le_mul_of_nonpos_left Real.pi_lt_d20.le sign]

def required (r:Rate) (m:Fin 1038) (w:Code):ℚ:=
  lowerQ (r.turn+r.flux)+∑i:Fin 13,lowerQ (Fee r (key m w i))

def fails (rates:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ) (m:Fin 1038) (w:Code):Bool:=
  let ts:=tiles m
  let p:=DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price bare m w
  ts.checkAll (fun t=>(p t).isSome) &&
    decide ((∑t∈ts,((p t).getD 0:ℚ)/Faces.FullFaceGrid.den)+
      (∑j:Whole.Eleven.ElevenGraph.Rim,(widthAt w j:ℚ)*rates (key m w (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId j)))<required bare m w)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def shellAt (f: ↑(layer D (Q D) 1)):Whole.Eleven.ElevenGraph.Rim:=
  (Whole.Eleven.ElevenWord.rimOrder hk p).symm (((entries M P whole).symm f).1)

theorem hit (f: ↑(layer D (Q D) 1)):
    coord M P hk two p (lift (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId (shellAt M P hk p whole f)))∈f.val.val:=by
  let e:=entries M P whole
  let u:=e.symm f
  have atFace:atom M P whole u.1 u.2=f.val:=congrArg Subtype.val (e.apply_symm_apply f)
  have found:P.vertex u.1∈(atom M P whole u.1 u.2).val:=by rw [(atom_incidence M P whole u.1 u.2).1];simp
  rw [DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shell,←Whole.Eleven.ElevenWord.order_apply]
  simpa only [shellAt,Equiv.apply_symm_apply,←atFace] using found

theorem grouped (w:Code) (H:Whole.Eleven.ElevenWord.Synchronized M P hk p whole w) (pay:Whole.Eleven.ElevenGraph.Rim→ℝ):
    (∑f:↑(layer D (Q D) 1),pay (shellAt M P hk p whole f))=∑j:Whole.Eleven.ElevenGraph.Rim,(widthAt w j:ℝ)*pay j:=by
  let e:=entries M P whole
  let u:=Whole.Eleven.ElevenWord.rimOrder hk p
  have pull := Equiv.sum_comp e (fun f=>pay (shellAt M P hk p whole f))
  have atPort (a:Port M P whole):shellAt M P hk p whole (e a)=u.symm a.1:=by simp only [shellAt,e,u,Equiv.symm_apply_apply]
  rw [←pull]
  simp_rw [atPort]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Equiv.sum_comp u]
  simp only [Equiv.symm_apply_apply]
  simp only [show ∀j,u j=Whole.Eleven.ElevenWord.receiver hk p j from Whole.Eleven.ElevenWord.order_apply hk p,←H.widths]

include whole in
theorem boundary (hm:M.diagram.m=30) (hb:M.diagram.B=17) (none:ears D=0) (w:Code) (H:Synchronized M P hk p whole w)
    (rates:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ) (valid:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll bare k (rates k)=true):
    (∑f∈layer D (Q D) 1,bill M P hk two p bare w f)+∑i,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (bare.turn/100000:ℝ) i≤
      ∑j:Whole.Eleven.ElevenGraph.Rim,(widthAt w j:ℝ)*(rates (key p.model w (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId j)):ℝ):=by
  have image:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm.le hb none (M.diagram.rho_lt.trans radius_lt_upperRadius)
  let fixed (i:Fin M.diagram.B):↑(layer D (Q D) 1):=⟨Classification.BoundaryFacePrices.face D i,image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let e:Fin M.diagram.B≃↑(layer D (Q D) 1):=Equiv.ofBijective fixed ⟨fun i j eq=>Classification.ThreeEdge.no_ears_injective D none (congrArg Subtype.val eq),by
    rintro ⟨f,member⟩
    rw [←image] at member
    obtain ⟨i,_,h⟩:=Finset.mem_image.mp member
    exact ⟨i,Subtype.ext h⟩⟩
  let pay:=fun j:Whole.Eleven.ElevenGraph.Rim=>(rates (key p.model w (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId j)):ℝ)
  have per (i:Fin M.diagram.B):bill M P hk two p bare w (e i).val+DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (bare.turn/100000:ℝ) i≤pay (shellAt M P hk p whole (e i)):=
    DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.owner M P hk two p bare w i _ (e i).property (hit M P hk two p whole (e i)) _ (valid _)
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp e (fun f=>bill M P hk two p bare w f.val),
    Equiv.sum_comp e (fun f=>pay (shellAt M P hk p whole f)),grouped M P hk p whole w H pay] at all
  simpa only [Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (bill M P hk two p bare w)] using all

include whole in
theorem actual (hm:M.diagram.m=30) (hb:M.diagram.B=17) (none:ears D=0) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p) (rates:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ)
    (valid:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll bare k (rates k)=true) : fails rates p.model w=false:=by
  cases e:fails rates p.model w with
  | false=>rfl
  | true=>
    obtain ⟨hpres,hlt⟩:=Bool.and_eq_true_iff.mp e
    have present:∀t∈tiles p.model,(DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price bare p.model w t).isSome=true:=
      (Finset.checkAll_eq_true _ _).mp hpres
    have lt:=of_decide_eq_true hlt
    let money:=fun t=> (DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price bare p.model w t).getD 0
    have each (t:Tile) (h:t∈tiles p.model):DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price bare p.model w t=some (money t):=by
      have has:=present t h
      cases g:DiskCovering.N30.Lower.B17.FullStars.FullStarLookup.price bare p.model w t <;> simp [money,g] at *
    have T:=DeepGeometry.Flux.DeepFlux.chart M P hk two p whole (Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole) placed
    have C:=DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.inner_upper M P hk two p T bare w money each
    have no (t:Tile):DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.interfaceCost M P hk two p bare w t=0:=by simp [DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.interfaceCost,bare]
    simp only [no,Finset.sum_const_zero,add_zero] at C
    have outer:=boundary M P hk two p whole hm hb none w H rates valid
    have min:=DiskCovering.N30.Lower.B17.FullStars.FullStarModel.lower M P hk two hm hb whole p lim placed w H bare
      (List.all_eq_true.mp checked bare (by simp))
    have dis:Disjoint (layer D (Q D) 3) (layer D (Q D) 2):=by
      apply Finset.disjoint_left.mpr;intro f a b
      have h:=(Finset.mem_filter.mp a).2;have l:=(Finset.mem_filter.mp b).2;omega
    have physical:=Classification.B17Profile.Outer.SeventeenProfile.layers D (bill M P hk two p bare w)
    rw [DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.joint,Finset.sum_union dis] at C
    simp only [show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp none,Finset.sum_empty,zero_add] at physical
    have R:(required bare p.model w:ℝ)≤((bare.flux/100000:ℝ)+(bare.turn/100000:ℝ)+∑i:Fin 13,(Fee bare (key p.model w i)/100000:ℝ))*(2*Real.pi):=by
      have part:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lower_price (Fee bare (key p.model w i)))
      have rest:=lower_price (bare.turn+bare.flux)
      simp only [required,Rat.cast_add,Rat.cast_sum,Int.cast_add,add_div,add_mul,Finset.sum_mul] at *
      linarith only [part,rest]
    have exactBudget:(((∑t∈tiles p.model,money t:ℤ):ℝ)/Faces.FullFaceGrid.den)+
        (∑j:Whole.Eleven.ElevenGraph.Rim,(widthAt w j:ℝ)*(rates (key p.model w (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId j)):ℝ))<(required bare p.model w:ℝ):=by
      have hq := (Rat.cast_lt (K:=ℝ)).mpr lt
      simpa only [money,Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,
        ←Finset.sum_div,←Int.cast_sum] using hq
    have base:((bare.flux/100000:ℝ)+(bare.turn/100000:ℝ)+∑i:Fin 13,(Fee bare (key p.model w i)/100000:ℝ))*(2*Real.pi)≤
        (∑f:M.diagram.Face,bill M P hk two p bare w f)+∑j,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (bare.turn/100000:ℝ) j:=by
      unfold FullStarCoreLedger.bill
      have hname : (fun j : Fin 13 => coord M P hk two p (lift j)) = Whole.Eleven.ElevenCatalog.name M P hk two p ∘ Unmarked.ZeroTaxOriginal.decode := by
        funext j; exact DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name M P hk two p j
      simpa only [hname] using min
    linarith only [R,base,physical,C,outer,exactBudget]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarZero
