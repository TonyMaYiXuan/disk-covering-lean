module

public import DiskCovering.N30.Lower.B18.K10.Stars.Owners
public import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open B15.PositiveCells.ShellFan Classification.EighteenFan.OuterPairs
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17.FullStars.FullStarRates
open scoped BigOperators Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole

def receiver (f : ↥(layer D (Q D) 1)) : Fin 10 := (((entries M T.P T.whole).symm f).1).cast T.ten
theorem receives (hb : M.diagram.B=18) (f : ↥(layer D (Q D) 1)) :
    interpret M T.P T.ten hb T.x T.y (shell (receiver M T f))∈f.val.val:=by
  let e:=entries M T.P T.whole
  let p:=e.symm f
  have faceEq:atom M T.P T.whole p.1 p.2=f.val:=congrArg Subtype.val (e.apply_symm_apply f)
  have member:T.P.vertex p.1∈(atom M T.P T.whole p.1 p.2).val:=by rw [(atom_incidence M T.P T.whole p.1 p.2).1];simp
  simpa [receiver,e,p,interpret,Bare.B18Actual.BareGrammar.label,shell,DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site,←faceEq] using member

theorem collect (price : Fin 10→ℝ) :
    (∑f : ↥(layer D (Q D) 1),price (receiver M T f))=∑i : Fin 10,(((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i:ℝ)*price i:=by
  let e:=entries M T.P T.whole
  have eq:=Equiv.sum_comp e (fun f=>price (receiver M T f))
  rw [←eq]
  have atPort (p : Port M T.P T.whole) : receiver M T (e p)=p.1.cast T.ten:=by simp [receiver,e]
  simp_rw [atPort]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have turn:=Equiv.sum_comp (finCongr T.ten.symm) (fun i=>
    (B15.PositiveCells.ShellFan.width M T.P T.whole i:ℝ)*price (i.cast T.ten))
  simpa [DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord,shellIdx] using turn.symm

theorem zero (hb : M.diagram.B=18) (none : ears D=0) (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)
    (k : Fin 10→B17.FullStars.FullStarPolygon.Key) (fee : Fin 10→ℚ)
    (fit : ∀i,q (.inl i)=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.tariff r (k i))
    (ok : ∀i,B17.FullStars.FullStarSwitch.checkAll r (k i) (fee i)=true) :
    (∑f∈layer D (Q D) 1,faceCost M T hb q (r.flux/100000) f)+∑i,B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) i≤
      ∑j : Fin 10,(((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) j:ℝ)*(fee j:ℝ):=by
  have image:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear_span D (mixed_span M T.P T.whole T.ears_max) none
  let fix (i : Fin M.diagram.B) : ↥(layer D (Q D) 1):=⟨Classification.BoundaryFacePrices.face D i,image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let e : Fin M.diagram.B≃↥(layer D (Q D) 1):=Equiv.ofBijective fix ⟨fun i j eq=>
    Classification.ThreeEdge.no_ears_injective D none (congrArg Subtype.val eq),by
    rintro ⟨f,used⟩;rw [←image] at used
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp used;exact ⟨i,Subtype.ext eq⟩⟩
  let cost:=fun f : M.diagram.Face=>faceCost M T hb q (r.flux/100000) f
  let price:=fun i : Fin 10=>(fee i:ℝ)
  have atOwner (j : Fin M.diagram.B) : cost (e j).val+B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) j≤
      price (receiver M T (e j)):=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.ordinary M T hb q r _ _ (fit _) j (e j).property
        (receives M T hb (e j)) _ (ok _)
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>atOwner j)
  rw [Finset.sum_add_distrib,Equiv.sum_comp e (fun f=>cost f.val),
    Equiv.sum_comp e (fun f=>price (receiver M T f)),collect M T price] at all
  simpa only [cost,price,Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) cost] using all
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBoundary
