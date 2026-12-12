module

public import DiskCovering.N30.Lower.B18.K10.Stars.Budget
public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open B17.FullStars B17.FullStars.FullStarRates B17.FullStars.FullStarSwitch
open scoped BigOperators Classical

def tariff (r : Rate) (k : B17.FullStars.FullStarPolygon.Key) : DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price:=⟨Fee r k,U r k,B r k⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y

theorem mixed (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (r : Rate) (k : B17.FullStars.FullStarPolygon.Key) (i : Interior)
    (installed : q i=tariff r k) (f : M.diagram.Face) (one : f∈layer D (Q D) 1) (hit : I (.inr i)∈f.val)
    (pos : 0<(parameters r k).w) :
    faceCost M T hb q (r.flux/100000) f≤B17.FullStars.FullStarSwitch.bound (parameters r k) (normalizedChord D upperRadius (Q D) f):=by
  let R:=parameters r k
  let d:=normalizedChord D upperRadius (Q D) f
  have card:(f.val∩Q D).card=1:=(Finset.mem_filter.mp one).2
  have inter:f.val∩Q D={I (.inr i)}:=by
    obtain ⟨z,e⟩:=Finset.card_eq_one.mp card
    have here:=Finset.mem_singleton.mp (e ▸ Finset.mem_inter.mpr ⟨hit,center_inside M T hb i⟩)
    simpa only [here] using e
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have unique (j : Interior) (h:I (.inr j)∈f.val):j=i:=Sum.inr.inj (inj (Finset.mem_singleton.mp
    (inter ▸ Finset.mem_inter.mpr ⟨h,center_inside M T hb j⟩)))
  have single:singleLabel D card=I (.inr i):=by
    have e:=(Finset.card_eq_one.mp card).choose_spec
    exact (Finset.singleton_inj.mp (inter.symm.trans e)).symm
  have sq:B17.FullStars.FullStarLedger.side D (I (.inr i)) f=4*d^2:=by
    dsimp only [d,normalizedChord,B17.FullStars.FullStarLedger.side]
    generalize I (.inr i) = s at hit single ⊢
    rw [dite_eq_left card,dite_eq_left hit]
    subst single
    ring
  have sec:sector D (Q D) f=angleAt (I (.inr i)) f:=by rw [sector_on,inter,Finset.sum_singleton]
  have other:f∉layer D (Q D) 2:=by
    intro h;have h':(f.val∩Q D).card=2:=(Finset.mem_filter.mp h).2;omega
  have positive:0<(R.w:ℝ):=Rat.cast_pos.mpr pos
  have price:=one_face D ((R.a:ℝ)/(R.w:ℝ)) (by norm_num [upperRadius,upperRadiusQ])
    (M.diagram.rho_lt.trans radius_lt_upperRadius).le one
  rw [sec] at price
  have high:=mul_le_mul_of_nonneg_left price positive.le
  have cancel:(R.w:ℝ)*((R.a:ℝ)/(R.w:ℝ))=R.a:=by field_simp
  simp only [mul_add,←mul_assoc,cancel] at high
  unfold faceCost
  rw [Finset.sum_eq_single i]
  · rw [B17.FullStars.FullStarAccount.turn,ite_eq_left one,ite_eq_right other,sub_zero,sec,B17.FullStars.FullStarLedger.line,ite_eq_left hit,sq,installed]
    dsimp only [B17.FullStars.FullStarSwitch.bound,tariff,R,parameters] at high ⊢
    push_cast at high ⊢
    linarith only [high]
  · intro j _ different;simp only [B17.FullStars.FullStarLedger.line,ite_eq_right (fun h=>different (unique j h))]
  · simp

theorem ordinary (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (r : Rate) (k : B17.FullStars.FullStarPolygon.Key) (i : Interior)
    (installed : q i=tariff r k) (j : Fin M.diagram.B) (one : Classification.BoundaryFacePrices.face D j∈layer D (Q D) 1)
    (hit : I (.inr i)∈(Classification.BoundaryFacePrices.face D j).val) (cost : ℚ)
    (ok : B17.FullStars.FullStarSwitch.checkAll r k cost=true) :
    faceCost M T hb q (r.flux/100000) (Classification.BoundaryFacePrices.face D j)+B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) j≤(cost:ℝ):=by
  have pos:0<(parameters r k).w:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have face:=mixed M T hb q r k i installed _ one hit pos
  obtain ⟨a,b,ne⟩:=boundary_labels D j
  rw [chord_of_pair D (Finset.mem_filter.mp one).2 ne a b (out D _) (out D _) upperRadius] at face
  have rate:=B17.FullStars.FullStarSwitch.original (Classification.B17Profile.Switch.SeventeenProfile.physical D j (M.diagram.rho_lt.trans radius_lt_upperRadius)).some r k cost ok
  have ht : ((parameters r k).turn : ℝ) = (r.turn : ℝ) / 100000 := by
    dsimp only [parameters]; push_cast; rfl
  dsimp only at rate
  rw [ht] at rate
  dsimp only [B17.FullStars.FullStarAccount.edgeCost,Caps.Quad.B18Actual.QuadLedger.norm,wedge,edgeTurn,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N] at face rate ⊢
  linarith only [rate,face]
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners
