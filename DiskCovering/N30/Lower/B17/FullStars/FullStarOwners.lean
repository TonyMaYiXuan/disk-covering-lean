module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarInterior
public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarOwners
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarModel DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Classification.BoundaryFacePrices Classification.ShortCaps B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.EighteenFan.OuterPairs B18.Caps.Quad.B18Actual.QuadLedger
open scoped BigOperators Classical
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "v" => coord M P hk two p

private theorem inner_names : Function.Injective (fun i:Fin 13=>v (lift i)):=by
  intro i j eq
  dsimp only at eq
  rw [DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name M P hk two p i,DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name M P hk two p j] at eq
  have inj:Function.Injective (Whole.Eleven.ElevenCatalog.name M P hk two p):=(Whole.Eleven.ElevenGraph.distinct M P hk two).comp p.vertices.injective
  exact (by decide +kernel : Function.Injective Unmarked.ZeroTaxOriginal.decode) (inj eq)

private theorem belongs (i:Fin 13):v (lift i)∈Q D:=by
  rw [DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name];exact Whole.Eleven.ElevenGraph.owned M P hk two _

def shellId (j:Whole.Eleven.ElevenGraph.Rim):Fin 13:=Fin.castAdd 2 j

theorem shell (j:Whole.Eleven.ElevenGraph.Rim):v (lift (shellId j))=P.vertex (Whole.Eleven.ElevenWord.receiver hk p j):=by
  rw [show lift (shellId j)=shellIndex j from (by decide +kernel : ∀j:Whole.Eleven.ElevenGraph.Rim,lift (shellId j)=shellIndex j) j]
  exact DeepGeometry.Flux.DeepFlux.shell_name M P hk two p j

/-- On a true mixed face the thirteen-star sum has only its actual shell term. -/
theorem face_formula (r:Rate) (w:Code) (i:Fin 13) (f:M.diagram.Face) (one:f∈layer D (Q D) 1)
    (hit:v (lift i)∈f.val):
    let R:=parameters r (key p.model w i)
    bill M P hk two p r w f=(R.w:ℝ)*area f upperRadius+(R.a:ℝ)*angleAt (v (lift i)) f+
      (R.b:ℝ)*4*(normalizedChord D upperRadius (Q D) f)^2:=by
  let d:=normalizedChord D upperRadius (Q D) f
  have card:(f.val∩Q D).card=1:=(Finset.mem_filter.mp one).2
  have inter:f.val∩Q D={v (lift i)}:=by
    obtain ⟨z,eq⟩:=Finset.card_eq_one.mp card
    have only:v (lift i)=z:=Finset.mem_singleton.mp (eq ▸ Finset.mem_inter.mpr ⟨hit,belongs M P hk two p i⟩)
    simpa only [only] using eq
  have unique (j:Fin 13) (h:v (lift j)∈f.val):j=i:=inner_names M P hk two p (Finset.mem_singleton.mp
    (inter ▸ Finset.mem_inter.mpr ⟨h,belongs M P hk two p j⟩))
  have single:singleLabel D card=v (lift i):=by
    have e:=(Finset.card_eq_one.mp card).choose_spec
    exact (Finset.singleton_inj.mp (inter.symm.trans e)).symm
  have sq:DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.side D (v (lift i)) f=4*d^2:=by
    dsimp only [d,normalizedChord,DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.side]
    rw [dite_eq_left card,dite_eq_left hit]
    have hlen : ∀ (u : Fin M.diagram.m) (hu : u ∈ f.val), u = v (lift i) →
        oppositeLength ⟨f, hu⟩ = oppositeLength ⟨f, hit⟩ := by
      rintro u hu rfl; rfl
    rw [hlen _ _ single]
    ring
  have sectorEq:sector D (Q D) f=angleAt (v (lift i)) f:=by rw [sector_on,inter,Finset.sum_singleton]
  have other:f∉layer D (Q D) 2:=fun h=>by have h':(f.val∩Q D).card=2:=(Finset.mem_filter.mp h).2;omega
  unfold FullStarCoreLedger.bill DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.faceCost
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn,ite_eq_left one,ite_eq_right other,sub_zero,sectorEq,
      DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,ite_eq_left hit,sq]
    dsimp only [DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters,d]
    push_cast
    ring
  · intro j _ ne;simp only [DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,ite_eq_right (fun h=>ne (unique j h))]
  · simp

/-- A mixed one-inner face has exactly one of the thirteen original stars. Its opposite side
is the physical owner chord. The other twelve stars give zero on this face. -/
theorem face_bound (r:Rate) (w:Code) (i:Fin 13) (f:M.diagram.Face) (one:f∈layer D (Q D) 1)
    (hit:v (lift i)∈f.val) (wp:0<(parameters r (key p.model w i)).w):
    bill M P hk two p r w f≤DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (parameters r (key p.model w i))
      (normalizedChord D upperRadius (Q D) f):=by
  let k:=key p.model w i;let R:=parameters r k
  let d:=normalizedChord D upperRadius (Q D) f
  have card:(f.val∩Q D).card=1:=(Finset.mem_filter.mp one).2
  have inter:f.val∩Q D={v (lift i)}:=by
    obtain ⟨z,eq⟩:=Finset.card_eq_one.mp card
    have only:v (lift i)=z:=Finset.mem_singleton.mp (eq ▸ Finset.mem_inter.mpr ⟨hit,belongs M P hk two p i⟩)
    simpa only [only] using eq
  have unique (j:Fin 13) (h:v (lift j)∈f.val):j=i:=inner_names M P hk two p (Finset.mem_singleton.mp
    (inter ▸ Finset.mem_inter.mpr ⟨h,belongs M P hk two p j⟩))
  have single:singleLabel D card=v (lift i):=by
    have e:=(Finset.card_eq_one.mp card).choose_spec
    exact (Finset.singleton_inj.mp (inter.symm.trans e)).symm
  have sq:DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.side D (v (lift i)) f=4*d^2:=by
    dsimp only [d,normalizedChord,DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.side]
    rw [dite_eq_left card,dite_eq_left hit]
    have hlen : ∀ (u : Fin M.diagram.m) (hu : u ∈ f.val), u = v (lift i) →
        oppositeLength ⟨f, hu⟩ = oppositeLength ⟨f, hit⟩ := by
      rintro u hu rfl; rfl
    rw [hlen _ _ single]
    ring
  have sectorEq:sector D (Q D) f=angleAt (v (lift i)) f:=by rw [sector_on,inter,Finset.sum_singleton]
  have other:f∉layer D (Q D) 2:=fun h=>by have h':(f.val∩Q D).card=2:=(Finset.mem_filter.mp h).2;omega
  have hR:0<(R.w:ℝ):=Rat.cast_pos.mpr wp
  have pay:=one_face D ((R.a:ℝ)/(R.w:ℝ)) (by norm_num [upperRadius,upperRadiusQ])
    (M.diagram.rho_lt.trans radius_lt_upperRadius).le one
  rw [sectorEq] at pay
  have paid:=mul_le_mul_of_nonneg_left pay hR.le
  have cut:(R.w:ℝ)*((R.a:ℝ)/(R.w:ℝ))=R.a:=by field_simp
  simp only [mul_add,←mul_assoc,cut] at paid
  unfold FullStarCoreLedger.bill DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.faceCost
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn,ite_eq_left one,ite_eq_right other,sub_zero,sectorEq,
      DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,ite_eq_left hit,sq]
    dsimp only [DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound,R,parameters,k] at paid ⊢
    push_cast at paid ⊢
    linarith only [paid]
  · intro j _ ne;simp only [DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,ite_eq_right (fun h=>ne (unique j h))]
  · simp

theorem owner (r:Rate) (w:Code) (j:Fin M.diagram.B) (i:Fin 13) (one:Classification.BoundaryFacePrices.face D j∈layer D (Q D) 1)
    (hit:v (lift i)∈(Classification.BoundaryFacePrices.face D j).val) (cost:ℚ) (yes:checkAll r (key p.model w i) cost=true):
    bill M P hk two p r w (Classification.BoundaryFacePrices.face D j)+DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) j≤(cost:ℝ):=by
  have pw:0<(parameters r (key p.model w i)).w:=(of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1).1
  have face:=face_bound M P hk two p r w i _ one hit pw
  obtain ⟨a,b,ne⟩:=boundary_labels D j
  rw [chord_of_pair D (Finset.mem_filter.mp one).2 ne a b (out D _) (out D _) upperRadius] at face
  have original:=DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.original (Classification.B17Profile.Switch.SeventeenProfile.physical D j (M.diagram.rho_lt.trans radius_lt_upperRadius)).some r _ cost yes
  have hturn : ((parameters r (key p.model w i)).turn : ℝ) = (r.turn / 100000 : ℝ) := by
    dsimp [parameters]; push_cast; rfl
  change ((parameters r (key p.model w i)).turn : ℝ)*edgeTurn D j-wedge D j+
    DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (parameters r (key p.model w i)) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)≤cost at original
  rw [hturn] at original
  change bill M P hk two p r w _≤DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (parameters r (key p.model w i)) (Classification.B17Profile.Switch.SeventeenProfile.chord D j) at face
  unfold DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost
  linarith only [original,face]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarOwners
