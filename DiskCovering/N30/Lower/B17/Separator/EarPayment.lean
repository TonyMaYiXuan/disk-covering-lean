module

public import DiskCovering.N30.Lower.B17.Separator.EarFaces

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Separator
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi
open Classification.ShortSeparator (path point)
open B16.StarFaceGeometry Classification.BoundaryFacePrices
open Classification.ShortCaps hiding capFaces capChain coefficients cap_edge outsideFaces outside_flux remaining_turn
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {span : MixedSpan D} (A : Mothers.OneEar.Cut D span)

def unit : ℝ:=2*upperRadius^2

theorem tag_price (T : Tag D) (hU : D.rho<upperRadius) :
    unit*9.25*(edgeTurn D T.i+edgeTurn D (N D T.i))+
      faceFlux D T.x.val+faceFlux D (face D T.i) ≤ edgeCross D T.i+edgeCross D (N D T.i)+2*(unit*1.83):=by
  let j:=T.i;let l:=N D j;let k:=N D l
  let t:=edgeTurn D j+edgeTurn D l
  let C:=cross (D.center (O D j)) (D.center (O D k))
  have cover:=Classification.OwnerTriangle.chord D j hU T.x.val T.link.endpoints.1 T.link.endpoints.2
  change 0≤t ∧ t≤(Classification.OwnerTriangle.width:ℝ) ∧ (Classification.OwnerTriangle.chordRate:ℝ)*t≤C at cover
  have amt : 0≤unit*9.25-(Classification.OwnerTriangle.chordRate:ℝ):=by norm_num [unit,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadius,upperRadiusQ]
  have check : (unit*9.25-(Classification.OwnerTriangle.chordRate:ℝ))*(Classification.OwnerTriangle.width:ℝ)+(Classification.AngleSupport.charge:ℝ)≤2*(unit*1.83):=by
    norm_num [unit,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ,upperRadius,Classification.AngleSupport.charge]
  have fee:=Classification.ShortCaps.face_charge_le D hU T.x.val
  have cap:=ear_identity D T.link
  have original :=Classification.OwnerAreaBudget.face_flux_eq D (face D j)
  have scale : faceFlux D (face D j)=unit*area (face D j) upperRadius:=by
    rw [show faceFlux D (face D j)=_ from original];unfold area unit
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  rw [scale]
  change faceFlux D T.x.val≤_ at fee
  change unit*9.25*t+faceFlux D T.x.val+unit*area (face D T.i) upperRadius≤_+_+_
  change unit*area (face D T.i) upperRadius=edgeCross D T.i+edgeCross D (N D T.i)-C at cap
  linarith only [fee,cap,check,cover.2.2,mul_le_mul_of_nonneg_left cover.2.1 amt]

theorem pair_price (hU : D.rho<upperRadius) :
    unit*9.25*(edgeTurn D A.i+edgeTurn D (N D A.i))+
      faceFlux D A.x.val+faceFlux D (face D A.i) ≤ edgeCross D A.i+edgeCross D (N D A.i)+2*(unit*1.83):=tag_price D (ofOne D A) hU

theorem price_arc {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) (hk : k≤D.B) (hU : D.rho<upperRadius) :
    let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
    (∑ j∈E,(unit*9.25*edgeTurn D j+faceFlux D (selected D A j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83):=by
  let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
  let B:=fun j=>unit*9.25*edgeTurn D j+faceFlux D (selected D A j)-edgeCross D j
  let c:=unit*1.83
  change (∑j∈E,B j)≤(E.card:ℝ)*c
  have small (j : Fin D.B) (miss : j≠A.i) : B j≤c:=by
    have pay:=switch_payment D Classification.ThreeEdge.Price.boundaryTariff rfl (by norm_num [Classification.ThreeEdge.Price.boundaryTariff]) Classification.ThreeEdge.Price.paid_switch hU j
    have price : unit*9.25*edgeTurn D j≤edgeCross D j-faceFlux D (face D j)+c:=by
      convert pay using 1 <;> norm_num [Classification.ThreeEdge.Price.boundaryTariff,unit,c]
    dsimp only [B];rw [selected,ite_eq_right miss];linarith only [price]
  have ordinary (S : Finset (Fin D.B)) (none : A.i∉S) : (∑j∈S,B j)≤(S.card:ℝ)*c:=by
    have h:=Finset.sum_le_sum (s:=S) (fun j hj=>small j (fun e=>none (e ▸ hj)))
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
  by_cases inE : A.i∈E
  · have other : N D A.i∈E:=by
      apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
      intro inner
      have h:=(boundary_face_side D P hk _).mpr inner
      rw [A.link.same] at h
      exact (Finset.mem_sdiff.mp inE).2 ((boundary_face_side D P hk _).mp h)
    have ne : A.i≠N D A.i:=fun h=>(boundary_labels D A.i).2.2 (congrArg (O D) h)
    let T:=({A.i,N D A.i}:Finset (Fin D.B))
    have sub : T⊆E:=Finset.insert_subset inE (Finset.singleton_subset_iff.mpr other)
    have rest:=ordinary (E\T) (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _))
    have sum:=Finset.sum_sdiff sub (f:=B)
    dsimp only [T] at sum; rw [Finset.sum_pair ne] at sum
    have card:=Finset.card_sdiff_add_card_eq_card sub
    dsimp only [T] at card; rw [Finset.card_pair ne] at card
    have num : (((E\T).card:ℝ)+2)=(E.card:ℝ):=by exact_mod_cast card
    have first : B A.i+B (N D A.i)≤2*c:=by
      dsimp only [B,c];rw [selected,ite_eq_left rfl,selected,ite_eq_right ne.symm,A.link.same]
      linarith only [pair_price D A hU]
    linarith only [rest,first,sum,congrArg (fun x : ℝ=>x*c) num]
  · exact ordinary E inE

end
end DiskCovering.N30.Lower.B17.Separator
