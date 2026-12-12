module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen
public import DiskCovering.N30.Lower.Classification.ThreeEdge.SharedRows
public import DiskCovering.N30.Lower.Classification.ThreeEdge.BoundaryBudget
public import DiskCovering.N30.Lower.Classification.ThreeEdge.ShellCut

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N30.Lower.Classification.ShortSeparator (path point)
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem no_ears_injective (empty : ears D=0) : Function.Injective (face D) := by
  apply injective_without_owner_face
  intro f
  by_contra! bad
  have dis : f.val∩Q D=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    obtain ⟨fm,iq⟩:=Finset.mem_inter.mp hz
    exact mem_interiorSites.mp iq (bad z fm))
  have inc : f∈layer D (Q D) 0:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [dis,Finset.card_empty]⟩
  exact (Finset.notMem_empty _ ((Finset.card_eq_zero.mp empty) ▸ inc))

/-- The same two priced endpoints and all distinct outside edge faces support
any checked complementary-area row. -/
theorem residual_of_boundary_bill {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (bCount chargeLeft : ℕ) (_hb : D.B=bCount) 
    (hU : D.rho<upperRadius) (h0 : 1≤k) (hk : k≤9) (_proper : k<bCount)
    (cert : Price.check (Price.sharedAt bCount k chargeLeft) 17 0 2=true)
    (bill : let l:=bCount-k
      (2*upperRadius^2)*9.25*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k))+
        cross (point D i 0) (D.center P.p)+cross (D.center P.p) (D.center P.s)+cross (D.center P.s) (point D i k)≤
      (l:ℝ)*(2*upperRadius^2*1.83)+(((outsideFaces D P).card-l:ℕ):ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)) :
    bCount-k+chargeLeft<(outsideFaces D P).card := by
  let l:=bCount-k
  let a:=point D i 0
  let b:=point D i k
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let K:=cutArea a (D.center P.p) (D.center P.s) b
  have geo:=physical_price D P.toChain hU ⟨h0,by omega⟩ (Price.sharedAt bCount k chargeLeft) rfl
  have dn:=(footprint D P.toChain hU ⟨h0,by omega⟩).1
  have angle:=endpoint_angle D P.toChain hU
  change |d|<2 at angle
  have positive : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have m0 : 0≤(Price.sharedAt bCount k chargeLeft).slope:=by norm_num [Price.sharedAt,upperRadiusQ]
  have cut : -2*K<((Price.sharedAt bCount k chargeLeft).loss:ℝ)-((Price.sharedAt bCount k chargeLeft).slope:ℝ)*d+cross a b:=
    Price.sound geo m0 17 cert (by decide) (by decide) (by simpa using dn) (by simpa using (abs_lt.mp angle).2.le)
  have budget:=bill
  let c:=2*upperRadius^2
  have c0 : 0≤c:=by dsimp [c]; positivity
  have scale : (DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)=c*1.3:=by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,c,upperRadius,upperRadiusQ]
  have slope : ((Price.sharedAt bCount k chargeLeft).slope:ℝ)=c*9.25:=by simp [Price.sharedAt,c,upperRadius]
  have loss : ((Price.sharedAt bCount k chargeLeft).loss:ℝ)=c*(9.25*(2*3.141592)-(l:ℝ)*1.83-(chargeLeft:ℝ)*1.3):=by
    simp [Price.sharedAt,c,upperRadius,l]
  rw [slope,loss] at cut
  change c*9.25*(2*Real.pi-d)+cross a (D.center P.p)+cross (D.center P.p) (D.center P.s)+
    cross (D.center P.s) b≤(l:ℝ)*(c*1.83)+(((outsideFaces D P).card-l:ℕ):ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) at budget
  by_contra! low
  have nr : (((outsideFaces D P).card-l:ℕ):ℝ)≤(chargeLeft:ℝ):=by exact_mod_cast (show (outsideFaces D P).card-l≤chargeLeft by omega)
  have upper:=mul_le_mul_of_nonneg_right nr (show 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) by rw [scale]; positivity)
  rw [scale] at budget upper
  have pi:=mul_le_mul_of_nonneg_left (show 3.141592≤Real.pi by linarith only [Real.pi_gt_d6]) c0
  dsimp only [K,cutArea] at cut
  linarith only [cut,budget,upper,pi]

theorem shared_residual {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (bCount chargeLeft : ℕ) (hb : D.B=bCount) (inj : Function.Injective (face D))
    (hU : D.rho<upperRadius) (h0 : 1≤k) (hk : k≤9) (proper : k<bCount)
    (cert : Price.check (Price.sharedAt bCount k chargeLeft) 17 0 2=true) :
    bCount-k+chargeLeft<(outsideFaces D P).card := by
  apply residual_of_boundary_bill D P bCount chargeLeft hb hU h0 hk proper cert
  let l:=bCount-k
  apply outside_boundary_budget D P (l:=l) (by omega) h0 (by omega) hk inj hU
  intro j
  convert switch_payment D Price.boundaryTariff rfl (by norm_num [Price.boundaryTariff]) Price.paid_switch hU j using 1 <;>
    norm_num [Price.boundaryTariff]

theorem seventeen_residual {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (hb : D.B=17) (inj : Function.Injective (face D)) (hU : D.rho<upperRadius)
    (h0 : 1≤k) (hk : k≤7) : 34-k<(outsideFaces D P).card := by
  let j : Fin 7:=⟨k-1,by omega⟩
  have sj : j.val+1=k:=by dsimp [j];omega
  have cert:=Price.shared_checked j
  rw [sj] at cert
  have bound:=shared_residual D P 17 17 hb inj hU h0 (by omega) (by omega) cert
  omega

theorem eighteen_residual {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (hb : D.B=18) (inj : Function.Injective (face D)) (hU : D.rho<upperRadius)
    (h0 : 1≤k) (hk : k≤8) : 33-k<(outsideFaces D P).card := by
  let j : Fin 8:=⟨k-1,by omega⟩
  have sj : j.val+1=k:=by dsimp [j];omega
  have cert:=Price.eighteen_checked j
  rw [sj] at cert
  have bound:=shared_residual D P 18 15 hb inj hU h0 (by omega) (by omega) cert
  omega

/-- A true long shell chord cannot occur on the ten-shell B17/29 original rim. -/
theorem seventeen_no_long {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (size : P.size=10) {i j : Fin P.size} (apart : Apart i j) :
    ¬VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex j) := by
  intro adj
  let D:=M.diagram
  obtain ⟨T,nine|ten⟩:=B17Profile.Outer.SeventeenProfile.classified M hm hb
  · have eq:=P.size_eq_shell_card.trans T.size_eq_shell_card.symm
    have nineSize:=nine.1; omega
  have inj:=no_ears_injective D ten.2.2.1
  have whole:=(B17Profile.SeventeenProfile.physical M hm hb).1
  obtain ⟨v,k,C,k0,k9,span,counts⟩:=cut_of_chord M P whole (by omega) apart adj
  have c:=seventeen_residual D C hb inj (D.rho_lt.trans radius_lt_upperRadius) k0 (by omega)
  have total : (outsideFaces D C).card+(capFaces D C).card=D.faces.card:=by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have all:=(diagram_faces D).2
  dsimp only [D] at c total all
  omega

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
