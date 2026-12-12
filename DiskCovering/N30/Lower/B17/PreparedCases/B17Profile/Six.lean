module

public import DiskCovering.N30.Lower.Classification.B17Profile.Six.Canonical
public import DiskCovering.N30.Lower.Classification.TwoFanRoleData
public import DiskCovering.N30.Lower.Classification.ThreeFan.Domain

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B17Profile.Classification.SeventeenProfile.Six
open DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile (Regular boundaryIndex junction run)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (vsmul)
open DiskCovering.Geometry.Radial (sqDist_vsmul)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.ThreeFan DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.TwoFanRoleData
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices DiskCovering.N30.Lower.Classification.PhysicalRim Energy.Graph.Exact.CyclicAngleTransport DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {size : P.size=9}
variable (H : Regular M P size)

def siteAt (v : Fin 12) : Fin M.diagram.m :=
  if h : v.val<9 then vertex P size H.base ⟨v.val,h⟩ else H.site ⟨v.val-9,by omega⟩

private theorem shell_at (i : Fin 9) : siteAt H (DiskCovering.N30.Lower.Classification.ThreeFan.shell i)=vertex P size H.base i:=by
  simp [siteAt,DiskCovering.N30.Lower.Classification.ThreeFan.shell,i.isLt]
private theorem deep_at (i : Fin 3) : siteAt H (DiskCovering.N30.Lower.Classification.ThreeFan.deep i)=H.site i:=by
  simp [siteAt,DiskCovering.N30.Lower.Classification.ThreeFan.deep]

private theorem faces (j : Fin 13) : ∃ f : M.diagram.Face,∀ k,siteAt H (DiskCovering.N30.Lower.Classification.ThreeFan.face j k)∈f.val := by
  by_cases hj : j.val<9
  · let i : Fin 9:=⟨j.val,hj⟩
    refine ⟨P.insideFace (index size H.base i),?_⟩
    intro k
    rw [H.rim]
    fin_cases k <;> simp [DiskCovering.N30.Lower.Classification.ThreeFan.face,hj,deep_at,shell_at,i,run]
  by_cases hj' : j.val<12
  · let i : Fin 3:=⟨j.val-9,by omega⟩
    obtain ⟨f,hf⟩:=H.junction i
    refine ⟨f,?_⟩
    intro k; rw [hf]
    fin_cases k <;> simp [DiskCovering.N30.Lower.Classification.ThreeFan.face,hj,hj',deep_at,shell_at,i,boundaryIndex]
  · obtain ⟨f,hf,_⟩:=H.central
    refine ⟨f,?_⟩
    intro k; rw [hf]; fin_cases k <;> simp [DiskCovering.N30.Lower.Classification.ThreeFan.face,hj,hj',deep_at]

def point (F : Fin 13→M.diagram.Face) (v : Fin 34) : Point :=
  if h : v.val<9 then raw P size H.base ⟨v.val,h⟩
  else if k : v.val<21 then M.diagram.center (siteAt H ⟨v.val-9,by omega⟩)
  else M.diagram.witness (F ⟨v.val-21,by omega⟩)

private theorem anchor_at (F : Fin 13→M.diagram.Face) (i : Fin 9) :
    point H F (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i)=raw P size H.base i := by simp [point,DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode,i.isLt]

private theorem center_at (F : Fin 13→M.diagram.Face) (v : Fin 12) :
    point H F (DiskCovering.N30.Lower.Classification.ThreeFan.siteNode v)=M.diagram.center (siteAt H v) := by
  simp [point,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode,show ¬9+v.val<9 by omega,show 9+v.val<21 by omega]

private theorem witness_at (F : Fin 13→M.diagram.Face) (j : Fin 13) :
    point H F (DiskCovering.N30.Lower.Classification.ThreeFan.faceNode j)=M.diagram.witness (F j) := by
  simp [point,DiskCovering.N30.Lower.Classification.ThreeFan.faceNode,show ¬21+j.val<9 by omega,show ¬21+j.val<21 by omega]

include H in
theorem metric_of_included (included : deepSites M.diagram.center⊆originalBlock M.root)
    (hb : M.diagram.B=17) : Nonempty DiskCovering.N30.Lower.Classification.ThreeFan.Metric := by
  let D:=M.diagram
  let b:=H.base
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hw:=signed_carrier_winding D M.root hU included P
  choose F marking using faces H
  let z:=fun v : Fin 34=>vsmul (Q:ℝ) (point H F v)
  let G:=gap P size b
  let E:=DiskCovering.N30.Lower.Classification.TwoFanRoleData.t D P size b
  obtain ⟨r,C⟩:=encode (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.reindex P size b
    (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.physical P size hU (by omega) hw))
  let A:=amount D P size b r
  have S:=physical_of_coding D P size b hU (by dsimp only [D]; omega) hw C
  obtain ⟨φ,phases⟩:=raw_phases P size b hU
  refine ⟨⟨r,A,G,E,z,φ,?_,?_,(angular_data P size b hU hw).2.1,S.angles,?_,S.bounds,?_,S.load_le,S.repeated_budget⟩⟩
  · intro i
    dsimp only [z]
    rw [anchor_at,phases]
    ext <;> dsimp [E,b,DiskCovering.N30.Lower.Classification.TwoFanRoleData.t,excess,sizeAt,vsmul,polarPoint,raw,G] <;> ring
  · intro e
    have scale {u v : Point} (h : sqDist u v≤D.rho^2) : sqDist (vsmul (Q:ℝ) u) (vsmul (Q:ℝ) v)≤1:=by
      rw [sqDist_vsmul]
      have H:=mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)) (sq_nonneg (Q:ℝ))
      rwa [←mul_pow,scale_identity,one_pow] at H
    apply scale
    by_cases hn : e.val<18
    · let i : Fin 9:=⟨e.val/2,by omega⟩
      by_cases even : e.val%2=0
      · have eq : DiskCovering.N30.Lower.Classification.ThreeFan.rod e=(DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (DiskCovering.N30.Lower.Classification.ThreeFan.shell i)):=by simp [DiskCovering.N30.Lower.Classification.ThreeFan.rod,hn,even,i,DiskCovering.N30.Lower.Classification.ThreeFan.shellNode,DiskCovering.N30.Lower.Classification.ThreeFan.shell,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode]
        rw [eq,anchor_at,center_at,shell_at]
        exact (carrier_rods D P _).1
      · have eq : DiskCovering.N30.Lower.Classification.ThreeFan.rod e=(DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (DiskCovering.N30.Lower.Classification.ThreeFan.shell (finRotate 9 i))):=by simp [DiskCovering.N30.Lower.Classification.ThreeFan.rod,hn,even,i,DiskCovering.N30.Lower.Classification.ThreeFan.shellNode,DiskCovering.N30.Lower.Classification.ThreeFan.shell,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode]
        rw [eq,anchor_at,center_at,shell_at]
        simp only [vertex,index_next]
        exact (carrier_rods D P _).2.1
    · let j : Fin 13:=⟨(e.val-18)/3,by omega⟩
      let k : Fin 3:=⟨(e.val-18)%3,by omega⟩
      have eq : DiskCovering.N30.Lower.Classification.ThreeFan.rod e=(DiskCovering.N30.Lower.Classification.ThreeFan.faceNode j,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (DiskCovering.N30.Lower.Classification.ThreeFan.face j k)):=by simp only [DiskCovering.N30.Lower.Classification.ThreeFan.rod,dite_eq_right hn]; rfl
      rw [eq,witness_at,center_at]
      exact D.witness_rods (F j) (marking j k)
  · intro i
    have price:=DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile.short_price P hU (index size b i)
    have id : next i=finRotate 9 i:=by fin_cases i <;> rfl
    simp only [G,gap,raw,index_next,A,amount_rep D P size b C,id]
    simpa only [DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile.mass,aperture] using price
  · let Z:=(active r).image (DiskCovering.N30.Lower.Classification.TwoFanRoleData.site D P size b)
    have card : Z.card=(if r=0 then 9 else 8):=by
      dsimp only [Z,D]
      rw [Finset.card_image_of_injOn (show Set.InjOn (DiskCovering.N30.Lower.Classification.TwoFanRoleData.site M.diagram P size b) (active r) from C.injective)]
      have table : ∀ j : Fin 10,(active j).card=if j=0 then 9 else 8:=by decide +kernel
      exact table r
    have sum : (∑ i,A i)=∑ j∈Z,D.halfArc j:=by
      rw [show Z=(active r).image (DiskCovering.N30.Lower.Classification.TwoFanRoleData.site M.diagram P size b) from rfl,
        Finset.sum_image (show Set.InjOn (DiskCovering.N30.Lower.Classification.TwoFanRoleData.site M.diagram P size b) (active r) from C.injective)]
      simp only [A,amount,Finset.sum_ite_mem,Finset.univ_inter]
      dsimp only [D]
    rw [sum]
    have budget:=DiskCovering.N30.Lower.Classification.TwoFanFootprints.budget D hU Z
    have hB : (D.B:ℝ)=17:=by dsimp only [D]; exact_mod_cast hb
    rw [hB,card] at budget
    by_cases h : r=0 <;> simp only [h,ite_true,ite_false] at budget ⊢ <;> norm_num at budget ⊢ <;> linarith only [budget]

include H in
theorem metric (hm : M.diagram.m=29) (hb : M.diagram.B=17) : Nonempty DiskCovering.N30.Lower.Classification.ThreeFan.Metric := by
  apply metric_of_included H _ hb
  rw [(DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.physical M hm hb).1];exact Finset.sdiff_subset

end
end DiskCovering.N30.Lower.B17.PreparedCases.B17Profile.Classification.SeventeenProfile.Six
