module

public import DiskCovering.N28.Lower.Minimality.DeepBudget16
public import DiskCovering.N28.Lower.Minimality.FourFan16
public import DiskCovering.N28.Lower.B16.LowDegree.EarTip

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenCeiling
open Root (upperRadius upperRadiusQ)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Minimality.FiveStar Minimality.OwnerEdgeTax Minimality.TwoSideCapacity
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ}

theorem residual {β : Type} [Fintype β] (M : Frame d σ C) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) (ho : IsEmpty (OwnerFace d)) (G : β ↪ VoronoiFace d)
    (hG : ∀ j a,C.owner a∉(G j).val) : (∑ j,(A-value (G j)))<2*A+73/100 := by
  let E:=finCongr h16.symm
  let F : Fin 16 ↪ VoronoiFace d := ⟨fun j=>ordinary M (E j),(ordinary_inj M ho).comp E.injective⟩
  have hF (j : Fin 16) :
      (C.owner (E j),C.owner (C.next (E j)))∈sides (F j) := by
    apply boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ])
    · exact ordinary_pair M _ (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
    · exact ordinary_pair M _ (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  let e := finCongr h16.symm
  let z (i : Fin 16) := ownerZ C (e i)
  let map : Fin 16 ⊕ β → VoronoiFace d := Sum.elim F G
  have dis (i : Fin 16) (j : β) : F i≠G j := by
    intro he
    obtain ⟨_,_,hf,_,_,_,_,_⟩ := directed_edge_owners hn _ (hF i)
    exact hG j (e i) (he ▸ hf)
  have inj : Function.Injective map := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (F.injective he)
    · exact (dis i j he).elim
    · exact (dis j i he.symm).elim
    · exact congrArg Sum.inr (G.injective he)
  have X := excess hn (⟨map,inj⟩ : _ ↪ VoronoiFace d)
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h38 : (voronoiFaces d).card=38 := by have := face_count C hn hh; omega
  simp only [Fintype.sum_sum_type,Function.Embedding.coeFn_mk,map,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Fintype.card_sum,Fintype.card_fin,
    h38,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at X
  have rim (i : Fin 16) : value (F i)≤94094/100000+(13562/100000)*z i := by
    obtain ⟨x,y,hz,h4,hx,hy,hv⟩ := side_data hn (hF i)
    change 0 ≤ z i at hz
    change z i ≤ 4 at h4
    change x^2 ≤ z i at hx
    change y^2 ≤ 4*z i-(z i)^2 at hy
    have tx : 2*(149909/100000:ℝ)*x≤z i+(149909/100000:ℝ)^2 := by nlinarith only [hx,sq_nonneg (x-149909/100000)]
    have ty : 2*(124041/62500:ℝ)*y≤(4-2*(224727/100000:ℝ))*z i+(224727/100000:ℝ)^2+(124041/62500:ℝ)^2 := by
      nlinarith only [hy, sq_nonneg (z i-224727/100000), sq_nonneg (y-124041/62500)]
    rw [hv]; linarith only [hz,h4,tx,ty]
  have line (i : Fin 16) : (961601/100000)*delta C (e i) ≤ 1257/1000+
      ownerCost C (e i)-(13562/100000)*z i := by
    simpa [z,ownerCost,ownerZ,point] using Minimality.OwnerPrice16.price C hn (e i)
  have R := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rim i)
  have P := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => line i)
  have hw : (∑ i,DiskCovering.N28.Lower.Classification.OwnerJensen.edgeTurn C i)=1 := boundary_centers_turn_one C hn hh
  have turn : (∑ i,delta C i)=2*Real.pi := by simp only [delta,←Finset.mul_sum,hw,mul_one]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at R P
  rw [e.sum_comp (delta C),e.sum_comp (ownerCost C),turn,total C hn] at P
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have a : A≤129904/100000 := by
    have h : Real.sqrt 3≤1732051/1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    dsimp [A]; linarith only [h]
  norm_num only [Nat.cast_ofNat] at R P
  linarith only [X,R,P,a,Real.pi_gt_d6]

theorem ten (M : Frame d σ C) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) (ho : IsEmpty (OwnerFace d)) {z : Fin 28} (hz : z∈deepSites d) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card≤10 := by
  let G : IncidentFace d z ↪ VoronoiFace d:=⟨Subtype.val,Subtype.val_injective⟩
  have nz:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have dis (f : IncidentFace d z) (a : Fin C.count) : C.owner a∉(G f).val := by
    intro ha
    apply (Finset.mem_sdiff.mp hz).2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,C.owner a,C.owner_boundary a,
      fun e=>nz (e.symm ▸ C.owner_boundary a),f.val.witness,
      f.val.witness_mem hn.no_three_collinear _ f.property,f.val.witness_mem hn.no_three_collinear _ ha⟩
  have bound:=residual M hn h16 ho G dis
  have sub : Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z⊆(interiorSites d).erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx).1.symm,deep_neighbor_interior (Finset.mem_sdiff.mp hz).1
      (Finset.mem_sdiff.mp hz).2 (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx)⟩
  have c:=Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hz).1] at c
  have b:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16] at b
  by_contra! high
  have eleven : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=11 := by omega
  have h:=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.high hn nz (Or.inr (Or.inr rfl)) eleven
  change (3330:ℝ)/1000*upperRadius^2≤_ at h
  have hu : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  have paid:=mul_le_mul_of_nonneg_left h (sq_nonneg upperRadius⁻¹)
  have left : upperRadius⁻¹^2*((3330:ℝ)/1000*upperRadius^2)=3330/1000 := by field_simp [hu]
  have factor (f : IncidentFace d z) : upperRadius⁻¹^2*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)=A-value (G f) := by
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,A,value,G,area2]
    field_simp [hu]
  rw [left,Finset.mul_sum] at paid
  simp_rw [factor] at paid
  have clash : (3330:ℝ)/1000<2*A+73/100 := paid.trans_lt bound
  have cap : A≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ) := ElevenShell.StarExclusion.sharp_le_triangleCap
  norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap] at cap
  linarith only [clash,cap]

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenCeiling
