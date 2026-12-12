module

public import DiskCovering.N28.Lower.Minimality.FanArea16
public import DiskCovering.N28.Lower.B18.OwnerSecant
public import DiskCovering.N28.Lower.Classification.ActualAnnulus
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N28.Lower.Minimality.FanArea16
meta import DiskCovering.N28.Lower.B18.OwnerSecant
meta import DiskCovering.N28.Lower.Classification.ActualAnnulus

@[expose] public section

namespace DiskCovering.N28.Lower.B18.DeepBudget
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Minimality.OwnerEdgeTax Minimality.TwoSideCapacity
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} (C : BoundaryCycle d)

theorem outer_embedding (hn : NormalizedCover d upperRadius) (hem : IsEmpty (OwnerFace d)) :
    ∃ F : Fin C.count ↪ VoronoiFace d, ∀ i,(C.owner i,C.owner (C.next i))∈sides (F i) := by
  choose F edges using fun i => outer_edge_face C hn (by norm_num [upperRadius,upperRadiusQ]) i
  refine ⟨⟨F,?_⟩,edges⟩
  intro i j same
  obtain ⟨t,K⟩:=corner_of_edge hn (F i) (edges i)
  have ht : t∉unitBoundaryCells d := by
    intro ht
    apply hem.false ⟨F i,?_⟩
    rw [K.vertices]
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact C.owner_boundary _
    · exact C.owner_boundary _
    · exact ht
  have edge:=edges j
  change (C.owner j,C.owner (C.next j))∈sides (F j) at edge
  rw [←same,K.edges] at edge
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge
  rcases edge with H|H|H
  · exact (C.owner_injective H.1).symm
  · exact (ht (H.2 ▸ C.owner_boundary _)).elim
  · exact (ht (H.1 ▸ C.owner_boundary _)).elim

/-- After the eighteen genuine boundary SOO faces have paid for their own
sides, a disjoint family of original faces has normalized deficit below 1.35. -/
theorem residual {β : Type} [Fintype β] (hn : NormalizedCover d upperRadius)
    (h18 : C.count=18) (hem : IsEmpty (OwnerFace d)) (G : β ↪ VoronoiFace d)
    (hG : ∀ j i,¬(C.owner i∈(G j).val ∧ C.owner (C.next i)∈(G j).val)) :
    (∑ j,(A-value (G j)))<27/20 := by
  obtain ⟨F,hF⟩:=outer_embedding C hn hem
  have dis (i : Fin C.count) (j : β) : F i≠G j := by
    intro he
    obtain ⟨_,_,ha,hb,_,_,_,_⟩:=directed_edge_owners hn _ (hF i)
    exact hG j i ⟨he ▸ ha,he ▸ hb⟩
  let m : Fin C.count ⊕ β → VoronoiFace d := Sum.elim F G
  have inj : Function.Injective m := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (F.injective he)
    · exact (dis i j he).elim
    · exact (dis j i he.symm).elim
    · exact congrArg Sum.inr (G.injective he)
  have X:=excess hn (⟨m,inj⟩ : _ ↪ VoronoiFace d)
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h36 : (voronoiFaces d).card=36 := by have :=face_count C hn hh; omega
  simp only [Fintype.sum_sum_type,Fintype.card_sum,Function.Embedding.coeFn_mk,m,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Fintype.card_fin,
    h36,h18,nsmul_eq_mul] at X
  have R:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show value (F i)≤207/250+(19/100)*ownerZ C i from by
    obtain ⟨x,y,hz,h4,hx,hy,hv⟩:=side_data hn (hF i)
    rw [hv]; exact affine_scalar hz h4 hx hy)
  have P:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show (3593/500:ℝ)*delta C i≤57/125+ownerCost C i-(19/100)*ownerZ C i from by
    exact DiskCovering.N28.Lower.B18.OwnerSecant.price C hn i)
  have hw : (∑ i,Classification.OwnerJensen.edgeTurn C i)=1 := boundary_centers_turn_one C hn hh
  have turn : (∑ i,delta C i)=2*Real.pi := by simp only [delta,←Finset.mul_sum,hw,mul_one]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,h18,nsmul_eq_mul,←Finset.mul_sum] at R P
  rw [turn,total C hn] at P
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Nat.cast_add,Nat.cast_ofNat,add_mul] at X R P
  have a : A≤129904/100000 := by
    have h : Real.sqrt 3≤1732051/1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    dsimp [A]; linarith only [h]
  linarith only [X,R,P,a,Real.pi_gt_d6]

private theorem nine_price :
    (27/20:ℝ)≤9*(A-Geometry.UnitDiskVoronoi.VoronoiStarArea.height (2*Real.pi/9)) := by
  have hq : 0≤(1/9:ℚ) ∧ (1/9:ℚ)≤1 := by norm_num
  have hs := (Exact.Interval.RationalTrig.sinTurn_enclosed _ hq).2
  have hc := (Exact.Interval.RationalTrig.cosTurn_enclosed _ hq).2
  have e : 2*Real.pi*((1/9:ℚ):ℝ)=2*Real.pi/9 := by push_cast; ring
  rw [e] at hs hc
  have sn : 0≤Real.sin (2*Real.pi/9) := Real.sin_nonneg_of_mem_Icc ⟨by positivity,by linarith [Real.pi_pos]⟩
  have prod:=mul_le_mul hs (add_le_add_right hc 1)
    (by linarith only [Real.neg_one_le_cos (2*Real.pi/9)]) (sn.trans hs)
  let lower : ℚ := 129903810567 / 10^11
  have harea : (lower:ℝ)≤A := by
    have h : (173205080756:ℝ)/10^11 ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [lower,A] at h ⊢
    linarith only [h]
  have q : (27/20:ℚ)≤9*(lower-(Exact.Interval.RationalTrig.sinTurnBounds (1/9)).2*
      (1+(Exact.Interval.RationalTrig.cosTurnBounds (1/9)).2)) := by native_decide
  have x : (27/20:ℝ)≤9*((lower:ℝ)-((Exact.Interval.RationalTrig.sinTurnBounds (1/9)).2:ℝ)*
      (1+((Exact.Interval.RationalTrig.cosTurnBounds (1/9)).2:ℝ))) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one]
      using (Rat.cast_le (K:=ℝ)).mpr q
  unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.height
  exact x.trans (mul_le_mul_of_nonneg_left (sub_le_sub harea prod) (by norm_num))

theorem nine_loss (hn : NormalizedCover d upperRadius) {z : Fin 28} (hz : z∈deepSites d)
    (deg : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=9) :
    27/20≤∑ f : IncidentFace d z,(A-value f.val) :=by
  let G : IncidentFace d z ↪ VoronoiFace d := ⟨Subtype.val,Subtype.val_injective⟩
  have zn:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  let a : ℝ := 2*Real.pi/9
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := ⟨by dsimp [a]; positivity,by dsimp [a]; linarith [Real.pi_pos]⟩
  have star:=Geometry.UnitDiskVoronoi.VoronoiStarArea.sum_affine hn zn (Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a) (Geometry.UnitDiskVoronoi.VoronoiStarArea.height a-Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*a)
    (by intro x hx; linarith only [Geometry.UnitDiskVoronoi.VoronoiStarArea.supporting ha hx])
  rw [deg] at star
  have ea : (9:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(Geometry.UnitDiskVoronoi.VoronoiStarArea.height a-Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*a))-
      Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*(2*Real.pi)=9*(A-Geometry.UnitDiskVoronoi.VoronoiStarArea.height a) := by dsimp [a,Geometry.UnitDiskVoronoi.VoronoiStarArea.A,A]; ring
  push_cast at star
  rw [ea] at star
  have hu : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  have amount := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right nine_price (sq_nonneg upperRadius)).trans star) (sq_nonneg upperRadius⁻¹)
  have unit : upperRadius⁻¹^2*(27/20*upperRadius^2)=27/20 := by field_simp [hu]
  have term (f : IncidentFace d z) : upperRadius⁻¹^2*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)=A-value (G f) := by
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,A,value,G,area2]
    field_simp [hu]
  rw [unit,Finset.mul_sum] at amount
  simp_rw [term] at amount
  exact amount

theorem no_nine (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (hem : IsEmpty (OwnerFace d))
    {z : Fin 28} (hz : z∈deepSites d) : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card≠9 := by
  intro deg
  let G : IncidentFace d z ↪ VoronoiFace d := ⟨Subtype.val,Subtype.val_injective⟩
  have zn := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have cap:=residual C hn h18 hem G (by
    intro f i pair
    apply (Finset.mem_sdiff.mp hz).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,C.owner i,C.owner_boundary i,?_⟩
    exact ⟨fun h => zn (h.symm ▸ C.owner_boundary i),f.val.witness,
      f.val.witness_mem hn.no_three_collinear _ f.property,f.val.witness_mem hn.no_three_collinear _ pair.1⟩)
  exact (not_lt_of_ge (nine_loss hn hz deg)) cap

/-- In the absence of an all-owner face the actual deep degree is at most eight. -/
theorem degree_le_eight (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (hem : IsEmpty (OwnerFace d))
    {z : Fin 28} (hz : z∈deepSites d) : (neighbors d z).card≤8 := by
  obtain ⟨inner,deep⟩ := Finset.mem_sdiff.mp hz
  have inside : neighbors d z ⊆ (interiorSites d).erase z := by
    intro p hp
    have adjacent := mem_neighbors.mp hp
    have notOwner : p∉unitBoundaryCells d := fun ho =>
      deep (Finset.mem_filter.mpr ⟨inner,p,ho,adjacent⟩)
    exact Finset.mem_erase.mpr ⟨adjacent.1.symm,mem_interiorSites.mpr notOwner⟩
  have count := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h18] at count
  have interiorCount : (interiorSites d).card=10 := by omega
  have cap := Finset.card_le_card inside
  rw [Finset.card_erase_of_mem inner,interiorCount] at cap
  have different := no_nine C hn h18 hem hz
  omega

end
end DiskCovering.N28.Lower.B18.DeepBudget
