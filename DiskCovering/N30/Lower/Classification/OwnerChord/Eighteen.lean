module

public import DiskCovering.N30.Lower.Classification.OwnerChord.Filling
import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerChord
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem separated {b : ℕ} (hb : b=18) : ∀ s : Fin 3,∀ i t : Fin b,
    ¬(t=i ∧ finRotate b t=(finRotate b)^[s.val+2] i) ∧
    ¬(t=(finRotate b)^[s.val+2] i ∧ finRotate b t=i) := by subst b;decide +kernel

theorem internal_eighteen {i : Fin D.B} {k : ℕ} (hb : D.B=18) (lo : 2≤k) (hi : k≤4)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) : Internal D edge := by
  let s : Fin 3:=⟨k-2,by omega⟩
  have sk : s.val+2=k:=by dsimp [s];omega
  intro t eq
  have avoid:=separated hb s i t
  rw [sk] at avoid
  have count : 2 ≤ D.boundary.count := by
    change 2 ≤ D.B
    omega
  have ne := D.boundary.neighbor_labels_ne count t
  rcases unordered_pair D ne (congrArg Subtype.val eq) with pos|rev
  · exact avoid.1 ⟨D.boundary.owner_injective (congrArg Prod.fst pos),
      by simpa only [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,path] using D.boundary.owner_injective (congrArg Prod.snd pos)⟩
  · exact avoid.2 ⟨D.boundary.owner_injective (congrArg Prod.fst rev),
      by simpa only [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,path] using D.boundary.owner_injective (congrArg Prod.snd rev)⟩

theorem outside_sum {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) (diag : Internal D edge) :
    arcCross D i k l+cross (point D i 0) (point D i k)=
      ∑ f∈Finset.univ\cap D edge,faceFlux D f := by
  have capI:=integrated D edge diag (show k≤D.B by omega) (edgeFlux D) (fun a b=>by dsimp [edgeFlux,cross];ring)
  change (∑ f∈cap D edge,faceFlux D f)=(∑ t∈steps D i k,edgeCross D t)-cross (point D i 0) (point D i k) at capI
  rw [arc_cross_sum D (by omega : k≤D.B)] at capI
  have split:=Finset.sum_sdiff (Finset.subset_univ (cap D edge)) (f:=faceFlux D)
  have hall:=sum_faces_eq_boundary (Finset.univ:Finset D.Face) (fun f=>directedEdges (positiveTriangle f)) (edgeFlux D)
    (fun f _ g _ e hf hg=>directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _=>by dsimp [edgeFlux,cross];ring)
  rw [(diagram_faces D).1,outerEdges] at hall
  change (∑ f, faceFlux D f) =
    ∑ e ∈ Finset.image (outerPair D) (Finset.univ : Finset (Fin D.B)), edgeFlux D e at hall
  rw [Finset.sum_image (outerPair_injective D).injOn] at hall
  change (∑ f,faceFlux D f)=∑ t,edgeCross D t at hall
  have allSteps : steps D i D.B=Finset.univ:=Finset.eq_univ_of_card _ (by rw [steps_card D i le_rfl,Fintype.card_fin])
  have full:=arc_cross_sum D (i:=i) (k:=D.B) le_rfl
  rw [allSteps] at full
  have cuts : arcCross D i 0 D.B=arcCross D i 0 k+arcCross D i k l:=by
    calc _=arcCross D i 0 (k+l):=congrArg (arcCross D i 0) ht.symm
         _=_:=by simp only [arcCross,zero_add,Finset.sum_range_add]
  linarith only [capI,split,hall,full,cuts]

theorem remaining {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B) (hk : k≤4) (hU : D.rho<upperRadius)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) :
    arcTurn D i k l=2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
  let d:=2*Real.pi
  have hd : 0<d:=by dsimp [d];positivity
  have ang : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (point D i) k=DiskCovering.Geometry.Basic.SignedAngle.turn (point D i 0) (point D i k):=by
    apply DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (F:=0.43964/d) (G:=0.5654/d)
    · intro j _
      have far:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary (path D i j))
      have u : upperRadius<1:=by norm_num [upperRadius,upperRadiusQ]
      change 0<length (D.center _)
      linarith only [far,u,hU]
    · intro j _
      simp only [point,path_step,DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div]
      change _ / |d| ≤ _
      rw [abs_of_pos hd]
      exact div_le_div_of_nonneg_right (outer_gap D hU _) hd.le
    · change |DiskCovering.Geometry.Basic.SignedAngle.value _ _ / d|≤_
      rw [abs_div,abs_of_pos hd]
      exact div_le_div_of_nonneg_right (outer_chord_gap D hU edge).le hd.le
    · have kk : (k:ℝ)≤4:=by exact_mod_cast hk
      rw [←mul_div_assoc,←add_div,div_lt_one hd];dsimp [d];linarith only [kk,Real.pi_gt_d6]
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at ang
  rw [←Finset.sum_div] at ang
  have hshort:=(div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp ang
  have turn : arcTurn D i 0 (k+l)=2*Real.pi:=
    (congrArg (arcTurn D i 0) (ht)).trans (full_angle D i)
  simp only [arcTurn,zero_add,Finset.sum_range_add] at turn
  have rest : arcTurn D i k l=2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k):=by
    dsimp only [arcTurn]
    linarith only [turn,hshort]
  exact rest

theorem four_impossible (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) (i : Fin D.B)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 4))) : False := by
  have diag:=internal_eighteen D hb (by decide) (by decide) edge
  have t0 : i∈steps D i 4:=Finset.mem_image.mpr ⟨0,by decide,rfl⟩
  have onArc:=arc_mem D edge diag (by omega) i t0
  obtain ⟨f,hf,_⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp onArc).1
  have capPos:=Finset.card_pos.mpr (show (cap D edge).Nonempty from ⟨f,hf⟩)
  have count:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cap D edge))
  rw [Finset.card_univ,show Fintype.card D.Face=D.faces.card from Fintype.card_coe _] at count
  have euler:=(diagram_faces D).2
  have limit : ((Finset.univ\cap D edge).card:ℝ)≤39:=by exact_mod_cast (show (Finset.univ\cap D edge).card≤39 by omega)
  have rest:=remaining D (k:=4) (l:=14) (by omega) (by decide) hU edge
  have floor:=fourteen_cross D hU edge rest
  have area:=outside_sum D (k:=4) (l:=14) (by omega) edge diag
  have taxed:=Finset.sum_le_sum (s:=Finset.univ\cap D edge) (fun f _=>face_charge_le D hU f)
  change (∑ f∈Finset.univ\cap D edge,faceFlux D f)≤_ at taxed
  rw [Finset.sum_const,nsmul_eq_mul] at taxed
  have bound:=mul_le_mul_of_nonneg_right limit (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  linarith only [floor,area,taxed,bound]

/-- Every original owner diagonal in an eighteen-owner model has a side of at most
three steps, including diagonals with a pure OOO face on each side. -/
theorem span_three (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i j : Fin D.B}
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    ∃ k : ℕ,1≤k ∧ k≤3 ∧ (path D i k=j ∨ path D j k=i) := by
  have ij : i≠j:=fun eq=>edge.1 (congrArg D.boundary.owner eq)
  have forward {a b : Fin D.B} (e : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b))
      {k : ℕ} (k0 : 0<k) (k9 : k≤9) (eq : path D a k=b) : k≤3:=by
    subst b
    have span:=chord_span D (l:=D.B-k) (by omega) hU e
    have no : k≠4:=by rintro rfl;exact four_impossible D hb hn hU a e
    omega
  rcases shorter_order D i j ij (by omega) with ⟨k,h0,h9,_,eq⟩|⟨k,h0,h9,_,eq⟩
  · exact ⟨k,h0,forward edge h0 h9 eq,Or.inl eq⟩
  · exact ⟨k,h0,forward edge.symm h0 h9 eq,Or.inr eq⟩

end
end DiskCovering.N30.Lower.Classification.OwnerChord
