module

public import DiskCovering.N29.Lower.B15.Degree
public import DiskCovering.N29.Lower.Classification.OriginalFaceArea
public import DiskCovering.N29.Lower.B15.StarPrice
public import DiskCovering.N29.Lower.Classification.OwnerArea
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenStar
open DiskCovering.N29.Lower.Classification.FifteenStar (flux)
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels Rim block_shell_labels diskEdges dist_le_length_sub face_shoelace_le ownerShell positiveOwners rimPairs)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.Basic.VectorAngle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section

theorem face_bound {n : ℕ} {d : Fin n → Point} {r : ℝ} (h : NormalizedCover d r)
    {z : Fin n} (f : IncidentFace d z) :
    flux d f.val ≤ 2*r^2*(Real.sin (faceAngle f)*(1+Real.cos (faceAngle f))) := by
  have area := (Geometry.UnitDiskVoronoi.VoronoiStarArea.area_at_site h f).trans (Geometry.UnitDiskVoronoi.VoronoiStarArea.one_triangle h f)
  change flux d f.val / 2 ≤ _ at area
  linarith only [area]

theorem star_budget {n : ℕ} {d : Fin n → Point} {r : ℝ} (h : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) :
    (∑ f : IncidentFace d z,flux d f.val) ≤ 2*r^2*
      ((Fintype.card (IncidentFace d z):ℝ)*(DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.ceiling:ℝ)-Real.pi) := by
  have term (f : IncidentFace d z) : flux d f.val ≤
      (2*r^2)*((DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.ceiling:ℝ)-faceAngle f/2) := by
    have price := DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.all_angles (y:=faceAngle f) (angle_mem_Icc (ray₀ f) (ray₁ f))
    apply (face_bound h f).trans
    exact mul_le_mul_of_nonneg_left (by linarith only [price]) (by positivity)
  have H := Finset.sum_le_sum (fun f (_ : f∈Finset.univ) => term f)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.sum_div,Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi h hz] at H
  simpa only [show 2*Real.pi/2=Real.pi by ring] using H

theorem owner_budget {n : ℕ} {d : Fin n → Point} {r : ℝ} (h : NormalizedCover d r)
    (C : BoundaryCycle d) (hr : r<1/2) (hn : n=28) (hB : C.count=15)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (cap : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card≤5) :
    (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i)))) ≤ (100851/1000:ℝ)*r^2 := by
  classical
  let F := VoronoiFace d
  let outside := {f : F // z∉f.val}
  let k := Fintype.card (IncidentFace d z)
  have hk : k≤5 := (incident_card_eq_neighbor_card h hz).le.trans cap
  have total := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_count C) h hr
  have card : Fintype.card F=39 := by rw [Fintype.card_coe]; omega
  have rest : Fintype.card outside + k = 39 := by
    change Fintype.card {f : F // ¬ z∈f.val} + k=39
    rw [Fintype.card_subtype_compl,card]
    change 39-k+k=39
    omega
  have restR : (Fintype.card outside:ℝ)+(k:ℝ)=39 := by exact_mod_cast rest
  have gNat : (k:ℝ)≤5 := by exact_mod_cast hk
  have far : (∑ f : outside,flux d f.val) ≤ (Fintype.card outside:ℝ)*(26/10)*r^2 := by
    calc
      _ ≤ ∑ _f : outside,(26/10 : ℝ)*r^2 := Finset.sum_le_sum (fun f _ => face_shoelace_le h f.val)
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  have star := star_budget h hz
  have cst : 2*((k:ℝ)*(DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.ceiling:ℝ)-Real.pi)+
      (Fintype.card outside:ℝ)*(26/10) ≤ 100851/1000 := by
    norm_num [DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.ceiling]; linarith [Real.pi_gt_d4]
  let E := fun f : F => directedEdges (positiveTriangle f)
  let f := fun e : Fin n × Fin n => cross (d e.1) (d e.2)
  have edges := sum_faces_eq_boundary (Finset.univ : Finset F) E f
    (fun f _ g _ i ha hb => directed_edge_unique h f g i ha hb)
    (fun i _ => by dsimp [f,cross]; ring)
  rw [show boundaryEdges Finset.univ E=outerEdges C from full_boundary_eq_outer C h hr,
    outerEdges,Finset.sum_image] at edges
  · have add := Fintype.sum_subtype_add_sum_subtype (fun f : F => z∈f.val) (flux d)
    change (∑ i : IncidentFace d z,flux d i.val)+(∑ i : outside,flux d i.val) = ∑ i : F,flux d i at add
    change (∑ i : F,flux d i)=_ at edges
    change (∑ i : IncidentFace d z,flux d i.val) ≤ 2*r^2*((k:ℝ)*(DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.ceiling:ℝ)-Real.pi) at star
    rw [←edges,←add]
    nlinarith only [star,far,mul_le_mul_of_nonneg_right cst (sq_nonneg r)]
  · intro i _ j _ eq
    exact C.owner_injective (congrArg Prod.fst eq)

/-- Shoelace of the true fifteen original owners, with the deficit from
one full interior star. All admissible attachments were counted. -/
theorem original {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hn : n=28) (hO : (positiveOwners d).card=15)
    (hS : 10≤(ownerShell Q (positiveOwners d) (diskEdges K.1)).card) :
    (∑ e∈K.2,cross (d e.1) (d e.2)) ≤ (100851/1000:ℝ)*r^2 := by
  classical
  let X := {w : (Fin n → Point) × ℝ |
    (∑ e∈K.2,cross (w.1 e.1) (w.1 e.2)) ≤ (100851/1000:ℝ)*w.2^2}
  have closed : IsClosed X := isClosed_le (by fun_prop [cross]) (by fun_prop)
  change (d,r)∈X
  apply closed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro t ht
  obtain ⟨ε,hε,hεt,hρ,c,C,u,ha,hF,hR,hs,_,hQ⟩ := A.samples (t/4) (by positivity)
  subst Q
  have hqt := A.ten
  have part : (Geometry.Rod.TwoLayerBoundaryCount.interiorSites c).card+(positiveOwners d).card=n := by
    simpa [Geometry.Rod.TwoLayerBoundaryCount.interiorSites,ha.boundary_labels] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells c))
  have hd := Geometry.CentralPatch.CentralRootBlock.all_deep_in_originalBlock ha.normalized ha.privatePoints u (by omega)
  obtain ⟨P⟩ := Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized u hs hd (by omega)
  rw [block_shell_labels ha C (by linarith) hF u,←P.size_eq_shell_card] at hS
  have hb := C.count_eq_boundary_card.trans ((congrArg Finset.card ha.boundary_labels).trans hO)
  obtain ⟨i,hi,hdg⟩ := DiskCovering.N29.Lower.B15.Classification.FifteenDegree.low_degree ha.normalized C (by linarith) u hs hd P hS hqt hn hb
  have bound := owner_budget ha.normalized C (by linarith) hn hb
    (Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi) hdg
  refine ⟨(c,r+2*ε),?_,?_⟩
  · change (∑ e∈K.2,cross (c e.1) (c e.2)) ≤ _
    rw [←hR,rimPairs,Finset.sum_image]
    · exact bound
    · intro i _ j _ eq; exact C.owner_injective (congrArg Prod.fst eq)
  · rw [Prod.dist_eq,max_lt_iff]
    constructor
    · exact (dist_pi_lt_iff ht).mpr (fun i =>
        (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i]))
    · change dist r (r+2*ε)<t
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith

end
end DiskCovering.N29.Lower.B15.Classification.FifteenStar
