module

public import DiskCovering.N30.Lower.Classification.ShortCapsShapes
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def twoLeafRows : Fin 4 → Fin 6 × Fin 6 := ![(3,3),(4,5),(5,4),(5,5)]

private theorem two_leaf_gap (t : Fin 4) :
    let i := (twoLeafRows t).1
    let j := (twoLeafRows t).2
    let a := RodPrice.slots i
    let b := RodPrice.slots j
    a.slope=b.slope ∧ (0:ℚ)≤stepOffset i ∧
    (a.span=2 ∨ a.span=3) ∧ (b.span=2 ∨ b.span=3) ∧
    (a.loss:ℝ)+(b.loss:ℝ)+((16-a.span-b.span:ℕ):ℝ)*(stepOffset i:ℝ)+
      ((38-a.span-b.span:ℕ):ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) < (a.slope:ℝ)*(2*Real.pi) := by
  fin_cases t <;> norm_num [twoLeafRows,RodPrice.slots,stepOffset,DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ]
    <;> linarith only [Real.pi_gt_d6]

def faceFlux (f : D.Face) := ∑ e∈directedEdges (positiveTriangle f),edgeFlux D e

theorem face_le (hU : D.rho<upperRadius) (f : D.Face) : faceFlux D f ≤ (DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
  have hh := B16.Individual.PhysicalFloor.face_flux D f
  have h := mul_le_mul_of_nonneg_right
    (show 2*(B16.Individual.triangleCap:ℝ) ≤ 13/5 by norm_num [B16.Individual.triangleCap])
    (sq_nonneg D.rho)
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
    (by norm_num : (0:ℝ)≤13/5)
  change _ ≤ ((13/5*upperRadiusQ^2:ℚ):ℝ)
  push_cast
  exact hh.trans (h.trans h')

theorem full_flux : (∑ f,faceFlux D f)=∑ t,edgeCross D t := by
  have H := sum_faces_eq_boundary (Finset.univ : Finset D.Face) (fun f=>directedEdges (positiveTriangle f))
    (edgeFlux D) (fun f _ g _ e hf hg=>directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _=>by dsimp [edgeFlux,cross]; ring)
  rw [(diagram_faces D).1,outerEdges,Finset.sum_image] at H
  · exact H
  · intro x _ y _ he
    exact D.boundary.owner_injective (congrArg Prod.fst he)

theorem full_turns : (∑ j,edgeTurn D j)=2*Real.pi := by
  have h := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ j,edgeTurn D j/(2*Real.pi))=1 at h
  rw [←Finset.sum_div] at h
  simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp h

/-- No 16-owner strict diagram contains two face-disjoint, outer-arc-disjoint true caps
of spans 2 or 3 with at least one original interior nonowner in each. Endpoints and the
two-edge separator middle vertices may coincide wherever the stated disjointness permits. -/
theorem no_two_leaf_caps {i j : Fin D.B} {a b : ℕ} (P : Bridge D i (path D i a))
    (Q : Bridge D j (path D j b)) (h16 : D.B=16) (hN : D.m≤30) (hU : D.rho<upperRadius)
    (ha : a=2 ∨ a=3) (hb : b=2 ∨ b=3)
    (hS : Disjoint (steps D i a) (steps D j b)) (hF : Disjoint (capFaces D P) (capFaces D Q))
    (hP : (insideSites D P).Nonempty) (hQ : (insideSites D Q).Nonempty) : False := by
  obtain ⟨t,hta,htb⟩ : ∃ t : Fin 4, (RodPrice.slots (twoLeafRows t).1).span=a ∧
      (RodPrice.slots (twoLeafRows t).2).span=b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨2,rfl,rfl⟩
    · exact ⟨3,rfl,rfl⟩
  let u := (twoLeafRows t).1
  let v := (twoLeafRows t).2
  let w := RodPrice.slots u
  let z := RodPrice.slots v
  obtain ⟨hm,_,_,_,hg⟩ := two_leaf_gap t
  change w.slope=z.slope at hm
  change (w.loss:ℝ)+(z.loss:ℝ)+((16-w.span-z.span:ℕ):ℝ)*(stepOffset u:ℝ)+
     ((38-w.span-z.span:ℕ):ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)<(w.slope:ℝ)*(2*Real.pi) at hg
  change w.span=a at hta
  change z.span=b at htb
  rw [hta,htb] at hg
  have hp := RodPrice.marked_rods D P ha hU w (RodPrice.slots_accepted _) hta
  have hq := RodPrice.marked_rods D Q hb hU z (RodPrice.slots_accepted _) htb
  dsimp only at hp hq
  rw [←hm] at hq
  let E := outsidePair D i j a b
  let F := Finset.univ \ (capFaces D P ∪ capFaces D Q)
  have ec : E.card=16-a-b := by
    dsimp only [E,outsidePair]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hS,steps_card D i (by omega),steps_card D j (by omega),h16]
    omega
  obtain ⟨p,hp'⟩ := hP
  obtain ⟨q,hq'⟩ := hQ
  have hp₀ := one_inside_count D (by omega) (by omega) P hp'
  have hq₀ := one_inside_count D (by omega) (by omega) Q hq'
  have hEuler := (diagram_faces D).2
  have fc : F.card≤38-a-b := by
    have hR : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
    dsimp only [F]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hR,
      Finset.card_union_of_disjoint hF]
    omega
  have fprice := Finset.sum_le_sum (s:=F) (fun f _ => face_le D hU f)
  simp only [Finset.sum_const,nsmul_eq_mul] at fprice
  have fmax := mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤((38-a-b:ℕ):ℝ) by exact_mod_cast fc)
    (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  have ebill := Finset.sum_le_sum (s:=E) (fun j _=>local_step D hU u j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at ebill
  simp only [Finset.sum_const,ec,nsmul_eq_mul] at ebill
  change (w.slope:ℝ)*(∑ t∈E,edgeTurn D t) ≤ (∑ t∈E,edgeCross D t) +
    ((16-a-b:ℕ):ℝ)*(stepOffset u:ℝ) at ebill
  have et := Finset.sum_sdiff (Finset.subset_univ (steps D i a ∪ steps D j b)) (f:=edgeTurn D)
  rw [Finset.sum_union hS,steps_turn D P (by omega) (by omega) hU,steps_turn D Q (by omega)
    (by omega) hU,full_turns D] at et
  change (∑ t∈E,edgeTurn D t)+_ = 2*Real.pi at et
  have ew := congrArg (fun x : ℝ=>(w.slope:ℝ)*x) et
  have ea := Finset.sum_sdiff (Finset.subset_univ (steps D i a ∪ steps D j b)) (f:=edgeCross D)
  rw [Finset.sum_union hS,arc_cross_sum D (by omega : a≤D.B),arc_cross_sum D (by omega : b≤D.B)] at ea
  change (∑ t∈E,edgeCross D t) + _ = _ at ea
  have ff := Finset.sum_sdiff (Finset.subset_univ (capFaces D P ∪ capFaces D Q)) (f:=faceFlux D)
  rw [Finset.sum_union hF,full_flux D] at ff
  have cp := cap_area D (by omega) (by omega) P
  have cq := cap_area D (by omega) (by omega) Q
  change (∑ f∈capFaces D P,faceFlux D f)=_ at cp
  change (∑ f∈capFaces D Q,faceFlux D f)=_ at cq
  rw [cp,cq] at ff
  change (∑ f∈F,faceFlux D f) + _ = _ at ff
  linarith only [hg,hp,hq,ea,ebill,ff,fprice,fmax,ew]

end
end DiskCovering.N30.Lower.Classification.ShortCaps
