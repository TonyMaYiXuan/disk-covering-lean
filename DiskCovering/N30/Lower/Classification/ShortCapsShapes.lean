module

public import DiskCovering.N30.Lower.Classification.ShortCapsFootprint
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.Classification.ShortCapsFootprint
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open B16.Individual.PhysicalFloor
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def stepOffset : Fin 6 → ℚ := ![0.2163,0.138762,0.10055,0.21495,0.2606,0.2606]

theorem step_offset_checked (i : Fin 6) :
    DiskCovering.N30.Lower.Classification.AngleSupport.check (RodPrice.slots i).slope (stepOffset i) 18 0 (1/2)=true := by
  revert i; native_decide

theorem local_step (hU : D.rho<upperRadius) (j : Fin 6) (v : Fin D.B) :
    ((RodPrice.slots j).slope:ℝ)*edgeTurn D v ≤ edgeCross D v + (stepOffset j:ℝ) := by
  obtain ⟨hg,hh,h₁,hgeo,hcross⟩ := switch_angle_budget D hU v
  have hm : 1≤(RodPrice.slots j).slope := by fin_cases j <;> norm_num [RodPrice.slots]
  have hq : 0≤stepOffset j := by fin_cases j <;> norm_num [stepOffset]
  exact (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support (step_offset_checked j) hm hq hg hh h₁ hgeo).trans_eq
    (congrArg (fun x : ℝ=>x+(stepOffset j:ℝ)) hcross.symm)

def twoSpanSlot : Fin 3 → Fin 6 := ![0,1,2]
def twoSpanLimit : Fin 3 → ℕ := ![36,35,34]

private theorem single_gap (j : Fin 3) :
    let w := RodPrice.slots (twoSpanSlot j)
    (twoSpanLimit j:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) + (w.loss:ℝ) +
      ((14+j.val:ℕ):ℝ)*(stepOffset (twoSpanSlot j):ℝ) < (w.slope:ℝ)*(2*Real.pi) := by
  fin_cases j <;> norm_num [twoSpanSlot,twoSpanLimit,RodPrice.slots,stepOffset,DiskCovering.N30.Lower.Classification.AngleSupport.charge,
    upperRadiusQ] <;> linarith only [Real.pi_gt_d6]

/-- Exact exterior face count which retains the full actual number of owners. -/
theorem two_step_exterior_count {i : Fin D.B} (P : Bridge D i (path D i 2))
    (hB : 16≤D.B ∧ D.B≤18) (hU : D.rho<upperRadius) :
    52 < (outsideFaces D P).card+D.B := by
  let j : Fin 3 := ⟨D.B-16,by omega⟩
  let v := twoSpanSlot j
  let w := RodPrice.slots v
  let l := 14+j.val
  have ht : 2+l=D.B := by dsimp [j,l]; omega
  have span (q : Fin 3) : (RodPrice.slots (twoSpanSlot q)).span=2 := by fin_cases q <;> rfl
  have hspan : w.span=2 := span j
  have hmark := RodPrice.marked_rods D P (Or.inl rfl) hU w (RodPrice.slots_accepted v) hspan
  have hout (t : ℕ) : (w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (2+t)) (point D i (2+t+1)) ≤
      cross (point D i (2+t)) (point D i (2+t+1)) + (stepOffset v:ℝ) := by
    simpa only [point,path_step,edgeTurn,edgeCross,w] using local_step D hU v (path D i (2+t))
  have hsum := Finset.sum_le_sum (s:=Finset.range l) (fun t _=>hout t)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  change (w.slope:ℝ)*arcTurn D i 2 l ≤ arcCross D i 2 l + (l:ℝ)*(stepOffset v:ℝ) at hsum
  rw [remaining_turn D P ht (by decide) hU] at hsum
  have hcap := outside_faces_price D ht (by decide) (by omega) P hU
  have hgap := single_gap j
  change (twoSpanLimit j:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+(w.loss:ℝ)+(l:ℝ)*(stepOffset v:ℝ)
      < (w.slope:ℝ)*(2*Real.pi) at hgap
  dsimp only at hmark
  have hstrict : (twoSpanLimit j:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) <
      ((outsideFaces D P).card:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
    linarith only [hgap,hmark,hsum,hcap]
  have hc := lt_of_mul_lt_mul_right hstrict (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ])
  have hcN : twoSpanLimit j < (outsideFaces D P).card := by exact_mod_cast hc
  have hprice (f : Fin 3) : twoSpanLimit f+f.val=36 := by fin_cases f <;> rfl
  have H := hprice j
  have heq : j.val+16=D.B := by dsimp [j]; omega
  omega

/-- The short cap of two outer steps can contain at most one original nonowner in
every 16--18-owner family, including diagrams with thirty sites. -/
theorem two_step_capacity {i : Fin D.B} (P : Bridge D i (path D i 2))
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (hU : D.rho<upperRadius) :
    (insideSites D P).card≤1 := by
  have hcN := two_step_exterior_count D P hB hU
  have hT : (outsideFaces D P).card+(capFaces D P).card=D.faces.card := by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have he := (diagram_faces D).2
  by_contra! hmany
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hmany
  have hinside := two_inside_count D (by decide) (by omega) P hx hy hxy
  omega

/-- A two-step bridge cannot enclose any nonowner at twenty-nine sites. -/
theorem two_step_empty_twenty_nine {i : Fin D.B} (P : Bridge D i (path D i 2))
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤29) (hU : D.rho<upperRadius) :
    insideSites D P=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hcost := two_step_exterior_count D P hB hU
  have hcap := one_inside_count D (by decide) (by omega) P hx
  have hT : (outsideFaces D P).card+(capFaces D P).card=D.faces.card := by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have he := (diagram_faces D).2
  omega

theorem genuine_face_pos (f : D.Face) :
    0 < ∑ e∈directedEdges (positiveTriangle f),edgeFlux D e := by
  rw [show (∑ e∈directedEdges (positiveTriangle f),edgeFlux D e) =
    (2*D.rho^2)*B16.StarFaceGeometry.area f D.rho from DiskCovering.N30.Lower.Classification.OwnerAreaBudget.face_flux_eq D f]
  have hρ := DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have hne := D.normalizedCover.no_three_collinear (f.labels 0) (f.labels 1) (f.labels 2)
    (f.labels.injective.ne (by decide)) (f.labels.injective.ne (by decide)) (f.labels.injective.ne (by decide))
  have hz : orient (D.center (f.labels 0)) (D.center (f.labels 1)) (D.center (f.labels 2))≠0 := hne
  exact mul_pos (by positivity) (div_pos (abs_pos.mpr hz) (by positivity))

/-- A span-one cap is exactly its positive triangle, not just a three-clique containing
the two separator edges. Strict positivity of all other true face areas prevents any
additional face in the chain. -/
theorem one_step_capacity {i : Fin D.B} (P : Bridge D i (path D i 1)) :
    (insideSites D P).card=0 := by
  let a := D.boundary.owner i
  let b := D.boundary.owner (path D i 1)
  let x := P.middle
  have hB : 7 ≤ D.B := D.boundary.seven_le_count D.normalizedCover D.rho_half
  have hstep : path D i 1 = D.boundary.next i := path_step D i 0
  obtain ⟨f,hf⟩ := one_step_face D P
  have ha : a∈f.val := by rw [hf]; simp [a]
  have hb : b∈f.val := by rw [hf]; simp [b]
  have hboundary : (a,b)∈directedEdges (positiveTriangle f) := by
    dsimp only [a,b]
    rw [hstep]
    exact boundary_face_directed D.boundary D.normalizedCover D.rho_half i f ha
      (by simpa only [b,hstep] using hb)
  obtain ⟨c,hcf,_,_,hab,hbc,hac,hpos⟩ := directed_edge_owners D.normalizedCover f hboundary
  have hcx : c=x := by
    rw [hf] at hcf
    change c∈({a,b,x}:Finset (Fin D.m)) at hcf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hcf
    grind
  have hmem : i∈steps D i 1 := by exact Finset.mem_image.mpr ⟨0,by simp,rfl⟩
  have hE := arc_on_cap D (show 1≤D.B by omega) P hmem
  obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hE).1
  have hgf : g=f := by
    apply directed_edge_unique D.normalizedCover g f (outerPair D i) he
    simpa only [outerPair,a,b,hstep] using hboundary
  have hfin : f∈capFaces D P := hgf ▸ hg
  let w := fun t : D.Face => ∑ e∈directedEdges (positiveTriangle t),edgeFlux D e
  have hρ := DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have hw : w f = orient (D.center a) (D.center b) (D.center x) := by
    rw [show w f = _ from DiskCovering.N30.Lower.Classification.OwnerAreaBudget.face_flux_eq D f,
      B16.StarFaceGeometry.named_area ha hb hcf hab hac hbc,abs_of_pos hpos,hcx]
    field_simp [hρ.ne']
  have hcap := cap_area D (by decide) (by omega) P
  change (∑ t∈capFaces D P,w t) = _ at hcap
  have harea : arcCross D i 0 1 = cross (D.center a) (D.center b) := by simp [arcCross,a,b,point,path]
  rw [harea] at hcap
  have hdet : orient (D.center a) (D.center b) (D.center x) =
      cross (D.center a) (D.center b)-cross (D.center a) (D.center x)-cross (D.center x) (D.center b) := by
    dsimp [orient,vsub,cross]; ring
  have hs : (∑ t∈(capFaces D P).erase f,w t)=0 := by
    have hsum := Finset.sum_erase_add (capFaces D P) w hfin
    change (∑ t∈capFaces D P,w t) = cross (D.center a) (D.center b) -
      cross (D.center a) (D.center x) - cross (D.center x) (D.center b) at hcap
    linarith only [hw,hcap,hdet,hsum]
  have hother : (capFaces D P).erase f=∅ := by
    by_contra hne
    have hp := Finset.sum_pos (fun t _=>genuine_face_pos D t) (Finset.nonempty_iff_ne_empty.mpr hne)
    exact hp.ne' hs
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hni,hxm,j,hj,htj⟩ := Finset.mem_filter.mp ht
  have hjf : j=f := by
    by_contra hne
    have hin := Finset.mem_erase.mpr ⟨hne,hj⟩
    rw [hother] at hin
    exact Finset.notMem_empty _ hin
  rw [hjf,hf] at htj
  simp only [Finset.mem_insert,Finset.mem_singleton] at htj
  rcases htj with h | h | h
  · exact (Finset.mem_sdiff.mp hni).2 (h ▸ D.boundary.owner_boundary i)
  · exact (Finset.mem_sdiff.mp hni).2 (h ▸ D.boundary.owner_boundary (path D i 1))
  · exact hxm h

end
end DiskCovering.N30.Lower.Classification.ShortCaps
