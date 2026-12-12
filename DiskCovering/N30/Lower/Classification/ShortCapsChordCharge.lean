module

public import DiskCovering.N30.Lower.Classification.ShortCapsChords
meta import DiskCovering.N30.Lower.Classification.ShortCapsChords

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B16.Individual.PhysicalFloor
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem chord_accepted : DiskCovering.N30.Lower.Classification.AngleSupport.check 1.55 0.31207 17 0 (1/2)=true := by native_decide

/-- Signed area of the fourteen ordinary outer edges closed by the original
diagonal. The price uses the two endpoints of that very diagonal. -/
theorem fourteen_cross {i : Fin D.B} {k : ℕ} (hU : D.rho<upperRadius)
    (he : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k)))
    (hangle : arcTurn D i k 14=2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k)) :
    39*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)<arcCross D i k 14+cross (point D i 0) (point D i k) := by
  let a := point D i 0
  let b := point D i k
  let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
  have hrow (j : ℕ) :
      (1.55:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (k+j)) (point D i (k+j+1)) ≤
        cross (point D i (k+j)) (point D i (k+j+1)) + 0.31207 := by
    obtain ⟨hg,hh,h₁,hgeo,hcross⟩ := switch_angle_budget D hU (path D i (k+j))
    have H := (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support chord_accepted (by norm_num) (by norm_num) hg hh h₁ hgeo).trans_eq
      (congrArg (fun z : ℝ=>z+(0.31207:ℚ)) hcross.symm)
    simpa [point,path_step] using H
  have hout := Finset.sum_le_sum (s:=Finset.range 14) (fun j _=>hrow j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hout
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hout
  change 1.55*arcTurn D i k 14≤arcCross D i k 14+(14:ℝ)*0.31207 at hout
  rw [hangle] at hout
  change 1.55*(2*Real.pi-d)≤_ at hout
  have hub (j : ℕ) : DiskCovering.Geometry.Basic.SignedAngle.value (point D i (k+j)) (point D i (k+j+1))≤0.43964 := by
    simp only [point,path_step]
    exact (le_abs_self _).trans (outer_gap D hU _)
  have turn := Finset.sum_le_sum (s:=Finset.range 14) (fun j _=>hub j)
  change arcTurn D i k 14 ≤ ∑ _j∈Finset.range 14,(0.43964:ℝ) at turn
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hangle] at turn
  change 2*Real.pi-d≤(14:ℝ)*0.43964 at turn
  have d0 : 0≤d := by linarith only [turn,Real.pi_gt_d6]
  have d1 : d≤0.5654 := (le_abs_self d).trans (outer_chord_gap D hU he).le
  have hq : 0≤1-(0.5654:ℝ)^2/6 := by norm_num
  have hs : (1-(0.5654:ℝ)^2/6)*d≤Real.sin d := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d0 d1 2) d0
    nlinarith only [Real.sin_ge_sub_cube d0,h]
  have ha' : 1-upperRadius≤length a := by
    have H := boundary_center_far D.covering (D.boundary.owner_boundary i); change 1-upperRadius≤length (D.center (D.boundary.owner i)); linarith
  have hb' : 1-upperRadius≤length b := by
    have H := boundary_center_far D.covering (D.boundary.owner_boundary (path D i k))
    change 1-upperRadius≤length (D.center (D.boundary.owner (path D i k))); linarith
  have hl := mul_le_mul ha' hb' (by norm_num [upperRadius,upperRadiusQ]) (length_nonneg _)
  have hcross := mul_le_mul hl hs (mul_nonneg hq d0) (mul_nonneg (length_nonneg _) (length_nonneg _))
  change _ ≤ length a*length b*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value a b) at hcross
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at hcross
  have hz : 39*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)<arcCross D i k 14+cross a b := by
    norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadius,upperRadiusQ] at hcross ⊢
    linarith only [hout,hcross,d1,Real.pi_gt_d6]
  exact hz

/-- Price a true owner-owner chord on the boundary of any mixed face, with exactly
fourteen ordinary edges on its long side. Restoring the chord from the two spokes
costs at most the area of that same named original face. -/
theorem fourteen_chord {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    (hk : 0<k ∧ k≤11) (h14 : k+14=D.B) (hU : D.rho<upperRadius)
    (he : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k)))
    (f : D.Face) (ha : D.boundary.owner i∈f.val) (hp : P.middle∈f.val)
    (hb : D.boundary.owner (path D i k)∈f.val) : 39 < (outsideFaces D P).card+1 := by
  let a:=point D i 0
  let b:=point D i k
  let p:=D.center P.middle
  have hz:=fourteen_cross D hU he (remaining_turn D P h14 hk.2 hU)
  have hcap := outside_faces_price D h14 hk.1 (by omega) P hU
  change arcCross D i k 14 + cross a p + cross p b ≤ _ at hcap
  have htr := triangle_cap a b p (D.witness f) (D.witness_rods f ha) (D.witness_rods f hb) (D.witness_rods f hp)
  have eq : orient a b p = cross a b-cross a p-cross p b := by dsimp [orient,cross,vsub]; ring
  rw [eq] at htr
  have htr' : 2*(B16.Individual.triangleCap:ℝ)*D.rho^2≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
    have harg := mul_le_mul (show 2*(B16.Individual.triangleCap:ℝ)≤13/5 by norm_num [B16.Individual.triangleCap])
      (pow_le_pow_left₀ D.radius_nonneg hU.le 2) (sq_nonneg D.rho) (by norm_num)
    simpa [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadius] using harg
  by_contra! h
  have bound := mul_le_mul_of_nonneg_right (show ((outsideFaces D P).card:ℝ)+1≤39 by exact_mod_cast h)
    (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  linarith only [hz,htr,htr',hcap,bound]

/-- In a 17-owner diagram, two owners on any mixed triangle have a directed span of
one or two in one of the two directions. -/
theorem mixed_steps_seventeen {f : D.Face} {i j : Fin D.B} (h17 : D.B=17)
    (hN : D.m≤30) (hU : D.rho<upperRadius) (ha : D.boundary.owner i∈f.val)
    (hb : D.boundary.owner j∈f.val) (hne : D.boundary.owner i≠D.boundary.owner j)
    {p : Fin D.m} (hp : p∈D.interiorSites) (hpf : p∈f.val) :
    path D i 1=j ∨ path D j 1=i ∨ path D i 2=j ∨ path D j 2=i := by
  have eface {a b : Fin D.m} (he : a≠b) (h₁ : a∈f.val) (h₂ : b∈f.val) : VoronoiAdjacent D.center a b :=
    ⟨he,f.witness,f.witness_mem D.normalizedCover.no_three_collinear _ h₁,
      f.witness_mem D.normalizedCover.no_three_collinear _ h₂⟩
  have po (a : Fin D.B) : p≠D.boundary.owner a := fun h=>(Finset.mem_sdiff.mp hp).2 (h ▸ D.boundary.owner_boundary _)
  have he := eface hne ha hb
  have proper (u v : Fin D.B) (hu : D.boundary.owner u∈f.val) (hv : D.boundary.owner v∈f.val)
      (eu : VoronoiAdjacent D.center (D.boundary.owner u) (D.boundary.owner v)) : path D u 3≠v := by
    rintro rfl
    let P : Bridge D u (path D u 3) := ⟨p,hp,eface (po _).symm hu hpf,eface (po _) hpf hv⟩
    have contra := fourteen_chord D P (by decide) (by omega) hU eu f hu hpf hv
    have count := span_le_cap_faces D (by decide) (by omega) P
    have Euler := (diagram_faces D).2
    have htotal : (outsideFaces D P).card + (capFaces D P).card=D.faces.card := by
      rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
      exact Fintype.card_coe _
    omega
  obtain ⟨k,h₀,hk,hB,hpath⟩ | ⟨k,h₀,hk,hB,hpath⟩ :=
    shorter_order D i j (fun h=>hne (congrArg D.boundary.owner h)) (by omega)
  · have e : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k)) := hpath ▸ he
    have H := chord_span D (l:=D.B-k) (by omega) hU e
    have hn : k≠3 := by rintro rfl; exact proper i j ha hb he hpath
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
    · exact Or.inl hpath
    · exact Or.inr (Or.inr (Or.inl hpath))
  · have e : VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner (path D j k)) := hpath ▸ he.symm
    have H := chord_span D (l:=D.B-k) (by omega) hU e
    have hn : k≠3 := by rintro rfl; exact proper j i hb ha he.symm hpath
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
    · exact Or.inr (Or.inl hpath)
    · exact Or.inr (Or.inr (Or.inr hpath))

end
end DiskCovering.N30.Lower.Classification.ShortCaps
