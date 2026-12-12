module

public import DiskCovering.N30.Lower.Classification.OwnerChordPrice
public import DiskCovering.N30.Lower.Classification.ShortCapsFilling
public import DiskCovering.N30.Lower.Classification.NineShellEars
public import DiskCovering.N30.Lower.Classification.InteriorStarCredit
meta import DiskCovering.N30.Lower.Classification.OwnerChordPrice
meta import DiskCovering.N30.Lower.Classification.ShortCapsFilling
meta import DiskCovering.N30.Lower.Classification.NineShellEars
meta import DiskCovering.N30.Lower.Classification.InteriorStarCredit

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.BoundaryFacePrices
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification.OwnerAreaBudget DiskCovering.N30.Lower.Classification.OwnerChordPrice DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

def intercept (s u : ℚ) : ℚ := s/4+u/2
def coefficient (s u : ℚ) : ℚ := 1/(4*s)+(1/u-u)/8

theorem cross_le (e v : Point) {t : ℝ} (ht : 0<t) :
    cross e v ≤ t*sqNorm v + sqNorm e/(4*t) := by
  apply (mul_le_mul_iff_right₀ (show 0<4*t by positivity)).mp
  rw [mul_add,mul_div_cancel₀ _ (by positivity : 4*t≠0)]
  dsimp [cross,sqNorm]
  nlinarith only [sq_nonneg (2*t*v.2-e.1),sq_nonneg (2*t*v.1+e.2)]

/-- Two tangent inequalities at the same face witness, with the original boundary chord. -/
theorem cap (x p q z : Point) {r : ℝ} {s u : ℚ}
    (hs : 0<s) (hu : 0<u)
    (hp : sqDist x p≤r^2) (hq : sqDist x q≤r^2) (hz : sqDist x z≤r^2) :
    orient p q z ≤ 2*(intercept s u:ℝ)*r^2 + 2*(coefficient s u:ℝ)*sqDist p q := by
  let e := vsub q p
  let m : Point := ((p.1+q.1)/2,(p.2+q.2)/2)
  have he : sqNorm e=sqDist p q := by dsimp [e,vsub,sqNorm,sqDist]; ring
  have hmid : sqNorm (vsub x m) ≤ r^2-sqDist p q/4 := by
    dsimp [m,sqNorm,sqDist,vsub] at hp hq ⊢
    nlinarith only [hp,hq]
  have hlast : sqNorm (vsub z x)≤r^2 := by
    change sqDist z x≤r^2
    rwa [sqDist_swap]
  have eq : orient p q z=cross e (vsub z x)+cross e (vsub x m) := by
    dsimp [orient,e,m,cross,vsub]; ring
  have hs' : 0 < (s : ℝ) := Rat.cast_pos.mpr hs
  have hu' : 0 < (u : ℝ) := Rat.cast_pos.mpr hu
  have hs₂ : 0<(s:ℝ)/2 := by positivity
  have H₁ := cross_le e (vsub z x) hs₂
  have H₂ := cross_le e (vsub x m) hu'
  rw [he] at H₁ H₂
  rw [eq]
  calc
    _ ≤ ((s:ℝ)/2*r^2 + sqDist p q/(4*((s:ℝ)/2))) +
        ((u:ℝ)*(r^2-sqDist p q/4) + sqDist p q/(4*(u:ℝ))) := by
      linarith only [H₁,H₂,mul_le_mul_of_nonneg_left hlast hs₂.le,mul_le_mul_of_nonneg_left hmid hu'.le]
    _ = _ := by dsimp [intercept,coefficient]; push_cast; field_simp [hs'.ne',hu'.ne']; ring

structure Terms where
  s : ℚ
  u : ℚ
  m : ℚ
  q : ℚ

def terms (b : Nat) : Terms :=
  if b=16 then ⟨1581/1000,1291/1000,1155/1000,17783/100000⟩
  else ⟨146/100,1067/1000,898/1000,9328/100000⟩

def price (t : Terms) : Row := ⟨t.m,t.q,coefficient t.s t.u⟩

def limit : ℚ := 1474/1000

def upper (b : Nat) : ℚ :=
  ((56-2*b : Nat):ℚ)*(12990382/10000000)-limit+b*intercept (terms b).s (terms b).u

def good (b : Nat) : Bool :=
  let t:=terms b
  check (price t) 16 0 (1/2) && decide (0<t.s ∧ 0<t.u ∧ 0≤t.m ∧
    0≤coefficient t.s t.u ∧ 0≤upper b ∧
    2*upperRadiusQ^2*upper b<t.m*(2*(3141592/1000000))-b*t.q)

private theorem prices_checked : good 16=true ∧ good 17=true := by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def face (i : Fin D.B) : D.Face :=
  (outer_edge_face D.boundary D.normalizedCover D.rho_half i).choose

theorem directed (i : Fin D.B) :
    (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈
      directedEdges (positiveTriangle (face D i)) :=
  (outer_edge_face D.boundary D.normalizedCover D.rho_half i).choose_spec

def outside : Finset D.Face := Finset.univ \ (Finset.univ.image (face D))

theorem face_cap (i : Fin D.B) (t : Terms) (hs : 0<t.s) (hu : 0<t.u) :
    (2*D.rho^2)*area (face D i) D.rho ≤ 2*(intercept t.s t.u:ℝ)*D.rho^2 +
      2*(coefficient t.s t.u:ℝ)*sqDist (D.center (D.boundary.owner i))
        (D.center (D.boundary.owner (D.boundary.next i))) := by
  let f:=face D i
  obtain ⟨z,hz,hp,hq,hpq,hqz,hpz,hor⟩ := directed_edge_owners D.normalizedCover f (directed D i)
  have H := cap (D.witness f) _ _ _ hs hu (D.witness_rods f hp) (D.witness_rods f hq) (D.witness_rods f hz)
  have hr := positive_radius D
  rw [named_area hp hq hz hpq hpz hqz,abs_of_pos hor,mul_div_cancel₀ _ (by positivity : 2*D.rho^2≠0)]
  exact H

private theorem whole_charged {b : Nat} (hB : D.B=b) (hU : D.rho<upperRadius)
    (ok : good b=true) (inj : Function.Injective (face D)) :
    ((terms b).m:ℝ)*(2*Real.pi)-(b:ℝ)*((terms b).q:ℝ) ≤
      (2*D.rho^2)*((∑ f∈outside D, area f D.rho)+(b:ℝ)*(intercept (terms b).s (terms b).u:ℝ)) := by
  let t:=terms b
  let p:=fun i => D.center (D.boundary.owner i)
  let g:=fun i => DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (D.boundary.next i))
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hc,hs,hu,hm,hb,_⟩ := ok
  have localBound (i : Fin D.B) : (t.m:ℝ)*g i-(t.q:ℝ) ≤ cross (p i) (p (D.boundary.next i)) -
      (2*D.rho^2)*area (face D i) D.rho+2*(intercept t.s t.u:ℝ)*D.rho^2 := by
    have H₁ := physical D hU (price t) hc hm hb i
    change (t.m:ℝ)*g i-(t.q:ℝ) ≤ cross (p i) (p (D.boundary.next i)) -
      2*(coefficient t.s t.u:ℝ)*sqDist (p i) (p (D.boundary.next i)) at H₁
    linarith only [H₁,face_cap D i t hs hu]
  have hw := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ i,g i/(2*Real.pi))=1 at hw
  rw [←Finset.sum_div] at hw
  have hturn : ∑ i,g i=2*Real.pi := by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hw
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localBound i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hturn,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  have split := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image (face D))) (f:=fun f => area f D.rho)
  change (∑ f∈outside D,area f D.rho)+_= _ at split
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)] at split
  change (t.m:ℝ)*(2*Real.pi)-(D.B:ℝ)*(t.q:ℝ) ≤ flux D - _+_ at H
  rw [flux_eq D, ←split] at H
  have charged : (t.m : ℝ) * (2 * Real.pi) - (D.B : ℝ) * (t.q : ℝ) ≤
      (2 * D.rho^2) * ((∑ f ∈ outside D, area f D.rho) +
        (D.B : ℝ) * (intercept t.s t.u : ℝ)) := by
    linarith only [H]
  rw [hB] at charged
  exact charged

/-- Distinct boundary faces leave less than the fee of a degree-nine star for every other face. -/
theorem residual_tax (hm : D.m=29) (bb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius)
    (inj : Function.Injective (face D)) : (∑ f∈outside D,tax D.rho f)<(limit:ℝ) := by
  let b:=D.B
  let t:=terms b
  have ok : good b=true := by
    rcases bb with h|h
    · simpa only [b,h] using prices_checked.1
    · simpa only [b,h] using prices_checked.2
  have H := whole_charged D rfl hU ok inj
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,hm₀,_,hu,hcut⟩ := ok
  have Hcut : 2*upperRadius^2*(upper b:ℝ)<(t.m:ℝ)*(2*(3141592/1000000))-(b:ℝ)*(t.q:ℝ) := by
    have hcast : ((2 * upperRadiusQ^2 * upper b : ℚ) : ℝ) <
        (((terms b).m * (2 * (3141592 / 1000000)) - (b : ℚ) * (terms b).q : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hcut
    change 2 * (upperRadiusQ : ℝ)^2 * (upper b : ℝ) < _
    dsimp only [t]
    push_cast at hcast
    exact hcast
  have πbound := mul_le_mul_of_nonneg_left (show 2*(3141592/1000000:ℝ)≤2*Real.pi by linarith [Real.pi_gt_d6])
    (Rat.cast_nonneg.mpr hm₀)
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image (face D)))
  change (outside D).card+_= _ at hc
  have hfaces : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, hfaces] at hc
  have he := (diagram_faces D).2
  have count : (outside D).card=56-2*b := by dsimp [b]; rcases bb with h|h <;> omega
  have mx : maximumArea ≤ 12990382/10000000 := by
    have hs : Real.sqrt 3≤17320509/10000000 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]; norm_num
    unfold maximumArea; linarith only [hs]
  by_contra! bad
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at bad
  have ha := mul_le_mul_of_nonneg_left mx (Nat.cast_nonneg (outside D).card)
  have harea : (∑ f∈outside D,area f D.rho)+(b:ℝ)*(intercept t.s t.u:ℝ) ≤ (upper b:ℝ) := by
    unfold upper; push_cast; rw [←count]; linarith only [bad,ha]
  have H₁ := mul_le_mul_of_nonneg_left harea (show 0≤2*D.rho^2 by positivity)
  have H₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D.radius_nonneg hU.le 2) (Rat.cast_nonneg.mpr hu)
  linarith only [H,Hcut,πbound,H₁,H₂]

theorem deep_star_outside {z : Fin D.m} (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z ⊆ outside D := by
  obtain ⟨hi,hd⟩ := Finset.mem_sdiff.mp hz
  intro f hf
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rintro hh
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨_,_,ha,_⟩ := directed_edge_owners D.normalizedCover (face D i) (directed D i)
  have ho := D.boundary.owner_boundary i
  have hn := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi
  have ne : z≠D.boundary.owner i := fun e => hn (e ▸ ho)
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior hi hd
    (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D _ ne ((mem_star _ _).mp hf) ha)) ho

theorem degree_eight {z : Fin D.m} (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center)
    (hm : D.m=29) (bb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius)
    (inj : Function.Injective (face D)) : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card≤8 := by
  let d := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card
  have hi := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have hcredit := B16.Individual.StarPayments.star_credit D hi
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (deep_star_outside D hz)
    (fun f _ _ => tax_nonneg D.normalizedCover (positive_radius D) f)
  have H := hcredit.trans_lt (hsub.trans_lt (residual_tax D hm bb hU inj))
  change (B16.Individual.StarPayments.credit d:ℝ)/1000<(limit:ℝ) at H
  change d≤8
  by_contra! h
  rcases Nat.eq_or_lt_of_le (show 9≤d by omega) with h9|h10
  · rw [←h9] at H; norm_num [B16.Individual.StarPayments.credit,limit] at H
  · have hk : 10≤d := by omega
    have dd : B16.Individual.StarPayments.credit d=2356 := by
      rw [show d = (d - 10) + 10 by omega]
      change (if 10 ≤ (d - 10) + 10 then 2356 else 0) = 2356
      exact ite_eq_left (by omega)
    rw [dd] at H; norm_num [limit] at H

/-- Two distinct boundary edges can charge the same original face only when
all three vertices of that face belong to the actual outer owner cycle. -/
theorem equal_owner_edge {i j : Fin D.B} (hij : face D i=face D j)
    (mixed : ∃ z∈(face D i).val,z∉unitBoundaryCells D.center) : i=j := by
  obtain ⟨z,hz,hi⟩ := mixed
  have endpoints (k : Fin D.B) (he : face D k=face D i) :
      (DiskCovering.N30.Lower.Classification.ShortCaps.outerRod D k).val=(face D i).val.erase z := by
    obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover _ (directed D k)
    rw [he] at ha hb
    change ({D.boundary.owner k,D.boundary.owner (D.boundary.next k)} : Finset _) = _
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_erase.mpr ⟨fun e => hi (e ▸ D.boundary.owner_boundary k),ha⟩
      · obtain rfl := Finset.mem_singleton.mp hx
        exact Finset.mem_erase.mpr ⟨fun e => hi (e ▸ D.boundary.owner_boundary _),hb⟩
    · rw [Finset.card_erase_of_mem hz,(face D i).card]; simp [hab]
  exact DiskCovering.N30.Lower.Classification.ShortCaps.outerRod_injective D (Subtype.ext ((endpoints i rfl).trans (endpoints j hij.symm).symm))

theorem injective_without_owner_face
    (h : ∀ f : D.Face, ∃ z∈f.val,z∉unitBoundaryCells D.center) : Function.Injective (face D) :=
  fun i _ eq => equal_owner_edge D eq (h (face D i))

theorem degree_or_owner_face (hm : D.m=29) (bb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius) :
    (∃ f : D.Face,f.val ⊆ unitBoundaryCells D.center) ∨
      ∀ z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card≤8 := by
  classical
  by_cases h : ∃ f : D.Face,f.val⊆unitBoundaryCells D.center
  · exact Or.inl h
  · right
    intro z hz
    apply degree_eight D hz hm bb hU
    apply injective_without_owner_face D
    intro f
    exact Finset.not_subset.mp fun hh => h ⟨f,hh⟩

end
end DiskCovering.N30.Lower.Classification.BoundaryFacePrices
