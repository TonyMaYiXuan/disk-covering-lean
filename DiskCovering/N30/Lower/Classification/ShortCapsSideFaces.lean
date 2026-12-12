module

public import DiskCovering.N30.Lower.Classification.ShortCapsDegree
public import DiskCovering.N30.Lower.Classification.BoundaryFacePrices

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem side_mem {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {z : Fin D.m} (e : Edge D.center) (hev : e.val={P.middle,z})
    (h1 : capChain D P e=1) (hpz : VoronoiAdjacent D.center P.middle z) :
    ∃ f∈outsideFaces D P,P.middle∈f.val ∧ z∈f.val := by
  let E := edgeFaces D P.middle z
  have cardE : E.card=2 := interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp P.inside).2 hpz
  have heq : Finset.univ.filter (fun f : D.Face=>touch f e)=E := by
    ext f; simp [touch,hev,E,edgeFaces,Finset.insert_subset_iff]
  by_contra! hn
  have one (f : D.Face) (hf : f∈E) : coefficients D P f=1 := by
    have H := (Finset.mem_filter.mp hf).2
    have nz : coefficients D P f≠0 := by
      intro hh
      have ho : f∈outsideFaces D P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h=>(Finset.mem_filter.mp h).2 hh⟩
      exact hn f ho H.1 H.2
    have bit (v : ZMod 2) : v=0 ∨ v=1 := by fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl
    exact (bit _).resolve_left nz
  have hh := cap_edge D P e
  rw [h1,edgeCoefficient_eq_filter,heq,Finset.sum_congr rfl one] at hh
  have h21 : (2 : ZMod 2) = 1 := by simpa [cardE] using hh
  exact zero_ne_one (show (0 : ZMod 2) = 1 from h21)

/-- Each true separator rod has an actual original face on the residual side. This
remains valid if the two residual faces coincide. -/
theorem side_faces {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) (hk₀ : 0<k) (hk : k<D.B) :
    (∃ f∈outsideFaces D P,P.middle∈f.val ∧ D.boundary.owner i∈f.val) ∧
    (∃ f∈outsideFaces D P,P.middle∈f.val ∧ D.boundary.owner (path D i k)∈f.val) := by
  let a := D.boundary.owner i
  let b := D.boundary.owner (path D i k)
  let p := P.middle
  let L := edgeOfAdjacent P.left.symm
  let H := edgeOfAdjacent P.right.symm
  have Lv : L.val={p,a} := rfl
  have Hv : H.val={p,b} := Finset.pair_comm _ _
  have pn (j : Fin D.B) : p≠D.boundary.owner j := fun h=>(Finset.mem_sdiff.mp P.inside).2
    (show p∈unitBoundaryCells D.center from h ▸ D.boundary.owner_boundary j)
  have hdiff : a≠b := by
    intro h
    have eq : path D i 0=path D i k := D.boundary.owner_injective h
    have eq' := path_injOn D i (k:=k+1) (by omega) (Finset.mem_range.mpr (by omega : 0<k+1))
      (Finset.mem_range.mpr (by omega : k<k+1)) eq
    omega
  have neq : L≠H := by
    intro h
    have eq := congrArg Subtype.val h
    change L.val=H.val at eq
    rw [Lv,Hv] at eq
    have ha : a∈({p,b}:Finset _) := by rw [←eq]; simp
    simp [hdiff] at ha
    exact (pn i) ha.symm
  have arc (e : Edge D.center) (he : p∈e.val) : arcChain D i k e=0 := by
    simp only [arcChain,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    apply ite_eq_right
    intro H'; rw [H'] at he
    rcases Finset.mem_insert.mp he with h|h
    · exact pn _ h
    · exact pn _ (Finset.mem_singleton.mp h)
  have l0 := arc L (by rw [Lv]; simp)
  have h0 := arc H (by rw [Hv]; simp)
  have l1 : capChain D P L=1 := by
    change (arcChain D i k L+atom H L+atom L L)=1
    simp [l0,atom,neq]
  have h1 : capChain D P H=1 := by
    change (arcChain D i k H+atom H H+atom L H)=1
    simp [h0,atom,neq.symm]
  exact ⟨side_mem D P L Lv l1 P.left.symm,side_mem D P H Hv h1 P.right⟩

def faceAmount (f : D.Face) : ℝ := ∑ e∈directedEdges (positiveTriangle f),edgeFlux D e

/-- The true face adjoining a named rod receives its own length-dependent tangent.
Both possible orders of the face labels give the same absolute area. -/
theorem named_tangent {s u : ℚ} (hs : 0<s) (hu : 0<u) (f : D.Face) {p z : Fin D.m} (hpz : p≠z) (hp : p∈f.val)
    (hz : z∈f.val) (hU : D.rho<upperRadius) :
    faceAmount D f ≤ 2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.intercept s u:ℝ)*upperRadius^2 +
       (2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient s u:ℝ))*sqDist (D.center p) (D.center z) := by
  obtain ⟨j,hj,hup,huz⟩ := face_exists_third_label f p z
  have pos := DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have heq : faceAmount D f=|orient (D.center p) (D.center z) (D.center j)| := by
    rw [show faceAmount D f=_ from DiskCovering.N30.Lower.Classification.OwnerAreaBudget.face_flux_eq D f,
      DiskCovering.N30.Lower.B16.StarFaceGeometry.named_area hp hz hj hpz hup.symm huz.symm]
    field_simp [pos.ne']
  let q := 2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient s u:ℝ)
  have hh (a b : Fin D.m) (ha : a∈f.val) (hb : b∈f.val) :
      orient (D.center a) (D.center b) (D.center j) ≤ 2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.intercept s u:ℝ)*upperRadius^2 + q*sqDist (D.center a) (D.center b) := by
    have H := DiskCovering.N30.Lower.Classification.BoundaryFacePrices.cap _ _ _ _ hs hu
      (D.witness_rods f ha) (D.witness_rods f hb) (D.witness_rods f hj)
    have rad := pow_le_pow_left₀ D.radius_nonneg hU.le 2
    have pref : 0≤2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.intercept s u:ℝ) := by
      dsimp [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.intercept]; push_cast; positivity
    have cost := mul_le_mul_of_nonneg_left rad pref
    change _≤_+q*_ at H
    linarith only [H,cost]
  rw [heq]
  apply abs_le.mpr
  refine ⟨?_,hh p z hp hz⟩
  have H := hh z p hz hp
  have neg : orient (D.center z) (D.center p) (D.center j) =
      -orient (D.center p) (D.center z) (D.center j) := by dsimp [orient,vsub,cross]; ring
  rw [neg,sqDist_swap (D.center z) (D.center p)] at H
  linarith only [H]

theorem named_rod_charge (f : D.Face) {p z : Fin D.m} (hpz : p≠z) (hp : p∈f.val)
    (hz : z∈f.val) (hU : D.rho<upperRadius) :
    faceAmount D f ≤ 6.685*upperRadius^2 +
       (2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient 1.97 5.7:ℝ))*sqDist (D.center p) (D.center z) := by
  have h := named_tangent D (s:=1.97) (u:=5.7) (by norm_num) (by norm_num) f hpz hp hz hU
  norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.intercept] at h ⊢
  exact h

def rodSq {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : ℝ :=
  max (sqDist (D.center P.middle) (point D i 0)) (sqDist (D.center P.middle) (point D i k))

def sideRebate (v : ℝ) : ℝ :=
  max 0 ((DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-6.685*upperRadius^2-2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient 1.97 5.7:ℝ)*v)

theorem residual_with_rebate {i : Fin D.B} {k l : ℕ} (P : Bridge D i (path D i k))
    (ht : k+l=D.B) (h₀ : 0<k) (hk : k<D.B) (hU : D.rho<upperRadius) :
    arcCross D i k l + cross (point D i 0) (D.center P.middle) +
      cross (D.center P.middle) (point D i k) + sideRebate (rodSq D P) ≤
      ((outsideFaces D P).card:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
  obtain ⟨lh,rh⟩ := side_faces D P h₀ hk
  obtain ⟨f,hf,hh⟩ : ∃ f∈outsideFaces D P,faceAmount D f≤6.685*upperRadius^2+
      (2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient 1.97 5.7:ℝ))*rodSq D P := by
    dsimp only [rodSq]
    rcases le_total (sqDist (D.center P.middle) (point D i 0)) (sqDist (D.center P.middle) (point D i k)) with H|H
    · obtain ⟨f,hf,hp,hb⟩ := rh
      exact ⟨f,hf,by rw [max_eq_right H]; exact named_rod_charge D f P.right.1 hp hb hU⟩
    · obtain ⟨f,hf,hp,ha⟩ := lh
      exact ⟨f,hf,by rw [max_eq_left H]; exact named_rod_charge D f P.left.1.symm hp ha hU⟩
  have cost : faceAmount D f+sideRebate (rodSq D P)≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
    rw [sideRebate,add_max]
    exact max_le (by rw [add_zero]; exact face_charge_le D hU f) (by linarith only [hh])
  have part := Finset.sum_erase_add (outsideFaces D P) (faceAmount D) hf
  have budget := Finset.sum_le_sum (s:=(outsideFaces D P).erase f) (fun g _ => face_charge_le D hU g)
  change (∑ g∈(outsideFaces D P).erase f,faceAmount D g) ≤ _ at budget
  simp only [Finset.sum_const,nsmul_eq_mul] at budget
  have ct : (((outsideFaces D P).erase f).card:ℝ)+1=((outsideFaces D P).card:ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hf
  rw [outside_flux D ht h₀ hk P]
  change (∑ g∈outsideFaces D P,faceAmount D g)+_ ≤ _
  have tot := congrArg (fun a : ℝ=>a*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)) ct
  linarith only [budget,part,tot,cost]

end
end DiskCovering.N30.Lower.Classification.ShortCaps
