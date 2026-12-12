module

public import DiskCovering.N30.Lower.Classification.ShortCapsPair
public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def outerPair (t : Fin D.B) := (D.boundary.owner t,D.boundary.owner (D.boundary.next t))

theorem outerPair_injective : Function.Injective (outerPair D) :=
  fun _ _ h => D.boundary.owner_injective (congrArg Prod.fst h)

theorem outerRod_injective : Function.Injective (outerRod D) := by
  have hcount : 3 ≤ D.boundary.count :=
    (by decide : 3 ≤ 7).trans (D.boundary.seven_le_count D.normalizedCover D.rho_half)
  intro a b hab
  exact (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_injective D.boundary) hcount (congrArg Subtype.val hab)

theorem arc_value (i : Fin D.B) {k : ℕ} (hk : k ≤ D.B) (e : Edge D.center) :
    arcChain D i k e = ∑ t∈steps D i k, atom (outerRod D t) e := by
  rw [steps,Finset.sum_image (path_injOn D i hk)]
  simp [arcChain,Finset.sum_apply]

private theorem middle_ne_owner {i j : Fin D.B} (P : Bridge D i j) (t : Fin D.B) :
    P.middle ≠ D.boundary.owner t := by
  have h := (Finset.mem_sdiff.mp P.inside).2
  intro he
  exact h (he ▸ D.boundary.owner_boundary t)

private theorem outer_ne_middle {i j : Fin D.B} (P : Bridge D i j) (t : Fin D.B)
    (u : Fin D.m) (h : VoronoiAdjacent D.center u P.middle) :
    outerRod D t ≠ edgeOfAdjacent h := by
  intro he
  have hv : P.middle ∈ (outerRod D t).val := he ▸ (by simp [edgeOfAdjacent])
  rcases (Finset.mem_insert.mp hv) with ha | hb
  · exact middle_ne_owner D P t ha
  · exact middle_ne_owner D P _ (Finset.mem_singleton.mp hb)

private theorem cap_outer_value {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B)
    (P : Bridge D i (path D i k)) (t : Fin D.B) :
    capChain D P (outerRod D t) = if t∈steps D i k then 1 else 0 := by
  have hl : outerRod D t ≠ edgeOfAdjacent P.left.symm := by
    have hh := outer_ne_middle D P t _ P.left
    have he : edgeOfAdjacent P.left.symm = edgeOfAdjacent P.left :=
      Subtype.ext (Finset.pair_comm _ _)
    simpa only [he] using hh
  have hr := outer_ne_middle D P t _ P.right.symm
  change arcChain D i k (outerRod D t) + atom _ (outerRod D t) + atom _ (outerRod D t) = _
  rw [arc_value D i hk]
  simp [atom,hl,hr,(outerRod_injective D).eq_iff]

def capRim {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : Finset (Fin D.m × Fin D.m) :=
  boundaryEdges (capFaces D P) (fun f => directedEdges (positiveTriangle f))

theorem all_outer (t : Fin D.B) :
    outerPair D t ∈ boundaryEdges (Finset.univ : Finset D.Face)
      (fun f => directedEdges (positiveTriangle f)) := by
  rw [(diagram_faces D).1]
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- The original outer face on every short-arc edge belongs to the selected cap filling. -/
def selected (w : D.Face→ZMod 2) : Finset D.Face:=Finset.univ.filter (fun f=>w f≠0)

def selectedRim (w : D.Face→ZMod 2) :=
  boundaryEdges (selected D w) (fun f=>directedEdges (positiveTriangle f))

theorem boundary_mem_selected (w : D.Face→ZMod 2) (t : Fin D.B)
    (hcoef : edgeCoefficient w (outerRod D t)=1) :
    outerPair D t∈selectedRim D w := by
  classical
  let e := outerRod D t
  let a := D.boundary.owner t
  let b := D.boundary.owner (D.boundary.next t)
  obtain ⟨f,hf⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half t
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover f hf
  have htf : touch f e := by
    change ({a,b} : Finset (Fin D.m)) ⊆ f.val
    exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have hsing : (Finset.univ.filter (fun g : D.Face => touch g e)) = {f} := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hg
      apply DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover hab
        (D.boundary.switch_unit t) (D.boundary.switch_cells t).1 (D.boundary.switch_cells t).2
      · exact hg (by simp [e,outerRod,edgeOfAdjacent])
      · exact hg (by simp [e,outerRod,edgeOfAdjacent])
      · exact ha
      · exact hb
    · rintro rfl
      exact htf
  rw [edgeCoefficient_eq_filter,hsing,Finset.sum_singleton] at hcoef
  have hfmem : f ∈ selected D w := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [hcoef]; decide⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨f,hfmem,hf⟩,?_⟩
  intro he
  obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp (all_outer D t)).2
    (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hg⟩)

theorem arc_on_cap {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B)
    (P : Bridge D i (path D i k)) {t : Fin D.B} (ht : t ∈ steps D i k) :
    outerPair D t ∈ capRim D P := by
  apply boundary_mem_selected D (coefficients D P) t
  rw [cap_edge D P,cap_outer_value D hk P t,ite_eq_left ht]

/-- An unpaired directed cap edge has nonzero F₂ coefficient in the geometric two-rod cycle. -/
theorem selected_rim_nonzero (w : D.Face→ZMod 2) {a b : Fin D.m}
    (hrim : (a,b)∈selectedRim D w) :
    ∃ h : VoronoiAdjacent D.center a b,edgeCoefficient w (edgeOfAdjacent h)≠0 := by
  classical
  obtain ⟨hdir,hrev⟩ := Finset.mem_filter.mp hrim
  obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp hdir
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover f hfe
  let h : VoronoiAdjacent D.center a b := ⟨hab,f.witness,
    f.witness_mem D.normalizedCover.no_three_collinear a ha,
    f.witness_mem D.normalizedCover.no_three_collinear b hb⟩
  let e := edgeOfAdjacent h
  let F := Finset.univ.filter (fun g : D.Face => touch g e)
  have hfin : f∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩⟩
  have heq : (∑ g∈F,w g) = w f := by
    apply Finset.sum_eq_single_of_mem f hfin
    intro g hg hgf
    by_contra hnon
    have hgcap : g∈selected D w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnon⟩
    have hge := (Finset.mem_filter.mp hg).2
    have hga : a∈g.val := hge (by simp [e,edgeOfAdjacent])
    have hgb : b∈g.val := hge (by simp [e,edgeOfAdjacent])
    have hh := (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g) a b).mpr
      ⟨hab,positiveTriangle_vertices g ▸ hga,positiveTriangle_vertices g ▸ hgb⟩
    rcases hh with hh | hh
    · exact hgf (directed_edge_unique D.normalizedCover g f (a,b) hh hfe)
    · exact hrev (Finset.mem_biUnion.mpr ⟨g,hgcap,hh⟩)
  refine ⟨h,?_⟩
  rw [edgeCoefficient_eq_filter]
  change (∑ g∈F,w g) ≠ 0
  rw [heq]
  exact (Finset.mem_filter.mp hf).2

private theorem rim_nonzero {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {a b : Fin D.m} (hrim : (a,b)∈capRim D P) :
    ∃ h : VoronoiAdjacent D.center a b, capChain D P (edgeOfAdjacent h) ≠ 0 := by
  obtain ⟨h,non⟩:=selected_rim_nonzero D (coefficients D P) hrim
  exact ⟨h,(cap_edge D P _ ▸ non)⟩

theorem unordered_pair {a b x y : Fin D.m} (hab : a ≠ b)
    (h : ({a,b} : Finset (Fin D.m)) = {x,y}) :
    (a,b) = (x,y) ∨ (a,b) = (y,x) := by
  have ha : a ∈ ({x,y} : Finset (Fin D.m)) := h ▸ Finset.mem_insert_self _ _
  have hb : b ∈ ({x,y} : Finset (Fin D.m)) := by rw [←h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with hax | hay <;> rcases hb with hbx | hby
  · exact False.elim (hab (hax.trans hbx.symm))
  · exact Or.inl (Prod.ext hax hby)
  · exact Or.inr (Prod.ext hay hbx)
  · exact False.elim (hab (hay.trans hby.symm))

theorem cap_rim_support {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B)
    (P : Bridge D i (path D i k)) {a b : Fin D.m} (h : (a,b)∈capRim D P) :
    (∃ t∈steps D i k, (a,b)=outerPair D t) ∨
      ((a,b)=(D.boundary.owner i,P.middle) ∨ (a,b)=(P.middle,D.boundary.owner i)) ∨
      ((a,b)=(D.boundary.owner (path D i k),P.middle) ∨ (a,b)=(P.middle,D.boundary.owner (path D i k))) := by
  obtain ⟨e,he⟩ := rim_nonzero D P h
  by_cases ht : edgeOfAdjacent e = edgeOfAdjacent P.right.symm
  · exact Or.inr (Or.inr (unordered_pair D e.1 (congrArg Subtype.val ht)))
  by_cases hl : edgeOfAdjacent e = edgeOfAdjacent P.left.symm
  · exact Or.inr (Or.inl ((unordered_pair D e.1 (congrArg Subtype.val hl)).symm))
  change arcChain D i k _ + atom _ _ + atom _ _ ≠ 0 at he
  simp only [atom,ite_eq_right ht,ite_eq_right hl,add_zero] at he
  rw [arc_value D i hk] at he
  obtain ⟨t,hmem,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hed : edgeOfAdjacent e = outerRod D t := by
    by_contra hno
    exact hne (ite_eq_right hno)
  rcases unordered_pair D e.1 (congrArg Subtype.val hed) with hpos | hneg
  · exact Or.inl ⟨t,hmem,hpos⟩
  · obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
    have hh := (Finset.mem_filter.mp (all_outer D t)).2
    have hswap : (a,b) = (outerPair D t).swap := hneg
    exact False.elim (hh (Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hswap ▸ hf⟩))

/-- Summing an antisymmetric weight that vanishes on both rods leaves exactly the original
outer arc. Applicable to any such weight, including the shoelace weight after a vertex
potential is added. The directed boundary and all cancellations are actual face data. -/
theorem cap_stokes {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B) (P : Bridge D i (path D i k))
    (v : Fin D.m × Fin D.m → ℝ) (hv : ∀ a b,v (a,b)+v (b,a)=0)
    (h₁ : v (D.boundary.owner i,P.middle)=0)
    (h₂ : v (P.middle,D.boundary.owner (path D i k))=0) :
    (∑ f∈capFaces D P, ∑ e∈directedEdges (positiveTriangle f), v e) =
      ∑ t∈steps D i k, v (outerPair D t) := by
  have hsum := sum_faces_eq_boundary (capFaces D P) (fun f=>directedEdges (positiveTriangle f)) v
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => hv e.1 e.2)
  let I := (steps D i k).image (outerPair D)
  have hsub : I ⊆ capRim D P := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    exact arc_on_cap D hk P ht
  have hout (e : Fin D.m × Fin D.m) (he : e∈capRim D P) (hne : e∉I) : v e=0 := by
    obtain ⟨a,b⟩ := e
    rcases cap_rim_support D hk P he with ⟨t,ht,he⟩ | (he|he) | (he|he)
    · exact (hne (Finset.mem_image.mpr ⟨t,ht,he.symm⟩)).elim
    · rw [he]; exact h₁
    · rw [he]
      linarith only [hv (D.boundary.owner i) P.middle,h₁]
    · rw [he]
      linarith only [hv (D.boundary.owner (path D i k)) P.middle,h₂]
    · rw [he]; exact h₂
  calc
    _ = ∑ e∈capRim D P,v e := hsum
    _ = ∑ e∈I,v e := (Finset.sum_subset hsub hout).symm
    _ = _ := Finset.sum_image (outerPair_injective D).injOn

open B16.Individual.PhysicalFloor

theorem face_potential (f : D.Face) (g : Fin D.m → ℝ) :
    (∑ e ∈ directedEdges (positiveTriangle f), (g e.1-g e.2))=0 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  change (∑ e ∈ directedEdges t, (g e.1-g e.2))=0
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  ring

theorem arc_potential {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B) (g : Fin D.m → ℝ) :
    (∑ j∈steps D i k,(g (outerPair D j).1-g (outerPair D j).2)) =
      g (D.boundary.owner i)-g (D.boundary.owner (path D i k)) := by
  rw [steps,Finset.sum_image (path_injOn D i hk)]
  clear hk
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,path_step]
    dsimp only [outerPair]
    ring

theorem arc_cross_sum {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B) :
    (∑ t∈steps D i k,edgeCross D t) = arcCross D i 0 k := by
  rw [steps,Finset.sum_image (path_injOn D i hk)]
  simp only [arcCross,zero_add,point,path_step,edgeCross]

/-- Each original directed face integral is counted with coefficient one. The two
actual separator rods enter with exactly the reverse orientation of the cap boundary. -/
theorem cap_integral {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k < D.B)
    (P : Bridge D i (path D i k)) (wt : Fin D.m × Fin D.m → ℝ)
    (hwt : ∀ a b,wt (a,b)+wt (b,a)=0) :
    (∑ f∈capFaces D P, ∑ e∈directedEdges (positiveTriangle f),wt e) =
      (∑ j∈steps D i k,wt (outerPair D j)) - wt (D.boundary.owner i,P.middle) -
        wt (P.middle,D.boundary.owner (path D i k)) := by
  let a := D.boundary.owner i
  let b := D.boundary.owner (path D i k)
  let x := P.middle
  have hab : a≠b := by
    intro h
    have hp : path D i 0 = path D i k := D.boundary.owner_injective h
    have hh := path_injOn D i (show k+1 ≤ D.B by omega)
      (show 0∈Finset.range (k+1) by simp) (show k∈Finset.range (k+1) by simp) hp
    omega
  let g := fun n : Fin D.m =>
    if n=a then -wt (a,x) else if n=b then wt (x,b) else 0
  have ga : g a = -wt (a,x) := by simp [g]
  have gb : g b = wt (x,b) := by simp [g,hab.symm]
  have gx : g x = 0 := by simp [g,x,a,b,middle_ne_owner D P]
  let v := fun e : Fin D.m × Fin D.m => wt e+(g e.1-g e.2)
  have hv (s t : Fin D.m) : v (s,t)+v (t,s)=0 := by
    dsimp only [v]
    linarith only [hwt s t]
  have hl : v (a,x)=0 := by simp [v,ga,gx]
  have hr : v (x,b)=0 := by simp [v,gx,gb]
  have hs := cap_stokes D hk.le P v hv hl hr
  have hf (f : D.Face) : (∑ e∈directedEdges (positiveTriangle f),v e) =
      ∑ e∈directedEdges (positiveTriangle f),wt e := by
    simp only [v,Finset.sum_add_distrib,face_potential D f g,add_zero]
  simp_rw [hf] at hs
  simp only [v,Finset.sum_add_distrib,arc_potential D hk.le g] at hs
  change (∑ f∈capFaces D P, ∑ e∈directedEdges (positiveTriangle f),wt e) =
    (∑ t∈steps D i k,wt (outerPair D t))+(g a-g b) at hs
  rw [ga,gb] at hs
  linarith only [hs]

/-- The selected original faces have exactly the signed area of the short owner arc
closed by its two original rods. Translation by a vertex potential kills just those
two rods and preserves the oriented area of every individual triangle. -/
theorem cap_area {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k < D.B)
    (P : Bridge D i (path D i k)) :
    (∑ f∈capFaces D P, ∑ e∈directedEdges (positiveTriangle f),edgeFlux D e) =
      arcCross D i 0 k - cross (point D i 0) (D.center P.middle) -
        cross (D.center P.middle) (point D i k) := by
  have h := cap_integral D hk₀ hk P (edgeFlux D) (fun a b => by dsimp [edgeFlux,cross]; ring)
  change _ = (∑ t∈steps D i k,edgeCross D t) - _ - _ at h
  rw [arc_cross_sum D hk.le] at h
  exact h

def outsideFaces {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : Finset D.Face :=
  Finset.univ \ capFaces D P

theorem face_charge_le (hU : D.rho<upperRadius) (f : D.Face) :
    (∑ e∈directedEdges (positiveTriangle f),edgeFlux D e) ≤ (DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
    have hh := B16.Individual.PhysicalFloor.face_flux D f
    have hr := pow_le_pow_left₀ D.radius_nonneg hU.le 2
    have hcp : 2*(B16.Individual.triangleCap:ℝ) ≤ 13/5 := by norm_num [B16.Individual.triangleCap]
    have h₁ := mul_le_mul_of_nonneg_right hcp (sq_nonneg D.rho)
    have h₂ := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 13/5)
    change _ ≤ ((13/5*upperRadiusQ^2:ℚ):ℝ)
    push_cast
    exact hh.trans (h₁.trans h₂)

theorem outside_flux {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk₀ : 0 < k) (hk : k < D.B) (P : Bridge D i (path D i k)) :
    arcCross D i k l + cross (point D i 0) (D.center P.middle) +
      cross (D.center P.middle) (point D i k) =
      ∑ f∈outsideFaces D P,∑ e∈directedEdges (positiveTriangle f),edgeFlux D e := by
  let φ := fun f : D.Face => ∑ e∈directedEdges (positiveTriangle f),edgeFlux D e
  have hsplit := Finset.sum_sdiff (Finset.subset_univ (capFaces D P)) (f:=φ)
  have hcap := cap_area D hk₀ hk P
  have hall := sum_faces_eq_boundary (Finset.univ : Finset D.Face) (fun f=>directedEdges (positiveTriangle f))
    (edgeFlux D) (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [edgeFlux,cross]; ring)
  rw [(diagram_faces D).1,outerEdges] at hall
  change (∑ f, φ f) = ∑ e∈Finset.univ.image (outerPair D), edgeFlux D e at hall
  rw [Finset.sum_image (outerPair_injective D).injOn] at hall
  have hsteps : steps D i D.B=Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [steps_card D i le_rfl,Fintype.card_fin])
  have hfull := arc_cross_sum D (i:=i) (k:=D.B) le_rfl
  rw [hsteps] at hfull
  have hsum : arcCross D i 0 D.B = arcCross D i 0 k + arcCross D i k l := by
    calc
      _ = arcCross D i 0 (k+l) := congrArg (arcCross D i 0) ht.symm
      _ = _ := by simp only [arcCross,zero_add,Finset.sum_range_add]
  change (∑ f, φ f) = ∑ t, edgeCross D t at hall
  change (∑ f∈outsideFaces D P,φ f) + (∑ f∈capFaces D P,φ f) = ∑ f,φ f at hsplit
  change (∑ f∈capFaces D P,φ f) = _ at hcap
  change _ = ∑ f∈outsideFaces D P,φ f
  linarith only [hfull,hsum,hall,hsplit,hcap]

theorem outside_faces_price {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk₀ : 0 < k) (hk : k < D.B) (P : Bridge D i (path D i k)) (hU : D.rho < upperRadius) :
    arcCross D i k l + cross (point D i 0) (D.center P.middle) +
      cross (D.center P.middle) (point D i k) ≤
      ((outsideFaces D P).card:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
  rw [outside_flux D ht hk₀ hk P]
  have H := Finset.sum_le_sum (s:=outsideFaces D P) (fun f _=>face_charge_le D hU f)
  simpa only [Finset.sum_const,nsmul_eq_mul] using H

/-- All four single-cap rows now give strict counts of original faces outside the
geometrically selected cap, without supplying a polygon filling or a face budget. -/
theorem outside_faces_count {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk₀ : 0 < k) (hk : k < D.B) (hshort : k ≤ 11) (P : Bridge D i (path D i k))
    (hU : D.rho < upperRadius) (j : Fin 4) (hl : l=12+j.val) :
    ((Price.single j).faces:ℝ) < ((outsideFaces D P).card:ℝ) := by
  have h := (Price.single_cap_price D P ht hshort hU j hl).trans_le
    (outside_faces_price D ht hk₀ hk P hU)
  exact lt_of_mul_lt_mul_right h (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ])

end
end DiskCovering.N30.Lower.Classification.ShortCaps
