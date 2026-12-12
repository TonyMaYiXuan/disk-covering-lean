module

public import DiskCovering.N28.Lower.B18.UniformRim
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

namespace DiskCovering.N28.Lower.B18.UniformRim
open Root (upperRadius)
open Geometry.Basic (cross)

open Classification.ActualCentral
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Rod.TwoLayerBoundaryCount Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section

variable {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} {A : Frame c r C}
variable (L : Layout A)

def Layout.vertex : Fin 9 ↪ Fin 28 := L.shell.toEmbedding.trans A.rim.vertex

theorem Layout.vertex_mem (i : Fin 9) : L.vertex i ∈ originalBlock A.root :=
  (Finset.mem_inter.mp (A.rim.vertex_mem (L.shell i))).1

theorem Layout.root_ne (i : Fin 9) : A.root.val ≠ L.vertex i := by
  intro he
  exact A.rootDeep (he.symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (L.shell i))).2)

theorem deep_singleton (hd : (deepSites c).card = 1) : deepSites c = {A.root.val} := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hd
  have hr : A.root.val ∈ deepSites c := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  rw [hi, Finset.mem_singleton] at hr
  rw [hr,hi]

include L in
theorem Layout.patch_count (h18 : C.count = 18) :
    (faces c (originalBlock A.root)).card = 9 := by
  have hQ := (A.saturated (by omega)).1
  have hI := boundary_card_add_interior_card c
  rw [← C.count_eq_boundary_card, h18, ← hQ] at hI
  have hsize : A.rim.size = 9 := by simpa using (Fintype.card_congr L.shell).symm
  have hf := A.faces
  let e : ↑(faces c (originalBlock A.root)) ≃ Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock A.root) :=
    ⟨fun f => ⟨f.val, (Finset.mem_filter.mp f.property).2⟩,
      fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hm := Fintype.card_congr e
  rw [Fintype.card_coe, Geometry.CentralPatch.CentralPatchEuler.face_card] at hm
  omega

def Layout.earLabels (i : Fin 9) : Finset (Fin 28) :=
  {L.vertex i,L.vertex (i+1),L.vertex (i+2)}

def Layout.Ear (i : Fin 9) : Prop := ∃ f : VoronoiFace c, f.val = L.earLabels i

theorem Layout.ear_subset (i : Fin 9) : L.earLabels i ⊆ originalBlock A.root := by
  simp [Layout.earLabels, Finset.insert_subset_iff, L.vertex_mem]

theorem Layout.ear_root_absent (i : Fin 9) : A.root.val ∉ L.earLabels i := by
  simp [Layout.earLabels, L.root_ne]

theorem Layout.ear_labels_inj : Function.Injective L.earLabels := by
  intro i j h
  have eq : ({i,i+1,i+2} : Finset (Fin 9)) = {j,j+1,j+2} := by
    apply Finset.map_injective L.vertex
    simpa only [Layout.earLabels,Finset.map_insert,Finset.map_singleton] using h
  exact (show ∀ i j : Fin 9, ({i,i+1,i+2} : Finset (Fin 9)) = {j,j+1,j+2} → i = j by
    decide +kernel) i j eq

theorem Layout.shell_face_ear (hr : r ≤ upperRadius) (hd : (deepSites c).card = 1)
    (f : VoronoiFace c) (hf : f.val ⊆ originalBlock A.root) (hn : A.root.val ∉ f.val) :
    ∃ i, f.val = L.earLabels i := by
  obtain ⟨i,hm⟩ := B16.LowDegree.ElevenShell.OriginalShellSpan.face_in_short_arc_of_size
    A.rim A.diagram.normalized hr C A.rootDeep (deep_singleton hd (A := A)) L.shell_next f hf hn
  refine ⟨i,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨k,hk,he⟩ := hm x hx
    have hs : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hs with rfl | rfl | rfl
    · rw [he]
      change L.vertex (i+0) ∈ L.earLabels i
      simp [Layout.earLabels]
    · rw [he]
      change L.vertex (i+1) ∈ L.earLabels i
      simp [Layout.earLabels]
    · rw [he]
      change L.vertex (i+2) ∈ L.earLabels i
      simp [Layout.earLabels]
  · have h1 : ∀ i : Fin 9, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by decide +kernel
    obtain ⟨h01,h02,h12⟩ := h1 i
    simp [Layout.earLabels,f.card,L.vertex.injective.ne h01,L.vertex.injective.ne h02,
      L.vertex.injective.ne h12]

def Layout.rimFace (i : Fin 9) := A.rim.insideFace (L.shell i)

theorem Layout.rimFace_edge (i : Fin 9) :
    (L.vertex i,L.vertex (i+1)) ∈ directedEdges (positiveTriangle (L.rimFace i)) := by
  simpa only [Layout.vertex, Layout.rimFace, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    L.shell_next] using A.rim.inside_edge (L.shell i)

theorem Layout.rimFace_pair (i : Fin 9) :
    L.vertex i ∈ (L.rimFace i).val ∧ L.vertex (i+1) ∈ (L.rimFace i).val := by
  obtain ⟨_,_,hl,hr,_,_,_,_⟩ := directed_edge_owners A.diagram.normalized _ (L.rimFace_edge i)
  exact ⟨hl,hr⟩

theorem Layout.rimFace_unique (i : Fin 9) (f : VoronoiFace c)
    (hf : f.val ⊆ originalBlock A.root) (ha : L.vertex i ∈ f.val) (hb : L.vertex (i+1) ∈ f.val) :
    f = L.rimFace i := by
  let P := pairFaces c (originalBlock A.root) (L.vertex i) (L.vertex (i+1))
  have hrim : (L.vertex i,L.vertex (i+1)) ∈ rim c (originalBlock A.root) := by
    rw [A.rim.rim_complete]
    exact Finset.mem_image.mpr ⟨L.shell i,Finset.mem_univ _, by
      simp [Layout.vertex,L.shell_next]⟩
  have hc : P.card = 1 := pair_card_one_of_rim A.diagram.normalized hrim
  apply Finset.card_le_one.mp hc.le f (mem_pairFaces.mpr ⟨hf,ha,hb⟩)
  exact mem_pairFaces.mpr ⟨A.rim.inside_subset _,L.rimFace_pair i⟩

theorem Layout.ear_rimFace {i : Fin 9} (he : L.Ear i) :
    (L.rimFace i).val = L.earLabels i := by
  obtain ⟨f,hf⟩ := he
  have h := L.rimFace_unique i f (hf.symm ▸ L.ear_subset i)
    (by simp [hf,Layout.earLabels]) (by simp [hf,Layout.earLabels])
  exact h ▸ hf

theorem Layout.ears_nonadjacent {i : Fin 9} (he : L.Ear i) (nextEar : L.Ear (i+1)) : False := by
  obtain ⟨f,hf⟩ := he
  have h := L.rimFace_unique (i+1) f (hf.symm ▸ L.ear_subset i)
    (by simp [hf,Layout.earLabels]) (by simp [hf,Layout.earLabels,add_assoc])
  have heq : (L.rimFace (i+1)).val = L.earLabels i := h ▸ hf
  have hi := L.ear_labels_inj (heq.symm.trans (L.ear_rimFace nextEar))
  exact (show ∀ i : Fin 9, i ≠ i+1 by decide +kernel) i hi

theorem Layout.wheel_face
    (hr : r ≤ upperRadius) (hd : (deepSites c).card = 1) (noEars : ∀ i, ¬ L.Ear i) (i : Fin 9) :
    (L.rimFace i).val = {L.vertex i,L.vertex (i+1),A.root.val} := by
  have hdeep : A.root.val ∈ (L.rimFace i).val := by
    by_contra hnot
    obtain ⟨j,hj⟩ := L.shell_face_ear hr hd (L.rimFace i) (A.rim.inside_subset _) hnot
    exact noEars j ⟨L.rimFace i,hj⟩
  have pair_ne : ∀ i : Fin 9, i ≠ i+1 := by decide +kernel
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,(L.rimFace_pair i).1,(L.rimFace_pair i).2,hdeep]
  · simp [(L.rimFace i).card,L.vertex.injective.ne (pair_ne i),(L.root_ne i).symm,
      (L.root_ne (i+1)).symm]

def Layout.shellArea : ℝ :=
  (∑ i : Fin 9, cross (c (L.vertex i)) (c (L.vertex (i+1)))) / 2

def Layout.earArea (i : Fin 9) : ℝ :=
  (cross (c (L.vertex i)) (c (L.vertex (i+1))) +
    cross (c (L.vertex (i+1))) (c (L.vertex (i+2))) +
    cross (c (L.vertex (i+2))) (c (L.vertex i))) / 2

theorem Layout.shellArea_eq :
    L.shellArea = ∑ f ∈ faces c (originalBlock A.root), Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  let weight : Fin 28 × Fin 28 → ℝ := fun e => cross (c e.1) (c e.2)
  have hsum := sum_faces_eq_boundary (faces c (originalBlock A.root))
    (fun f => directedEdges (positiveTriangle f)) weight
    (fun f _ g _ e hf hg => directed_edge_unique A.diagram.normalized f g e hf hg)
    (fun e _ => by simp [weight,cross,Prod.swap]; ring)
  change _ = ∑ e ∈ rim c (originalBlock A.root), weight e at hsum
  rw [A.rim.rim_complete,Finset.sum_image (by
    intro i _ j _ he
    exact A.rim.vertex.injective (congrArg Prod.fst he))] at hsum
  have hread := L.shell.sum_comp (fun i => weight
    (A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i)))
  have e : (∑ i : Fin 9, cross (c (L.vertex i)) (c (L.vertex (i+1)))) =
      ∑ i : Fin A.rim.size, weight (A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i)) := by
    simpa only [weight, Layout.vertex, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      L.shell_next] using hread
  simpa only [Layout.shellArea, Geometry.UnitDiskVoronoi.VoronoiStarArea.area, ←Finset.sum_div, e] using
    congrArg (· / 2) hsum.symm

theorem Layout.earArea_eq {i : Fin 9} (he : L.Ear i) :
    L.earArea i = Geometry.UnitDiskVoronoi.VoronoiStarArea.area (L.rimFace i) := by
  have hn : ∀ i : Fin 9, i+2 ≠ i ∧ i+2 ≠ i+1 := by decide +kernel
  have he := B16.LowDegree.ElevenShell.face_value_of_edge A.diagram.normalized _
    (L.ear_rimFace he) (L.vertex.injective.ne (hn i).1) (L.vertex.injective.ne (hn i).2)
    (L.rimFace_edge i)
  exact congrArg (· / 2) he.symm

/-- Paying for a list of distinct original ears leaves exactly the
remaining face-count budget. -/
theorem Layout.remaining_area (h18 : C.count = 18) (ears : Finset (Fin 9))
    (has : ∀ i ∈ ears, L.Ear i) :
    L.shellArea - (∑ i ∈ ears, L.earArea i) ≤
      ((9-ears.card : ℕ) : ℝ)*(3*Real.sqrt 3/4)*r^2 := by
  let cut := ears.image L.rimFace
  have sub : cut ⊆ faces c (originalBlock A.root) := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩
  have inj : Set.InjOn L.rimFace ↑ears := by
    intro i hi j hj he
    apply L.ear_labels_inj
    rw [← L.ear_rimFace (has i hi), ← L.ear_rimFace (has j hj), he]
  have hc : cut.card = ears.card := Finset.card_image_of_injOn inj
  have hs : (∑ f ∈ cut, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) = ∑ i ∈ ears, L.earArea i := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl (fun i hi => (L.earArea_eq (has i hi)).symm)
  rw [L.shellArea_eq, ← hs, ← Finset.sum_sdiff sub, add_sub_cancel_right]
  calc
    _ ≤ ∑ f ∈ faces c (originalBlock A.root) \ cut, 3*Real.sqrt 3/4*r^2 := by
      apply Finset.sum_le_sum
      intro f _
      have h := Classification.FaceBudget.face_bound A.diagram.normalized f
      dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.area]
      linarith only [h]
    _ = _ := by simp [Finset.card_sdiff_of_subset sub, L.patch_count h18, hc, mul_assoc]

/-- With exactly one original ear the remaining eight faces are the full
star at the same deep site. The sharp area cap is the existing star
tangent at the mean angle π/4. -/
theorem Layout.unique_ear_area (h18 : C.count = 18)
    (hr : r ≤ upperRadius) (hd : (deepSites c).card = 1) {i : Fin 9}
    (he : L.Ear i) (only : ∀ j, L.Ear j → j = i) :
    L.shellArea - L.earArea i ≤ (96568542495/10000000000 : ℝ)*r^2 := by
  let f := L.rimFace i
  let S := (Finset.univ : Finset (VoronoiFace c)).filter fun g => A.root.val ∈ g.val
  have hf : f ∈ faces c (originalBlock A.root) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩
  have hmiss : A.root.val ∉ f.val := by
    rw [show f.val = _ from L.ear_rimFace he]
    exact L.ear_root_absent i
  have hS : S = (faces c (originalBlock A.root)).erase f := by
    ext g
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨_,hdg⟩
      exact ⟨fun e => hmiss (e ▸ hdg), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Geometry.CentralPatch.CentralPatchLink.deep_face_subset A.diagram.normalized
          A.root (origin_mem A.root) A.rootDeep g hdg⟩⟩
    · rintro ⟨hne,hg⟩
      refine ⟨Finset.mem_univ _,?_⟩
      by_contra hdg
      obtain ⟨j,hj⟩ := L.shell_face_ear hr hd g (Finset.mem_filter.mp hg).2 hdg
      have hji := only j ⟨g,hj⟩
      rw [hji] at hj
      exact hne (Subtype.ext (hj.trans (L.ear_rimFace he).symm))
  have hc : Fintype.card (IncidentFace c A.root.val) = 8 := by
    let e : (S:Type) ≃ IncidentFace c A.root.val :=
      ⟨fun g => ⟨g.val,(Finset.mem_filter.mp g.property).2⟩,
       fun g => ⟨g.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
    have eq := Fintype.card_congr e
    rw [Fintype.card_coe, hS, Finset.card_erase_of_mem hf, L.patch_count h18] at eq
    exact eq.symm
  have hs := Finset.sum_erase_add (faces c (originalBlock A.root)) Geometry.UnitDiskVoronoi.VoronoiStarArea.area hf
  rw [← hS, ← L.shellArea_eq, ← L.earArea_eq he] at hs
  have hsum :
      (∑ g : IncidentFace c A.root.val, Geometry.UnitDiskVoronoi.VoronoiStarArea.area g.val) =
        ∑ g ∈ S, Geometry.UnitDiskVoronoi.VoronoiStarArea.area g :=
    (Finset.sum_subtype S (p := fun g => A.root.val ∈ g.val) (fun g => by simp [S])
      Geometry.UnitDiskVoronoi.VoronoiStarArea.area).symm
  rw [← hsum] at hs
  let a := Real.pi/4
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := ⟨by positivity,by dsimp [a]; linarith [Real.pi_pos]⟩
  have hdeg := Geometry.UnitDiskVoronoi.VoronoiStarBudget.incident_card_eq_neighbor_card A.diagram.normalized
    (mem_interiorSites.mp A.root.property)
  rw [hc] at hdeg
  have bound := Geometry.UnitDiskVoronoi.VoronoiStarArea.sum_affine A.diagram.normalized (mem_interiorSites.mp A.root.property)
    (Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a) (Geometry.UnitDiskVoronoi.VoronoiStarArea.height a-Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*a)
    (fun t ht => by linarith only [Geometry.UnitDiskVoronoi.VoronoiStarArea.supporting ha ht])
  rw [← hdeg] at bound
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] at bound
  have balance : (8:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(Geometry.UnitDiskVoronoi.VoronoiStarArea.height a-Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*a)) -
      Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*(2*Real.pi) = 8*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A - Geometry.UnitDiskVoronoi.VoronoiStarArea.height a) := by
    dsimp [a]
    ring
  norm_num only [Nat.cast_ofNat] at bound
  rw [balance] at bound
  have limit : 8*Geometry.UnitDiskVoronoi.VoronoiStarArea.height a ≤ (96568542495/10000000000 : ℝ) := by
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.height,a]
    rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have root : Real.sqrt 2 ≤ 1414213562375/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith only [sq,root]
  nlinarith only [bound,hs,mul_le_mul_of_nonneg_right limit (sq_nonneg r)]

end
end DiskCovering.N28.Lower.B18.UniformRim
