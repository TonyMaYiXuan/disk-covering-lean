module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
open Geometry.Basic (cross)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

/-- The cut after deleting the true ear tip `a + 1`, in original shell order. -/
def earComplement (a : Fin 11) : List (Fin 12 × Fin 12) :=
  (List.ofFn fun i : Fin 11 =>
    if i = a then some (a.castSucc, (a+2).castSucc)
    else if i = a+1 then none else some (i.castSucc, (i+1).castSucc)).filterMap id

noncomputable section

private theorem rim_edge {n : Nat} {c : Fin n → Point} {Q : Finset (Fin n)}
    {label : Fin 12 ↪ Fin n} (hrim : rim c Q = shellEdges label) (i : Fin 11) :
    (label i.castSucc, label (i+1).castSucc) ∈ rim c Q := by
  rw [hrim]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem actual_face_value {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {label : Fin 12 ↪ Fin n}
    (hrim : rim c Q = shellEdges label) (i : Fin 11) (d : Fin 12)
    (hd : label d ∈ Q) (hna : d ≠ i.castSucc) (hnb : d ≠ (i+1).castSucc)
    (f : VoronoiFace c) (hf : f.val = {label i.castSucc, label (i+1).castSucc, label d}) :
    f ∈ faces c Q ∧
    (∑ e ∈ directedEdges (positiveTriangle f), cross (c e.1) (c e.2)) =
      cross (c (label i.castSucc)) (c (label (i+1).castSucc)) +
        cross (c (label (i+1).castSucc)) (c (label d)) + cross (c (label d)) (c (label i.castSucc)) := by
  have he := rim_edge hrim i
  obtain ⟨ha,hb,hab,_⟩ := rim_endpoints h he
  have hm : f ∈ faces c Q := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hf, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha (And.intro hb hd)
  have hcase := (directed_or_swap_iff (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c) (positiveTriangle f)
    (positiveTriangle_valid h f) _ _).mpr ⟨hab,
      by rw [positiveTriangle_vertices, hf]; simp,
      by rw [positiveTriangle_vertices, hf]; simp⟩
  refine ⟨hm, face_value_of_edge h f hf (label.injective.ne hna) (label.injective.ne hnb) ?_⟩
  rcases hcase with he' | he'
  · exact he'
  · exact False.elim ((Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f,hm,he'⟩))

private theorem cut_bound {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) (label : Fin 12 ↪ Fin n)
    (hrim : rim c Q = shellEdges label) (F : Finset (VoronoiFace c))
    (hF : F ⊆ faces c Q) (h11 : (faces c Q).card = 11) :
    ((∑ i : Fin 11, cross (c (label i.castSucc)) (c (label (i+1).castSucc))) -
      ∑ f ∈ F, ∑ e ∈ directedEdges (positiveTriangle f), cross (c e.1) (c e.2)) / 2 ≤
      ((11 - F.card : Nat) : ℝ) * (3 * Real.sqrt 3 / 4) * r^2 := by
  have hbound := complement_budget h Q F hF h11
  rw [hrim, shellEdges, Finset.sum_image] at hbound
  · linarith only [hbound]
  · intro i _ j _ he
    exact Fin.castSucc_injective 11 (label.injective (congrArg Prod.fst he))

private theorem sum_option_map {α β : Type} (l : List α) (next : α → Option β) (v : β → ℝ) :
    ((l.filterMap next).map v).sum = (l.map fun i => ((next i).map v).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => cases hi : next i <;> simp [hi, ih]

private theorem ear_cut_identity (v : Fin 12 → Point) (a : Fin 11) :
    ((∑ i : Fin 11, cross (v i.castSucc) (v (i+1).castSucc)) -
      (cross (v a.castSucc) (v (a+1).castSucc) + cross (v (a+1).castSucc) (v (a+2).castSucc) +
        cross (v (a+2).castSucc) (v a.castSucc))) / 2 = polygonArea v (earComplement a) := by
  let edge (i : Fin 11) := cross (v i.castSucc) (v (i+1).castSucc)
  let chord := cross (v a.castSucc) (v (a+2).castSucc)
  have ha : a ≠ a+1 := by
    intro he
    have hv := congrArg Fin.val he
    simp [Fin.val_add] at hv
    omega
  unfold polygonArea earComplement
  rw [List.ofFn_eq_map, List.filterMap_map, sum_option_map, ← List.ofFn_eq_map, List.sum_ofFn]
  change ((∑ i, edge i) - _) / 2 = _
  have step (i : Fin 11) : ((if i = a then some (a.castSucc, (a+2).castSucc)
        else if i = a+1 then none else some (i.castSucc, (i+1).castSucc)).map
          (fun e => cross (v e.1) (v e.2))).getD 0 =
        edge i + (if i = a then chord - edge a else 0) - (if i = a+1 then edge (a+1) else 0) := by
    by_cases hi : i = a
    · subst i
      simp [ha, chord]
    · by_cases hj : i = a+1
      · subst i
        simp [Ne.symm ha]
      · simp [hi, hj, edge]
  simp_rw [Function.comp_apply, id_eq, step]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hstep : a+1+1 = a+2 := by rw [add_assoc]; rfl
  simp only [edge, chord, hstep, cross]
  ring

/-- A true consecutive ear leaves ten original central faces. -/
theorem ear_area_budget {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (D : Data c (originalBlock root))
    (h11 : D.size = 11) (label : Fin 12 ↪ Fin 28)
    (hrim : rim c (originalBlock root) = shellEdges label)
    (a : Fin 11) (f : VoronoiFace c)
    (hf : f.val = {label a.castSucc, label (a+1).castSucc, label (a+2).castSucc}) :
    polygonArea (c ∘ label) (earComplement a) ≤ 10 * (3 * Real.sqrt 3 / 4) * r^2 := by
  have ne0 : (a+2).castSucc ≠ a.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp [Fin.val_add] at hv
    omega
  have ne1 : (a+2).castSucc ≠ (a+1).castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp [Fin.val_add] at hv
    omega
  obtain ⟨hm, hv⟩ := actual_face_value h hrim a (a+2).castSucc
    (rim_endpoints h (rim_edge hrim (a+2))).1 ne0 ne1 f hf
  have hsub : {f} ⊆ faces c (originalBlock root) := Finset.singleton_subset_iff.mpr hm
  have bound := cut_bound h _ label hrim {f} hsub (patch_size h C h16 root hroot D h11).2
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.reduceSub, Nat.cast_ofNat, hv] at bound
  simpa only [← ear_cut_identity, Function.comp_apply] using bound

def fanStart (i : Fin 3) : Fin 11 := ⟨6+i.val, by omega⟩

/-- The three original faces from shell edge 6→7 through 8→9 and the same deep site. -/
def fanFace (i : Fin 3) : Fin 12 × Fin 12 × Fin 12 :=
  ((fanStart i).castSucc, (fanStart i+1).castSucc, 11)

def fanComplement : List (Fin 12 × Fin 12) :=
  [(9,10), (10,0), (0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,11), (11,9)]

private def fanValue (v : Fin 12 → Point) (i : Fin 3) : ℝ :=
  let (a,b,d) := fanFace i
  cross (v a) (v b) + cross (v b) (v d) + cross (v d) (v a)

private theorem fan_cut_identity (v : Fin 12 → Point) :
    ((∑ i : Fin 11, cross (v i.castSucc) (v (i+1).castSucc)) - (∑ i : Fin 3, fanValue v i)) / 2 =
      polygonArea v fanComplement := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change
    (cross (v 0) (v 1) + (cross (v 1) (v 2) + (cross (v 2) (v 3) +
      (cross (v 3) (v 4) + (cross (v 4) (v 5) + (cross (v 5) (v 6) +
      (cross (v 6) (v 7) + (cross (v 7) (v 8) + (cross (v 8) (v 9) +
      (cross (v 9) (v 10) + (cross (v 10) (v 0) + 0)))))))))) -
      (fanValue v 0 + (fanValue v 1 + (fanValue v 2 + 0)))) / 2 = _
  have h0 : fanValue v 0 = cross (v 6) (v 7) + cross (v 7) (v 11) + cross (v 11) (v 6) := rfl
  have h1 : fanValue v 1 = cross (v 7) (v 8) + cross (v 8) (v 11) + cross (v 11) (v 7) := rfl
  have h2 : fanValue v 2 = cross (v 8) (v 9) + cross (v 9) (v 11) + cross (v 11) (v 8) := rfl
  simp [h0,h1,h2,polygonArea,fanComplement,cross]
  ring

/-- Three actual consecutive deep faces leave a central complement of eight faces. -/
theorem fan_area_budget {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (D : Data c (originalBlock root))
    (h11 : D.size = 11) (label : Fin 12 ↪ Fin 28) (hdeep : label 11 = root.val)
    (hrim : rim c (originalBlock root) = shellEdges label)
    (f : Fin 3 → VoronoiFace c)
    (hf : ∀ i, (f i).val = {label (fanFace i).1, label (fanFace i).2.1, label (fanFace i).2.2}) :
    polygonArea (c ∘ label) fanComplement ≤ 8 * (3 * Real.sqrt 3 / 4) * r^2 := by
  let Q := originalBlock root
  let value (g : VoronoiFace c) := ∑ e ∈ directedEdges (positiveTriangle g), cross (c e.1) (c e.2)
  have hface (i : Fin 3) : f i ∈ faces c Q ∧ value (f i) = fanValue (c ∘ label) i := by
    exact actual_face_value h hrim (fanStart i) 11 (hdeep.symm ▸ origin_mem root)
      (by intro he; have hv := congrArg Fin.val he; exact (Nat.ne_of_lt (fanStart i).isLt) hv.symm)
      (by intro he; have hv := congrArg Fin.val he; exact (Nat.ne_of_lt (fanStart i+1).isLt) hv.symm)
      (f i) (hf i)
  let vertices (i : Fin 3) : Finset (Fin 12) := {(fanFace i).1, (fanFace i).2.1, (fanFace i).2.2}
  have hvertices (i : Fin 3) : (f i).val = (vertices i).map label := by
    simpa [vertices] using hf i
  have hinj : Function.Injective f := by
    intro i j he
    have hv := congrArg Subtype.val he
    rw [hvertices i, hvertices j] at hv
    exact (show Function.Injective vertices from by decide) (Finset.map_injective label hv)
  let F := Finset.univ.image f
  have hsub : F ⊆ faces c Q := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact (hface i).1
  have hcount : F.card = 3 := by rw [show F = _ from rfl, Finset.card_image_of_injective _ hinj]; simp
  have hsum : (∑ g ∈ F, value g) = ∑ i, fanValue (c ∘ label) i := by
    rw [show F = _ from rfl, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_congr rfl (fun i _ => (hface i).2)
  have bound := cut_bound h Q label hrim F hsub (patch_size h C h16 root hroot D h11).2
  change ((∑ i : Fin 11, cross (c (label i.castSucc)) (c (label (i+1).castSucc))) -
    ∑ g ∈ F, value g) / 2 ≤ _ at bound
  rw [hsum,hcount] at bound
  simpa only [← fan_cut_identity, Function.comp_apply, Nat.reduceSub, Nat.cast_ofNat] using bound

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
