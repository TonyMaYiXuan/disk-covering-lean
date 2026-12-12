module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketIntervals
public import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

@[expose] public section

/-! Recover short pockets from the same original faces by filling a shell arc
and its chord in the field of order two. The shell step cochain identifies a
deep face over a missing step and prevents a short filling from containing
the deep star. -/

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketFilling

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.CentralPatch.CentralPatchIncidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketIntervals
open scoped Classical BigOperators

noncomputable section

structure Patch {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) where
  data : Data c Q
  order : Fin 11 ≃ Fin data.size
  next : ∀ i, order (i + 1) = finRotate data.size (order i)
  deep : Fin n
  deep_mem : deep ∈ Q
  deep_eq : deepSites c = {deep}
  interior : Q ⊆ interiorSites c

namespace Patch

variable {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)} {r : ℝ}
variable (P : Patch c Q) (h : NormalizedCover c r)

def v : Fin 11 ↪ Fin n := P.order.toEmbedding.trans P.data.vertex

theorem v_mem (i : Fin 11) : P.v i ∈ Q :=
  (Finset.mem_inter.mp (P.data.vertex_mem (P.order i))).1

theorem deep_ne (i : Fin 11) : P.deep ≠ P.v i := by
  have hdeep : P.deep ∈ deepSites c := by simp [P.deep_eq]
  intro he
  exact (Finset.mem_sdiff.mp hdeep).2
    (he.symm ▸ (Finset.mem_inter.mp (P.data.vertex_mem (P.order i))).2)

theorem vertex_cases {x : Fin n} (hx : x ∈ Q) :
    x = P.deep ∨ ∃ i, x = P.v i := by
  by_cases hS : x ∈ shellSites c
  · have hw : x ∈ Finset.univ.image P.data.vertex := by
      rw [P.data.vertex_image]
      exact Finset.mem_inter.mpr ⟨hx,hS⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
    exact Or.inr ⟨P.order.symm i, by simpa [v] using hi.symm⟩
  · exact Or.inl (by simpa [P.deep_eq] using
      (show x ∈ deepSites c from Finset.mem_sdiff.mpr ⟨P.interior hx,hS⟩))

include h in
theorem adjacent_step (i : Fin 11) : VoronoiAdjacent c (P.v i) (P.v (i + 1)) := by
  obtain ⟨_,_,ha,hb,hab,_,_,_⟩ :=
    directed_edge_owners h (P.data.insideFace (P.order i)) (P.data.inside_edge (P.order i))
  simpa only [v, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, P.next] using
    (show VoronoiAdjacent c (P.data.vertex (P.order i))
        (P.data.vertex (finRotate P.data.size (P.order i))) from
      ⟨hab, (P.data.insideFace (P.order i)).witness,
        (P.data.insideFace (P.order i)).witness_mem h.no_three_collinear _ ha,
        (P.data.insideFace (P.order i)).witness_mem h.no_three_collinear _ hb⟩)

def stepEdge (i : Fin 11) : Edge c := edgeOfAdjacent (P.adjacent_step h i)

def edgeWeight (target : Fin 11) (e : Edge c) : ZMod 2 :=
  if he : ∃ i j, e.val = {P.v i,P.v j} then
    weight target he.choose he.choose_spec.choose
  else 0

theorem edgeWeight_eq (target i j : Fin 11) (e : Edge c)
    (he : e.val = {P.v i,P.v j}) : P.edgeWeight target e = weight target i j := by
  let hex : ∃ i j, e.val = {P.v i,P.v j} := ⟨i,j,he⟩
  have hne (a b : Fin 11) (hab : e.val = {P.v a,P.v b}) : P.v a ≠ P.v b := by
    intro hn
    have hc := e.card
    simp [hab, hn] at hc
  have hp := (Geometry.FiniteComplex.FinitePolygonComplex.pair_eq_pair
    (hne _ _ hex.choose_spec.choose_spec) (hne i j he)).mp
    (hex.choose_spec.choose_spec.symm.trans he)
  simp only [edgeWeight, dite_eq_left hex]
  rcases hp with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact congrArg₂ (weight target) (P.v.injective hi) (P.v.injective hj)
  · exact (congrArg₂ (weight target) (P.v.injective hi) (P.v.injective hj)).trans
      (weight_comm target j i)

theorem edgeWeight_deep (target : Fin 11) {e : Edge c} (he : P.deep ∈ e.val) :
    P.edgeWeight target e = 0 := by
  apply dite_eq_right
  rintro ⟨i,j,hij⟩
  simp [hij, P.deep_ne] at he

def faceWeight (target : Fin 11) (f : VoronoiFace c) : ZMod 2 :=
  ∑ e, P.edgeWeight target e * faceBoundary f e

theorem faceWeight_edges (target : Fin 11) (f : VoronoiFace c) :
    P.faceWeight target f = P.edgeWeight target (faceEdge h f 0) +
      P.edgeWeight target (faceEdge h f 1) + P.edgeWeight target (faceEdge h f 2) := by
  unfold faceWeight
  simp_rw [faceBoundary_sum h f, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_three]

include h in
theorem faceWeight_shell_zero (target : Fin 11)
    (hshort : ∀ f : VoronoiFace c, f.val ⊆ Q → P.deep ∉ f.val →
      ∃ a : Fin 11, ∀ x ∈ f.val, ∃ d ≤ 4, x = P.v (shellStep a d))
    {f : VoronoiFace c} (hf : f.val ⊆ Q) (hz : P.deep ∉ f.val) :
    P.faceWeight target f = 0 := by
  obtain ⟨a,ha⟩ := hshort f hf hz
  obtain ⟨j,hj,ej⟩ := ha _ (f.labels_mem 0)
  obtain ⟨k,hk,ek⟩ := ha _ (f.labels_mem 1)
  obtain ⟨l,hl,el⟩ := ha _ (f.labels_mem 2)
  rw [P.faceWeight_edges h]
  rw [P.edgeWeight_eq target (shellStep a j) (shellStep a k) _
      (by simp [faceEdge, edgeOfAdjacent, ej, ek]),
    P.edgeWeight_eq target (shellStep a k) (shellStep a l) _
      (by simp [faceEdge, edgeOfAdjacent, ek, el]),
    P.edgeWeight_eq target (shellStep a l) (shellStep a j) _
      (by simp [faceEdge, edgeOfAdjacent, el, ej])]
  exact weight_triangle target a hj hk hl

include h in
theorem patch_boundary (e : Edge c) :
    (∑ f ∈ faces c Q, faceBoundary f e) =
      if (e.src,e.dst) ∈ rim c Q ∨ (e.dst,e.src) ∈ rim c Q then 1 else 0 := by
  have hc : (∑ f ∈ faces c Q, faceBoundary f e) =
      ((pairFaces c Q e.src e.dst).card : ZMod 2) := by
    simp [pairFaces, faceBoundary, touch_iff]
  rw [hc]
  by_cases hne : (pairFaces c Q e.src e.dst).Nonempty
  · rw [pair_card h e.src_ne_dst hne]
    split <;> decide
  · have hr : ¬ ((e.src,e.dst) ∈ rim c Q ∨ (e.dst,e.src) ∈ rim c Q) := by
      intro hr
      apply hne
      exact Finset.card_pos.mp (by rw [(pair_card_one_iff_rim h e.src_ne_dst).mpr hr]; decide)
    rw [ite_eq_right hr, Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

include h in
theorem patchWeight_one (target : Fin 11) : ∑ f ∈ faces c Q, P.faceWeight target f = 1 := by
  let desired := P.stepEdge h target
  have rim_step (e : Edge c) :
      (e.src,e.dst) ∈ rim c Q ∨ (e.dst,e.src) ∈ rim c Q ↔
      ∃ i : Fin 11, e = P.stepEdge h i := by
    rw [P.data.rim_pair_iff_cycle]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := P.order.surjective i
      refine ⟨j, Subtype.ext ?_⟩
      rw [e.val_eq]
      rcases hi with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · simp [h1,h2, stepEdge, edgeOfAdjacent, v, P.next]
      · simp [h1,h2, stepEdge, edgeOfAdjacent, v, P.next, Finset.pair_comm]
    · rintro ⟨j,rfl⟩
      refine ⟨P.order j, ?_⟩
      have he : (P.stepEdge h j).val =
          {P.data.vertex (P.order j),P.data.vertex (finRotate P.data.size (P.order j))} := by
        simp [stepEdge, edgeOfAdjacent, v, P.next]
      rw [(P.stepEdge h j).val_eq] at he
      simpa only [and_comm, or_comm] using
        (Geometry.FiniteComplex.FinitePolygonComplex.pair_eq_pair (P.stepEdge h j).src_ne_dst
          (P.data.consecutive_ne h (P.order j))).mp he
  have product (e : Edge c) :
      (P.edgeWeight target e * ∑ f ∈ faces c Q, faceBoundary f e) =
        if e = desired then 1 else 0 := by
    rw [patch_boundary h]
    simp only [rim_step]
    by_cases he : ∃ i : Fin 11, e = P.stepEdge h i
    · obtain ⟨i,rfl⟩ := he
      simp only [ite_eq_left (show ∃ j : Fin 11, P.stepEdge h i = P.stepEdge h j from ⟨i,rfl⟩),
        mul_one]
      rw [P.edgeWeight_eq target i (i+1) _ rfl, weight_step]
      have hiff : P.stepEdge h i = desired ↔ target = i := by
        constructor
        · intro he
          have hn (j : Fin 11) : P.v j ≠ P.v (j+1) := (P.adjacent_step h j).1
          have hs := (Geometry.FiniteComplex.FinitePolygonComplex.pair_eq_pair (hn i) (hn target)).mp
            (congrArg Subtype.val he)
          rcases hs with ⟨h1,_⟩ | ⟨h1,h2⟩
          · exact (P.v.injective h1).symm
          · have hn : ∀ a b : Fin 11, a = b+1 → a+1 ≠ b := by decide +kernel
            exact False.elim (hn i target (P.v.injective h1) (P.v.injective h2))
        · rintro rfl
          rfl
      simp [hiff]
    · have hne : e ≠ desired := fun hh => he ⟨target,hh⟩
      simp [he, hne]
  unfold faceWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, product]
  simp

theorem sum_filling (target : Fin 11) (a : VoronoiFace c → ZMod 2)
    (chain : Edge c → ZMod 2) (hfill : (∑ f, a f • faceBoundary f) = chain) :
    (∑ f, a f * P.faceWeight target f) = ∑ e, P.edgeWeight target e * chain e := by
  simp_rw [← edgeCoefficient_of_filling a chain hfill, edgeCoefficient, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  unfold faceWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

theorem face_vertices (f : VoronoiFace c) {x y z : Fin n}
    (hx : x ∈ f.val) (hy : y ∈ f.val) (hz : z ∈ f.val)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f.val = {x,y,z} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hx, hy, hz]
  · simp [f.card, hxy, hxz, hyz]

include h in
theorem dss_over_step (target : Fin 11)
    (hshort : ∀ f : VoronoiFace c, f.val ⊆ Q → P.deep ∉ f.val →
      ∃ a : Fin 11, ∀ x ∈ f.val, ∃ d ≤ 4, x = P.v (shellStep a d)) :
    ∃ start : Fin 11, ∃ span : ℕ, 0 < span ∧ span ≤ 4 ∧
      (∃ offset < span, target = shellStep start offset) ∧
      ∃ f : VoronoiFace c, f.val = {P.v start,P.v (shellStep start span),P.deep} := by
  obtain ⟨f,hf,hn⟩ : ∃ f ∈ faces c Q, P.faceWeight target f ≠ 0 := by
    by_contra! hz
    have hs := Finset.sum_eq_zero hz
    rw [P.patchWeight_one h target] at hs
    exact one_ne_zero hs
  have hdeep : P.deep ∈ f.val := by
    by_contra hd
    exact hn (P.faceWeight_shell_zero h target hshort (Finset.mem_filter.mp hf).2 hd)
  obtain ⟨e,he,hw⟩ : ∃ e : Edge c, touch f e ∧ P.edgeWeight target e ≠ 0 := by
    by_contra! hfalse
    apply hn
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : touch f e
    · simp [hfalse e he]
    · simp [faceBoundary, he]
  have hwit : ∃ i j, e.val = {P.v i,P.v j} := by
    by_contra hwit
    exact hw (dite_eq_right hwit)
  obtain ⟨i,j,hij⟩ := hwit
  have hnij : P.v i ≠ P.v j := by
    intro ee
    have hc := e.card
    simp [hij,ee] at hc
  have hv : f.val = {P.v i,P.v j,P.deep} :=
    face_vertices f (he (by simp [hij])) (he (by simp [hij])) hdeep hnij
      (P.deep_ne i).symm (P.deep_ne j).symm
  rw [P.edgeWeight_eq target i j e hij] at hw
  have hw' : ((target - i).val < (j - i).val ∧ (j - i).val ≤ 4) ∨
      ((target - j).val < (i - j).val ∧ (i - j).val ≤ 4) := by
    by_contra hh
    exact hw (ite_eq_right hh)
  rcases hw' with ⟨hs,hm⟩ | ⟨hs,hm⟩
  · refine ⟨i,(j-i).val,by omega,hm,⟨(target-i).val,hs,(shellStep_sub_val i _).symm⟩,
      f,?_⟩
    simpa only [shellStep_sub_val] using hv
  · refine ⟨j,(i-j).val,by omega,hm,⟨(target-j).val,hs,(shellStep_sub_val j _).symm⟩,
      f,?_⟩
    simpa only [shellStep_sub_val, Finset.insert_comm] using hv

def arcChain (start : Fin 11) (span : ℕ) : Edge c → ZMod 2 :=
  ∑ j ∈ Finset.range span, atom (P.stepEdge h (shellStep start j))

private theorem step_succ (i : Fin 11) (j : ℕ) :
    shellStep i (j + 1) = shellStep i j + 1 :=
  (shellStep_add i j 1).symm.trans (shellStep_eq_add _ 1)

theorem arcChain_boundary (start : Fin 11) (span : ℕ) :
    (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (P.arcChain h start span) =
      endpoint (P.v start) + endpoint (P.v (shellStep start span)) := by
  induction span with
  | zero =>
    funext x
    simp [arcChain, Pi.add_apply]
  | succ span ih =>
    simp only [arcChain, Finset.sum_range_succ, map_add]
    rw [show (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
        (∑ j ∈ Finset.range span, atom (P.stepEdge h (shellStep start j))) = _ from ih,
      stepEdge, incidence_atom, step_succ]
    funext x
    simp only [Pi.add_apply]
    calc
      _ = (endpoint (P.v start) x + endpoint (P.v (shellStep start span + 1)) x) +
          (endpoint (P.v (shellStep start span)) x + endpoint (P.v (shellStep start span)) x) := by
        ring
      _ = _ := by simp

theorem arcChain_cochain (start : Fin 11) {span : ℕ} (hpos : 0 < span) (hmax : span ≤ 4) :
    ∑ e, P.edgeWeight start e * P.arcChain h start span e = 1 := by
  simp_rw [arcChain, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [atom, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = ∑ j ∈ Finset.range span, if j = 0 then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [P.edgeWeight_eq start (shellStep start j) (shellStep start j + 1) _ rfl, weight_step]
      have hval := val_shellStep_sub start (show j < 11 by have := Finset.mem_range.mp hj; omega)
      have hi : start = shellStep start j ↔ j = 0 := by
        constructor
        · intro he
          rw [← he, sub_self] at hval
          exact hval.symm
        · rintro rfl
          rw [shellStep_zero]
      simp [hi]
    _ = 1 := by simp [Finset.mem_range, hpos]

theorem arcChain_zero (start : Fin 11) (span : ℕ) (e : Edge c)
    (hskip : ∀ j < span, e ≠ P.stepEdge h (shellStep start j)) :
    P.arcChain h start span e = 0 := by
  simp only [arcChain, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  exact ite_eq_right (hskip j (Finset.mem_range.mp hj))

theorem arcChain_avoids (start : Fin 11) (span : ℕ) (e : Edge c) {x : Fin n}
    (hx : x ∈ e.val) (havoid : ∀ j ≤ span, x ≠ P.v (shellStep start j)) :
    P.arcChain h start span e = 0 := by
  apply P.arcChain_zero h
  intro j hj eStep
  have hmem : x ∈ ({P.v (shellStep start j),P.v (shellStep start (j+1))} : Finset (Fin n)) := by
    rw [eStep] at hx
    change x ∈ ({P.v (shellStep start j),P.v (shellStep start j+1)} : Finset (Fin n)) at hx
    simpa only [step_succ] using hx
  simp [havoid j (by omega), havoid (j+1) (by omega)] at hmem

theorem arcChain_at_chord (start : Fin 11) {span : ℕ} (hmin : 2 ≤ span) (hmax : span ≤ 4)
    (hadj : VoronoiAdjacent c (P.v start) (P.v (shellStep start span))) :
    P.arcChain h start span (edgeOfAdjacent hadj) = 0 := by
  have hdist := val_shellStep_sub start (show span < 11 by omega)
  have hn : ∀ a b : Fin 11, 2 ≤ (b-a).val → (b-a).val ≤ 4 → a+1 ≠ b ∧ b+1 ≠ a := by
    decide +kernel
  have hends := hn start (shellStep start span) (by omega) (by omega)
  apply P.arcChain_zero h
  intro k hk he
  have hp := (Geometry.FiniteComplex.FinitePolygonComplex.pair_eq_pair hadj.1
    (P.adjacent_step h (shellStep start k)).1).mp (congrArg Subtype.val he)
  rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hends.1 ((congrArg (· + 1) (P.v.injective h1)).trans (P.v.injective h2).symm)
  · exact hends.2 ((congrArg (· + 1) (P.v.injective h2)).trans (P.v.injective h1).symm)

include h in
theorem short_chord_face (start : Fin 11) {span : ℕ} (hmin : 2 ≤ span) (hmax : span ≤ 4)
    (hadj : VoronoiAdjacent c (P.v start) (P.v (shellStep start span)))
    (hshort : ∀ f : VoronoiFace c, f.val ⊆ Q → P.deep ∉ f.val →
      ∃ a : Fin 11, ∀ x ∈ f.val, ∃ d ≤ 4, x = P.v (shellStep a d)) :
    ∃ mid : ℕ, 0 < mid ∧ mid < span ∧
      ∃ f : VoronoiFace c, f.val = {P.v start,P.v (shellStep start mid),P.v (shellStep start span)} := by
  let chord := edgeOfAdjacent hadj
  let chain := P.arcChain h start span + atom chord
  have hcycle : (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin chain = 0 := by
    change (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
      (P.arcChain h start span + atom (edgeOfAdjacent hadj)) = 0
    rw [map_add, P.arcChain_boundary h, incidence_atom hadj]
    funext x
    simp [Pi.add_apply]
  have hsupport (e : Edge c) (he : ¬ e.val ⊆ Q) : chain e = 0 := by
    change P.arcChain h start span e + atom chord e = 0
    have h_arc : P.arcChain h start span e = 0 := by
      apply P.arcChain_zero h
      intro j _ ha
      exact he (by simp [ha, stepEdge, edgeOfAdjacent, Finset.insert_subset_iff, P.v_mem])
    have h_chord : e ≠ chord := fun ha =>
      he (by simp [ha, chord, edgeOfAdjacent, Finset.insert_subset_iff, P.v_mem])
    simp [h_arc, atom, h_chord]
  have hdeepQ : deepSites c ⊆ Q := by
    rw [P.deep_eq]
    simpa using P.deep_mem
  obtain ⟨a,hfill,houtside⟩ := exists_patch_filling h Q P.interior hdeepQ chain hcycle hsupport
  have hcycle_zero : (∑ e, P.edgeWeight start e * chain e) = 0 := by
    simp only [chain, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [P.arcChain_cochain h _ (by omega) hmax]
    simp only [atom, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [P.edgeWeight_eq start start (shellStep start span) chord rfl, weight_arc _ _ hmax]
    simp [show 0 < span by omega]
  have hcoeff_zero : (∑ f, a f * P.faceWeight start f) = 0 :=
    (P.sum_filling start a chain hfill).trans hcycle_zero
  obtain ⟨g,_,hgd,hga⟩ : ∃ g ∈ faces c Q, P.deep ∈ g.val ∧ a g = 0 := by
    by_contra! hnot
    have hm : ∑ f, a f * P.faceWeight start f =
        ∑ f ∈ faces c Q, a f * P.faceWeight start f := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      have hq : ¬ f.val ⊆ Q := fun he => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      rw [houtside f hq, zero_mul]
    rw [hm] at hcoeff_zero
    have hsame : (∑ f ∈ faces c Q, a f * P.faceWeight start f) =
        ∑ f ∈ faces c Q, P.faceWeight start f := by
      apply Finset.sum_congr rfl
      intro f hf
      by_cases hd : P.deep ∈ f.val
      · have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide +kernel
        rw [hone _ (hnot f hf hd), one_mul]
      · rw [P.faceWeight_shell_zero h start hshort (Finset.mem_filter.mp hf).2 hd, mul_zero]
    rw [hsame, P.patchWeight_one h start] at hcoeff_zero
    exact one_ne_zero hcoeff_zero
  have hAvoidZero {x : Fin n} (havoid : ∀ j ≤ span, x ≠ P.v (shellStep start j)) :
      ∀ e : Edge c, x ∈ e.val → edgeCoefficient a e = 0 := by
    intro e he
    rw [edgeCoefficient_of_filling a chain hfill]
    change P.arcChain h start span e + atom chord e = 0
    have hne : e ≠ chord := by
      intro hh
      rw [hh] at he
      change x ∈ ({P.v start,P.v (shellStep start span)} : Finset (Fin n)) at he
      have havoid0 : x ≠ P.v start :=
        by simpa only [shellStep_zero] using havoid 0 (Nat.zero_le _)
      simp [havoid span (by rfl), havoid0] at he
    simp [P.arcChain_avoids h start span e he havoid, atom, hne]
  have hd0 := incident_faces_zero_of_one_zero h a P.deep
    (hAvoidZero (fun j _ => P.deep_ne (shellStep start j))) g hgd hga
  have hArcVertices (f : VoronoiFace c) (hf : a f ≠ 0) {x : Fin n} (hx : x ∈ f.val) :
      ∃ j ≤ span, x = P.v (shellStep start j) := by
    have hq : f.val ⊆ Q := by
      by_contra hh
      exact hf (houtside f hh)
    rcases P.vertex_cases (hq hx) with hd | ⟨i,hi⟩
    · exact False.elim (hf (hd0 f (hd ▸ hx)))
    · by_contra! havoid
      let s := P.data.outsideFace (P.order i)
      have hs0 : a s = 0 := houtside s (P.data.outside_not_subset P.interior _)
      have hxS : x ∈ s.val := by
        rw [hi, show s.val = _ from P.data.outside_vertices (P.order i)]
        simp [v]
      exact hf (incident_faces_zero_of_one_zero h a x (hAvoidZero havoid) s hxS hs0 f hx)
  have hchord : edgeCoefficient a chord = 1 := by
    rw [edgeCoefficient_of_filling a chain hfill]
    change P.arcChain h start span chord + atom chord chord = 1
    simp [chord, P.arcChain_at_chord h start hmin hmax hadj, atom]
  obtain ⟨f,hft,hfn⟩ : ∃ f : VoronoiFace c, touch f chord ∧ a f ≠ 0 := by
    by_contra! hnone
    have hzero : edgeCoefficient a chord = 0 := by
      rw [edgeCoefficient_eq_filter]
      exact Finset.sum_eq_zero (fun f hf => hnone f (Finset.mem_filter.mp hf).2)
    exact one_ne_zero (hchord.symm.trans hzero)
  obtain ⟨z,hzf,hz1,hz2⟩ := face_exists_third_label f (P.v start) (P.v (shellStep start span))
  obtain ⟨mid,hm,hmz⟩ := hArcVertices f hfn hzf
  refine ⟨mid,?_,?_,f,?_⟩
  · by_contra! hn
    have hz : mid = 0 := by omega
    exact hz1 (by simpa [hz] using hmz)
  · by_contra! hn
    have hz : mid = span := by omega
    exact hz2 (by simpa [hz] using hmz)
  · exact face_vertices f (hft (by simp [chord, edgeOfAdjacent])) (hmz ▸ hzf)
      (hft (by simp [chord, edgeOfAdjacent])) (Ne.symm (hmz ▸ hz1)) hadj.1 (hmz ▸ hz2)

include h in
theorem adjacent_in_face (start : Fin 11) {left right : ℕ} (hlt : left < right) (hmax : right ≤ 4)
    (f : VoronoiFace c) (hl : P.v (shellStep start left) ∈ f.val)
    (hr : P.v (shellStep start right) ∈ f.val) :
    VoronoiAdjacent c (P.v (shellStep start left)) (P.v (shellStep start right)) := by
  refine ⟨?_, f.witness, f.witness_mem h.no_three_collinear _ hl,
    f.witness_mem h.no_three_collinear _ hr⟩
  intro he
  have hleft := val_shellStep_sub start (show left < 11 by omega)
  have hright := val_shellStep_sub start (show right < 11 by omega)
  rw [P.v.injective he] at hleft
  omega

include h in
theorem pocket_of_short_chord (actual : Faces)
    (transfer : ∀ (i j k : Fin 11) (f : VoronoiFace c),
      f.val = {P.v i,P.v j,P.v k} → actual {i.castSucc,j.castSucc,k.castSucc})
    (hshort : ∀ f : VoronoiFace c, f.val ⊆ Q → P.deep ∉ f.val →
      ∃ a : Fin 11, ∀ x ∈ f.val, ∃ d ≤ 4, x = P.v (shellStep a d))
    (start : Fin 11) {span : ℕ} (hpos : 0 < span) (hmax : span ≤ 4)
    (hadj : VoronoiAdjacent c (P.v start) (P.v (shellStep start span))) :
    ShellPocket actual start span := by
  induction span using Nat.strong_induction_on generalizing start with
  | ind span ih =>
    by_cases h1 : span = 1
    · exact h1.symm ▸ ShellPocket.edge start
    obtain ⟨mid,hmid,hmt,f,hf⟩ := P.short_chord_face h start (by omega) hmax hadj hshort
    have hfleft : VoronoiAdjacent c (P.v start) (P.v (shellStep start mid)) := by
      simpa only [shellStep_zero] using P.adjacent_in_face h start (left := 0) hmid
        (by omega) f (by rw [shellStep_zero, hf]; simp) (by rw [hf]; simp)
    have hfright : VoronoiAdjacent c (P.v (shellStep start mid)) (P.v (shellStep start span)) :=
      P.adjacent_in_face h start hmt hmax f (by rw [hf]; simp) (by rw [hf]; simp)
    have he : mid + (span - mid) = span := by omega
    have hnext : shellStep (shellStep start mid) (span - mid) = shellStep start span := by
      rw [shellStep_add, he]
    have right : ShellPocket actual (shellStep start mid) (span - mid) :=
      ih (span - mid) (by omega) (shellStep start mid) (by omega) (by omega)
        (by rw [hnext]; exact hfright)
    have left : ShellPocket actual start mid :=
      ih mid hmt start hmid (by omega) hfleft
    have hlocal := transfer start (shellStep start mid) (shellStep start span) f hf
    have hs := ShellPocket.split start mid (span - mid) (by rwa [he]) left right
    rwa [he] at hs

end Patch

/-- The same original block supplies all required short pockets once each
of its all-shell faces lies within a single arc of at most four steps. -/
theorem fanGaps_of_short_faces {c : Fin 28 → Point} {r : ℝ}
    (h : NormalizedCover c r) (C : BoundaryCycle c) (h16 : C.count = 16)
    (root : InteriorVertex c) (hroot : root.val ∉ shellSites c)
    (D : Data c (originalBlock root)) (rimPos : Fin 11 ≃ Fin D.size)
    (rim_next : ∀ i, rimPos (i + 1) = finRotate D.size (rimPos i))
    (hshort : ∀ f : VoronoiFace c, f.val ⊆ originalBlock root → root.val ∉ f.val →
      ∃ a : Fin 11, ∀ x ∈ f.val, ∃ d ≤ 4, x = D.vertex (rimPos (shellStep a d))) :
    FanGaps (fun s => ∃ f : VoronoiFace c,
      f.val = s.map (DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus.centralLabels D rimPos root.val hroot)) := by
  let label := DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus.centralLabels D rimPos root.val hroot
  let actual : Faces := fun s => ∃ f : VoronoiFace c, f.val = s.map label
  have h11 : D.size = 11 := by simpa using (Fintype.card_congr rimPos).symm
  let P : Patch c (originalBlock root) :=
    ⟨D,rimPos,rim_next,root.val,origin_mem root,(patch_size h C h16 root hroot D h11).1,
      originalBlock_subset root⟩
  have actual_shell (i : Fin 11) : label i.castSucc = P.v i :=
    DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus.centralLabels_rimSite D rimPos root.val hroot i
  have actual_deep : label 11 = P.deep :=
    DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus.centralLabels_deep D rimPos root.val hroot
  have transfer (i j k : Fin 11) (f : VoronoiFace c) (hf : f.val = {P.v i,P.v j,P.v k}) :
      actual {i.castSucc,j.castSucc,k.castSucc} :=
    ⟨f, by simpa only [Finset.map_insert, Finset.map_singleton, actual_shell] using hf⟩
  show FanGaps actual
  intro target _ _ hmissing
  obtain ⟨start,span,hpos,hmax,⟨offset,hoff,ht⟩,f,hf⟩ :=
    P.dss_over_step h target hshort
  have hdss : deepFace actual start span :=
    ⟨f, by simpa only [Finset.map_insert, Finset.map_singleton, actual_shell, actual_deep] using hf⟩
  have hmin : 2 ≤ span := by
    by_contra! hn
    have hs : span = 1 := by omega
    have ho : offset = 0 := by omega
    rw [hs] at hdss
    rw [ho,shellStep_zero] at ht
    exact hmissing (ht.symm ▸ hdss)
  have hadj : VoronoiAdjacent c (P.v start) (P.v (shellStep start span)) := by
    simpa only [shellStep_zero] using
      P.adjacent_in_face h start (left := 0) hpos hmax f
        (by rw [shellStep_zero,hf]; simp) (by rw [hf]; simp)
  exact ⟨start,span,hmin,hmax,⟨offset,hoff,ht⟩,
    P.pocket_of_short_chord h actual transfer hshort start hpos hmax hadj,hdss⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketFilling
