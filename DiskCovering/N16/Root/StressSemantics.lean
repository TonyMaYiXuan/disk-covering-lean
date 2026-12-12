module

public import DiskCovering.N16.Root.Interface

@[expose] public section

namespace DiskCovering.N16.Root
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Basic (cross vadd vsmul vsub)

open scoped BigOperators
noncomputable section

theorem root_multiplier_equation (h : RootFiniteFacts) :
    Matrix.mulVec Root.StressModel.stationarityMatrix Root.StressModel.multipliers =
      Root.StressModel.radiusCoordinate := by
  apply Root.StressModel.multipliers_spec
  exact isUnit_iff_ne_zero.mpr h.matrix_nonzero

theorem root_weights_positive_of_facts (h : RootFiniteFacts) :
    ∀ e : Lower.Candidate.Edge, 0 < Root.StressModel.weights e := by
  intro e
  unfold Root.StressModel.weights
  split_ifs with ha hb
  · let i : Lower.Candidate.Anchor := ⟨e.val, ha⟩
    have hm := h.multiplier_positive (Lower.Candidate.Input.boundaryOrbits i)
    have ha' := (h.boundary_positive i).1
    have hrad := radius_positive
    positivity

  · let i : Lower.Candidate.Anchor := ⟨e.val-12, by omega⟩
    have hm := h.multiplier_positive (Lower.Candidate.Input.boundaryOrbits i)
    have ha' := (h.boundary_positive i).2
    have hrad := radius_positive
    positivity
  · let i : Fin 10 := ⟨(e.val-24)/3, by omega⟩
    let j : Fin 3 := ⟨(e.val-24)%3, Nat.mod_lt _ (by decide)⟩
    have hm := h.multiplier_positive (Lower.Candidate.Input.faceOrbits i)
    have hf := h.face_positive i j
    have hrad := radius_positive
    positivity

theorem face_alpha_sum (i : Fin 10) :
    ∑ j : Fin 3, Root.StressModel.faceAlpha i j = 1 := by
  simp [Fin.sum_univ_succ, Root.StressModel.faceAlpha]

/-! The next two lemmas expose the exact geometric meaning of the imported
`faceAlpha` numbers.  The first is the two-dimensional determinant identity;
the second instantiates it for each of the ten active faces.  The only
finite premise needed by the instantiation is positivity of the imported
face weights, which also certifies that the face denominator is nonzero. -/

theorem barycentric_determinants {a b c p : Point}
    {den α β : ℝ} (hden : den ≠ 0)
    (hden_eq : den = cross (vsub b a) (vsub c a))
    (hα : α*den = cross (vsub b p) (vsub c p))
    (hβ : β*den = cross (vsub c p) (vsub a p)) :
    vadd (vadd (vsmul α a) (vsmul β b))
      (vsmul (1-α-β) c) = p := by
  apply Prod.ext
  · dsimp [vadd, vsmul]
    apply (mul_left_cancel₀ hden)
    dsimp [cross, vsub] at hα hβ hden_eq ⊢
    linear_combination (a.1-c.1)*hα + (b.1-c.1)*hβ + (c.1-p.1)*hden_eq
  · dsimp [vadd, vsmul]
    apply (mul_left_cancel₀ hden)
    dsimp [cross, vsub] at hα hβ hden_eq ⊢
    linear_combination (a.2-c.2)*hα + (b.2-c.2)*hβ + (c.2-p.2)*hden_eq

theorem face_alpha_barycentric (h : RootFiniteFacts) (i : Fin 10) :
    let f := Lower.Candidate.Input.activeFaces i
    let a := Lower.Candidate.starCenter ⟨f.1%16, Nat.mod_lt _ (by decide)⟩
    let b := Lower.Candidate.starCenter ⟨f.2.1%16, Nat.mod_lt _ (by decide)⟩
    let c := Lower.Candidate.starCenter ⟨f.2.2%16, Nat.mod_lt _ (by decide)⟩
    let p := Lower.Candidate.starWitness i
    vadd (vadd (vsmul (Root.StressModel.faceAlpha i ⟨0, by decide⟩) a)
      (vsmul (Root.StressModel.faceAlpha i ⟨1, by decide⟩) b))
      (vsmul (Root.StressModel.faceAlpha i ⟨2, by decide⟩) c) = p := by
  dsimp
  let f := Lower.Candidate.Input.activeFaces i
  let a := Lower.Candidate.starCenter ⟨f.1%16, Nat.mod_lt _ (by decide)⟩
  let b := Lower.Candidate.starCenter ⟨f.2.1%16, Nat.mod_lt _ (by decide)⟩
  let c := Lower.Candidate.starCenter ⟨f.2.2%16, Nat.mod_lt _ (by decide)⟩
  let p := Lower.Candidate.starWitness i
  let den := cross (vsub b a) (vsub c a)
  have hden : den ≠ 0 := by
    intro hd
    dsimp [den, a, b, c, p, f] at hd
    have hp := h.face_positive i ⟨0, by decide⟩
    simp [Root.StressModel.faceAlpha] at hp
    rw [hd] at hp
    norm_num at hp
  have hden_eq : den = cross (vsub b a) (vsub c a) := rfl
  have hα : Root.StressModel.faceAlpha i ⟨0, by decide⟩ * den =
      cross (vsub b p) (vsub c p) := by
    change (cross (vsub b p) (vsub c p) / den) * den = _
    exact div_mul_cancel₀ _ hden
  have hβ : Root.StressModel.faceAlpha i ⟨1, by decide⟩ * den =
      cross (vsub c p) (vsub a p) := by
    change (cross (vsub c p) (vsub a p) / den) * den = _
    exact div_mul_cancel₀ _ hden
  exact barycentric_determinants hden hden_eq hα hβ

/-! The ten witness nodes are the only part of the candidate force balance
that can be closed directly from the imported face data.  The edge bindings
below keep the finite graph reduction separate from the geometric algebra. -/

def faceEdge (i : Fin 10) (j : Fin 3) : Lower.Candidate.Edge :=
  ⟨24 + 3*i.val + j.val, by omega⟩

theorem face_edge_weight (i : Fin 10) (j : Fin 3) :
    Root.StressModel.weights (faceEdge i j) =
      2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i) *
        Root.StressModel.faceAlpha i j := by
  unfold Root.StressModel.weights
  dsimp [faceEdge]
  by_cases ha : 24 + 3*i.val + j.val < 12
  · exfalso
    omega
  by_cases hb : 24 + 3*i.val + j.val < 24
  · exfalso
    omega
  · have hi : (24 + 3*i.val + j.val - 24) / 3 = i.val := by omega
    have hj : (24 + 3*i.val + j.val - 24) % 3 = j.val := by omega
    simp [ha, hb, hi, hj]

theorem face_edge_source (i : Fin 10) (j : Fin 3) :
    (Lower.Candidate.Input.edges (faceEdge i j)).1 =
      Lower.Candidate.freeNode ⟨16+i.val, by omega⟩ := by
  fin_cases i <;> fin_cases j <;> decide

theorem face_edge_target_zero (i : Fin 10) :
    (Lower.Candidate.Input.edges (faceEdge i ⟨0, by decide⟩)).2 =
      ⟨12 + (Lower.Candidate.Input.activeFaces i).1 % 16, by omega⟩ := by
  fin_cases i <;> decide

theorem face_edge_target_one (i : Fin 10) :
    (Lower.Candidate.Input.edges (faceEdge i ⟨1, by decide⟩)).2 =
      ⟨12 + (Lower.Candidate.Input.activeFaces i).2.1 % 16, by omega⟩ := by
  fin_cases i <;> decide

theorem face_edge_target_two (i : Fin 10) :
    (Lower.Candidate.Input.edges (faceEdge i ⟨2, by decide⟩)).2 =
      ⟨12 + (Lower.Candidate.Input.activeFaces i).2.2 % 16, by omega⟩ := by
  fin_cases i <;> decide

theorem face_edge_target_zero' (i : Fin 10) :
    (Lower.Candidate.Input.edges (faceEdge i (0 : Fin 3))).2 =
      ⟨12 + (Lower.Candidate.Input.activeFaces i).1 % 16, by omega⟩ := by
  simpa using face_edge_target_zero i

theorem face_edge_target_one' (i : Fin 10) :
    (Lower.Candidate.Input.edges (faceEdge i (1 : Fin 3))).2 =
      ⟨12 + (Lower.Candidate.Input.activeFaces i).2.1 % 16, by omega⟩ := by
  simpa using face_edge_target_one i

theorem face_edge_target_two' (i : Fin 10) :
    (Lower.Candidate.Input.edges (faceEdge i (2 : Fin 3))).2 =
      ⟨12 + (Lower.Candidate.Input.activeFaces i).2.2 % 16, by omega⟩ := by
  simpa using face_edge_target_two i

theorem star_free_node (i : Fin 10) :
    Lower.Candidate.star (Lower.Candidate.freeNode ⟨16+i.val, by omega⟩) = Lower.Candidate.starWitness i := by
  dsimp [Lower.Candidate.star, Lower.Candidate.freeNode]
  split <;> rename_i hh
  · omega
  · split <;> rename_i hh'
    · omega
    · congr 1
      apply Fin.ext
      change 12 + (16 + i.val) - 28 = i.val
      omega

theorem star_center_node (k : Fin 16) :
    Lower.Candidate.star ⟨12+k.val, by omega⟩ = Lower.Candidate.starCenter k := by
  dsimp [Lower.Candidate.star]
  split <;> rename_i hh
  · omega
  · split <;> rename_i hh'
    · congr 1
      apply Fin.ext
      change 12 + k.val - 12 = k.val
      omega
    · omega

theorem barycentric_force_zero {a b c p : Point} {α β γ q : ℝ}
    (hb : vadd (vadd (vsmul α a) (vsmul β b)) (vsmul γ c) = p)
    (hs : α + β + γ = 1) :
    vadd (vsmul (q*α) (vsub p a))
      (vadd (vsmul (q*β) (vsub p b)) (vsmul (q*γ) (vsub p c))) = (0,0) := by
  apply Prod.ext
  · have hx := congrArg Prod.fst hb
    dsimp [vadd, vsmul, vsub] at hx ⊢
    linear_combination q * p.1 * hs - q * hx
  · have hy := congrArg Prod.snd hb
    dsimp [vadd, vsmul, vsub] at hy ⊢
    linear_combination q * p.2 * hs - q * hy

theorem face_source_filter (i : Fin 10) :
    Finset.filter (fun e : Lower.Candidate.Edge =>
      (Lower.Candidate.Input.edges e).1 = Lower.Candidate.freeNode ⟨16+i.val, by omega⟩) Finset.univ =
      {faceEdge i ⟨0, by decide⟩, faceEdge i ⟨1, by decide⟩,
        faceEdge i ⟨2, by decide⟩} := by
  fin_cases i <;> decide

theorem face_target_filter (i : Fin 10) :
    Finset.filter (fun e : Lower.Candidate.Edge =>
      (Lower.Candidate.Input.edges e).2 = Lower.Candidate.freeNode ⟨16+i.val, by omega⟩) Finset.univ = ∅ := by
  fin_cases i <;> decide

theorem sum_face_edges {β : Type*} [AddCommMonoid β]
    (i : Fin 10) (f : Lower.Candidate.Edge → β) :
    (∑ e ∈ {faceEdge i ⟨0, by decide⟩, faceEdge i ⟨1, by decide⟩,
      faceEdge i ⟨2, by decide⟩}, f e) =
      f (faceEdge i ⟨0, by decide⟩) + f (faceEdge i ⟨1, by decide⟩) +
        f (faceEdge i ⟨2, by decide⟩) := by
  have h01 : faceEdge i ⟨0, by decide⟩ ≠ faceEdge i ⟨1, by decide⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp [faceEdge] at hv
  have h02 : faceEdge i ⟨0, by decide⟩ ≠ faceEdge i ⟨2, by decide⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp [faceEdge] at hv
  have h12 : faceEdge i ⟨1, by decide⟩ ≠ faceEdge i ⟨2, by decide⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp [faceEdge] at hv
  have hn0 : faceEdge i ⟨0, by decide⟩ ∉
      ({faceEdge i ⟨1, by decide⟩, faceEdge i ⟨2, by decide⟩} : Finset Lower.Candidate.Edge) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h0 | h0
    · exact h01 h0
    · exact h02 (Finset.mem_singleton.mp h0)
  have hn1 : faceEdge i ⟨1, by decide⟩ ∉
      ({faceEdge i ⟨2, by decide⟩} : Finset Lower.Candidate.Edge) := by
    intro hm
    exact h12 (Finset.mem_singleton.mp hm)
  rw [Finset.sum_insert hn0, Finset.sum_insert hn1]
  simp [add_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem face_witness_balance (h : RootFiniteFacts) (i : Fin 10) :
    divergence (fun e => (Lower.Candidate.Input.edges e).1)
      (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star)
      (Lower.Candidate.freeNode ⟨16+i.val, by omega⟩) = (0,0) := by
  have hb := face_alpha_barycentric h i
  have hs := face_alpha_sum i
  have hsrc := face_source_filter i
  have htgt := face_target_filter i
  have ht0 := face_edge_target_zero' i
  have ht1 := face_edge_target_one' i
  have ht2 := face_edge_target_two' i
  have hc0 := star_center_node
    (⟨(Lower.Candidate.Input.activeFaces i).1 % 16, by omega⟩ : Fin 16)
  have hc1 := star_center_node
    (⟨(Lower.Candidate.Input.activeFaces i).2.1 % 16, by omega⟩ : Fin 16)
  have hc2 := star_center_node
    (⟨(Lower.Candidate.Input.activeFaces i).2.2 % 16, by omega⟩ : Fin 16)
  apply Prod.ext
  · dsimp [divergence, scalarDivergence]
    rw [← Finset.sum_filter, hsrc, ← Finset.sum_filter, htgt]
    simp only [Finset.sum_empty, sub_zero]
    have hsum0 := sum_face_edges i
      (fun a => (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star a).1)
    rw [hsum0]
    simp [weightedForce, face_edge_weight, face_edge_source, star_free_node]
    rw [ht0, ht1, ht2, hc0, hc1, hc2]
    have hs' : Root.StressModel.faceAlpha i ⟨0, by decide⟩ +
        Root.StressModel.faceAlpha i ⟨1, by decide⟩ +
        Root.StressModel.faceAlpha i ⟨2, by decide⟩ = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hs
    have hf := barycentric_force_zero
      (a := Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).1 % 16, by omega⟩)
      (b := Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).2.1 % 16, by omega⟩)
      (c := Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).2.2 % 16, by omega⟩)
      (p := Lower.Candidate.starWitness i)
      (α := Root.StressModel.faceAlpha i ⟨0, by decide⟩)
      (β := Root.StressModel.faceAlpha i ⟨1, by decide⟩)
      (γ := Root.StressModel.faceAlpha i ⟨2, by decide⟩)
      (q := 2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i))
      (by simpa using hb) hs'
    have hx := congrArg Prod.fst hf
    simpa [vadd, vsmul, vsub, add_assoc, mul_assoc] using hx
  · dsimp [divergence, scalarDivergence]
    rw [← Finset.sum_filter, hsrc, ← Finset.sum_filter, htgt]
    simp only [Finset.sum_empty, sub_zero]
    have hsum0 := sum_face_edges i
      (fun a => (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star a).2)
    rw [hsum0]
    simp [weightedForce, face_edge_weight, face_edge_source, star_free_node]
    rw [ht0, ht1, ht2, hc0, hc1, hc2]
    have hs' : Root.StressModel.faceAlpha i ⟨0, by decide⟩ +
        Root.StressModel.faceAlpha i ⟨1, by decide⟩ +
        Root.StressModel.faceAlpha i ⟨2, by decide⟩ = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hs
    have hf := barycentric_force_zero
      (a := Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).1 % 16, by omega⟩)
      (b := Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).2.1 % 16, by omega⟩)
      (c := Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).2.2 % 16, by omega⟩)
      (p := Lower.Candidate.starWitness i)
      (α := Root.StressModel.faceAlpha i ⟨0, by decide⟩)
      (β := Root.StressModel.faceAlpha i ⟨1, by decide⟩)
      (γ := Root.StressModel.faceAlpha i ⟨2, by decide⟩)
      (q := 2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i))
      (by simpa using hb) hs'
    have hy := congrArg Prod.snd hf
    simpa [vadd, vsmul, vsub, add_assoc, mul_assoc] using hy

def boundaryEdge0 (i : Fin 12) : Lower.Candidate.Edge := ⟨i.val, by omega⟩
def boundaryEdge1 (i : Fin 12) : Lower.Candidate.Edge := ⟨12+i.val, by omega⟩

theorem boundary_edge0_weight (i : Fin 12) :
    Root.StressModel.weights (boundaryEdge0 i) =
      2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i) *
        Root.StressModel.boundaryAlpha i := by
  simp [boundaryEdge0, Root.StressModel.weights]

theorem boundary_edge1_weight (i : Fin 12) :
    Root.StressModel.weights (boundaryEdge1 i) =
      2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i) *
        (1-Root.StressModel.boundaryAlpha i) := by
  unfold Root.StressModel.weights
  dsimp [boundaryEdge1]
  have hi : 12 + i.val < 24 := by omega
  simp [hi]

theorem boundary_edge0_source (i : Fin 12) :
    (Lower.Candidate.Input.edges (boundaryEdge0 i)).1 = Lower.Candidate.anchorNode i := by
  fin_cases i <;> decide

theorem boundary_edge1_source (i : Fin 12) :
    (Lower.Candidate.Input.edges (boundaryEdge1 i)).1 = Lower.Candidate.anchorNode i := by
  fin_cases i <;> decide

theorem boundary_edge0_target (i : Fin 12) :
    (Lower.Candidate.Input.edges (boundaryEdge0 i)).2 = ⟨12+i.val, by omega⟩ := by
  fin_cases i <;> decide

theorem boundary_edge1_target (i : Fin 12) :
    (Lower.Candidate.Input.edges (boundaryEdge1 i)).2 =
      ⟨12+(i.val+1)%12, by omega⟩ := by
  fin_cases i <;> decide

theorem star_anchor_node (i : Fin 12) :
    Lower.Candidate.star (Lower.Candidate.anchorNode i) = Lower.Candidate.starAnchor i := by
  simp [Lower.Candidate.star, Lower.Candidate.anchorNode]

theorem boundary_source_filter (i : Fin 12) :
    Finset.filter (fun e : Lower.Candidate.Edge =>
      (Lower.Candidate.Input.edges e).1 = Lower.Candidate.anchorNode i) Finset.univ =
      {boundaryEdge0 i, boundaryEdge1 i} := by
  fin_cases i <;> decide

theorem boundary_target_filter (i : Fin 12) :
    Finset.filter (fun e : Lower.Candidate.Edge =>
      (Lower.Candidate.Input.edges e).2 = Lower.Candidate.anchorNode i) Finset.univ = ∅ := by
  fin_cases i <;> decide

theorem sum_boundary_edges {β : Type*} [AddCommMonoid β]
    (i : Fin 12) (f : Lower.Candidate.Edge → β) :
    (∑ e ∈ {boundaryEdge0 i, boundaryEdge1 i}, f e) =
      f (boundaryEdge0 i) + f (boundaryEdge1 i) := by
  have hne : boundaryEdge0 i ≠ boundaryEdge1 i := by
    intro h
    have hv := congrArg Fin.val h
    simp [boundaryEdge0, boundaryEdge1] at hv
  rw [Finset.sum_insert]
  · simp
  · simp [hne]

theorem boundary_alpha_cross_identity {A C D : Point} {α : ℝ}
    (hden : cross A (vsub D C) ≠ 0)
    (hα : α = cross A D / cross A (vsub D C)) :
    α*cross A C + (1-α)*cross A D = 0 := by
  rw [hα]
  field_simp [hden]
  dsimp [cross, vsub]
  ring

theorem boundary_alpha_identity (h : RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.boundaryAlpha i *
        cross (Lower.Candidate.starAnchor i)
          (Lower.Candidate.starCenter ⟨i.val, by omega⟩) +
      (1-Root.StressModel.boundaryAlpha i) *
        cross (Lower.Candidate.starAnchor i)
          (Lower.Candidate.starCenter ⟨(i.val+1)%12, by omega⟩) = 0 := by
  let next : Fin 16 := ⟨(i.val+1)%12, by omega⟩
  let current : Fin 16 := ⟨i.val, by omega⟩
  let den := cross (Lower.Candidate.starAnchor i)
    (vsub (Lower.Candidate.starCenter next) (Lower.Candidate.starCenter current))
  have hden : den ≠ 0 := by
    intro hd
    have hp := (h.boundary_positive i).1
    dsimp [den] at hd
    simp [Root.StressModel.boundaryAlpha] at hp
    rw [hd] at hp
    norm_num at hp
  apply boundary_alpha_cross_identity hden
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_sum_partition (f : Lower.Candidate.Edge → ℝ) :
    ∑ e : Lower.Candidate.Edge, f e =
      (∑ i : Fin 12, f (boundaryEdge0 i)) +
      (∑ i : Fin 12, f (boundaryEdge1 i)) +
      ∑ i : Fin 10, ∑ j : Fin 3, f (faceEdge i j) := by
  simp [Fin.sum_univ_succ, boundaryEdge0, boundaryEdge1, faceEdge]
  ring

theorem root_weight_sum_of_multiplier_sum
    (hm : 2*radius *
      ((∑ i : Fin 12, Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i)) +
       ∑ i : Fin 10, Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i)) = 1) :
    ∑ e : Lower.Candidate.Edge, Root.StressModel.weights e = 1 := by
  rw [edge_sum_partition]
  simp_rw [boundary_edge0_weight, boundary_edge1_weight, face_edge_weight]
  have hb :
      (∑ i : Fin 12, 2*radius*Root.StressModel.multipliers
        (Lower.Candidate.Input.boundaryOrbits i)*Root.StressModel.boundaryAlpha i) +
      (∑ i : Fin 12, 2*radius*Root.StressModel.multipliers
        (Lower.Candidate.Input.boundaryOrbits i)*(1-Root.StressModel.boundaryAlpha i)) =
      2*radius*(∑ i : Fin 12, Root.StressModel.multipliers
        (Lower.Candidate.Input.boundaryOrbits i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hf :
      (∑ i : Fin 10, ∑ j : Fin 3,
        2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i) *
          Root.StressModel.faceAlpha i j) =
      2*radius*(∑ i : Fin 10, Root.StressModel.multipliers
        (Lower.Candidate.Input.faceOrbits i)) := by
    calc
      _ = ∑ i : Fin 10, 2*radius*Root.StressModel.multipliers
          (Lower.Candidate.Input.faceOrbits i) * (∑ j : Fin 3, Root.StressModel.faceAlpha i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i : Fin 10, 2*radius*Root.StressModel.multipliers
          (Lower.Candidate.Input.faceOrbits i) * 1 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [face_alpha_sum]
      _ = 2*radius*(∑ i : Fin 10, Root.StressModel.multipliers
          (Lower.Candidate.Input.faceOrbits i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hb, hf]
  calc
    2*radius*(∑ i : Fin 12, Root.StressModel.multipliers
        (Lower.Candidate.Input.boundaryOrbits i)) +
      2*radius*(∑ i : Fin 10, Root.StressModel.multipliers
        (Lower.Candidate.Input.faceOrbits i)) =
      2*radius*((∑ i : Fin 12, Root.StressModel.multipliers
        (Lower.Candidate.Input.boundaryOrbits i)) +
        ∑ i : Fin 10, Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i)) := by ring
    _ = 1 := hm

theorem cross_boundary_force_zero {A C D : Point} {α q : ℝ}
    (hα : α*cross A C + (1-α)*cross A D = 0) :
    cross A
      (vadd (vsmul (q*α) (vsub A C))
        (vsmul (q*(1-α)) (vsub A D))) = 0 := by
  dsimp [cross, vadd, vsmul, vsub] at hα ⊢
  linear_combination -q * hα

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary_anchor_radial (h : RootFiniteFacts) (i : Fin 12) :
    cross (Lower.Candidate.starAnchor i)
      (divergence (fun e => (Lower.Candidate.Input.edges e).1)
        (fun e => (Lower.Candidate.Input.edges e).2)
        (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star)
        (Lower.Candidate.anchorNode i)) = 0 := by
  have hs := boundary_source_filter i
  have ht := boundary_target_filter i
  have hdiv :
      divergence (fun e => (Lower.Candidate.Input.edges e).1)
        (fun e => (Lower.Candidate.Input.edges e).2)
        (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star)
        (Lower.Candidate.anchorNode i) =
      vadd (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
        (boundaryEdge0 i))
        (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
          (boundaryEdge1 i)) := by
    apply Prod.ext
    · dsimp [divergence, scalarDivergence]
      rw [← Finset.sum_filter, hs, ← Finset.sum_filter, ht]
      simp only [Finset.sum_empty, sub_zero]
      have hsum0 := sum_boundary_edges i
        (fun a => (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star a).1)
      rw [hsum0]
      rfl
    · dsimp [divergence, scalarDivergence]
      rw [← Finset.sum_filter, hs, ← Finset.sum_filter, ht]
      simp only [Finset.sum_empty, sub_zero]
      have hsum0 := sum_boundary_edges i
        (fun a => (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star a).2)
      rw [hsum0]
      rfl
  rw [hdiv]
  have hf := cross_boundary_force_zero
    (A := Lower.Candidate.starAnchor i)
    (C := Lower.Candidate.starCenter ⟨i.val, by omega⟩)
    (D := Lower.Candidate.starCenter ⟨(i.val+1)%12, by omega⟩)
    (α := Root.StressModel.boundaryAlpha i)
    (q := 2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i))
    (boundary_alpha_identity h i)
  have hsa := star_anchor_node i
  have hsc0 := star_center_node (⟨i.val, by omega⟩ : Fin 16)
  have hsc1 := star_center_node
    (⟨(i.val+1)%12, by omega⟩ : Fin 16)
  have hsa0 : Lower.Candidate.star (Lower.Candidate.Input.edges (boundaryEdge0 i)).1 =
      Lower.Candidate.starAnchor i := by
    rw [boundary_edge0_source i]
    exact hsa
  have hsa1 : Lower.Candidate.star (Lower.Candidate.Input.edges (boundaryEdge1 i)).1 =
      Lower.Candidate.starAnchor i := by
    rw [boundary_edge1_source i]
    exact hsa
  have hsc0' : Lower.Candidate.star (Lower.Candidate.Input.edges (boundaryEdge0 i)).2 =
      Lower.Candidate.starCenter ⟨i.val, by omega⟩ := by
    rw [boundary_edge0_target i]
    exact hsc0
  have hsc1' : Lower.Candidate.star (Lower.Candidate.Input.edges (boundaryEdge1 i)).2 =
      Lower.Candidate.starCenter ⟨(i.val+1)%12, by omega⟩ := by
    rw [boundary_edge1_target i]
    exact hsc1
  have hw0 : weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
      (boundaryEdge0 i) =
      vsmul (2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i) *
        Root.StressModel.boundaryAlpha i)
        (vsub (Lower.Candidate.starAnchor i)
          (Lower.Candidate.starCenter ⟨i.val, by omega⟩)) := by
    simp only [weightedForce, boundary_edge0_weight, hsa0, hsc0']
  have hw1 : weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
      (boundaryEdge1 i) =
      vsmul (2*radius*Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i) *
        (1-Root.StressModel.boundaryAlpha i))
        (vsub (Lower.Candidate.starAnchor i)
          (Lower.Candidate.starCenter ⟨(i.val+1)%12, by omega⟩)) := by
    simp only [weightedForce, boundary_edge1_weight, hsa1, hsc1']
  rw [hw0, hw1]
  exact hf

theorem root_stress_goal_of_facts (h : RootFiniteFacts) (b : RootBalanceFacts) :
    RootStressGoal := by
  have hsum := root_weight_sum_of_multiplier_sum b.multiplier_sum
  have hfree : ∀ v : Lower.Candidate.Node, v.val ≥ 12 →
      divergence (fun e => (Lower.Candidate.Input.edges e).1)
        (fun e => (Lower.Candidate.Input.edges e).2)
        (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) v = (0,0) := by
    intro v hv
    by_cases hc : v.val < 28
    · exact b.center_balance v hv hc
    · let i : Fin 10 := ⟨v.val-28, by omega⟩
      have hvi : v = Lower.Candidate.freeNode ⟨16+i.val, by omega⟩ := by
        apply Fin.ext
        dsimp [i, Lower.Candidate.freeNode]
        omega
      rw [hvi]
      exact face_witness_balance h i
  refine ⟨root_weights_positive_of_facts h, hsum, hfree,
    (fun i => boundary_anchor_radial h i), h.weight_enclosure⟩

end
end DiskCovering.N16.Root
