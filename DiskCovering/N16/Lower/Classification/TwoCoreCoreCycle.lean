module

public import DiskCovering.N16.Lower.Classification.CoreFanActualWinding
public import DiskCovering.N16.Lower.Classification.SmallCycle

@[expose] public section

/-! A four/five-point small-cycle input made from the same actual two-core
centers, BII face rows, and face witnesses. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length sqNorm vadd vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteTriangleFan
open scoped BigOperators

noncomputable section

/-- An uncancelled inner edge in either orientation has a real BII face in
the input's own face list. Its owner is one of the first B actual sites. -/
theorem twoCore_inner_edge_actual_face (ρ : ℝ) (s : TwoCoreInput ρ)
    (u v : Fin 16) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val) (hne : u ≠ v)
    (he : (u,v) ∈ actualDirectedBoundary (innerVoronoiFaces s.centers) ∨
      (v,u) ∈ actualDirectedBoundary (innerVoronoiFaces s.centers)) :
    ∃ (j : Fin s.B) (h : Fin s.faces.length),
      faceVertices (s.faces.get h) = {j.val,u.val,v.val} := by
  classical
  have houter : ∃ (g : VoronoiFace s.centers) (k : Fin 16),
      u ∈ g.val ∧ v ∈ g.val ∧ k ∈ g.val ∧
        ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers k q := by
    rcases he with he | he
    · obtain ⟨g,k,q,hge,hk,hq,hcell⟩ := inner_boundary_has_outer_face
        s.general_position.distinct s.normalized s.general_position.no_three
        s.general_position.no_four s.general_position.no_boundary_triple (u,v) he
      obtain ⟨_,_,_,_,hv',hu',_,_⟩ :=
        g.positive_edge_side s.general_position.no_three (u,v).swap hge
      exact ⟨g,k,hu',hv',hk,q,hq,hcell⟩
    · obtain ⟨g,k,q,hge,hk,hq,hcell⟩ := inner_boundary_has_outer_face
        s.general_position.distinct s.normalized s.general_position.no_three
        s.general_position.no_four s.general_position.no_boundary_triple (v,u) he
      obtain ⟨_,_,_,_,hu',hv',_,_⟩ :=
        g.positive_edge_side s.general_position.no_three (v,u).swap hge
      exact ⟨g,k,hu',hv',hk,q,hq,hcell⟩
  obtain ⟨g,k,hug,hvg,hkg,q,hq,hcell⟩ := houter
  have hkB : k.val < s.B := (s.boundary_owners k).mp ⟨q,hq,hcell⟩
  have huk : u ≠ k := by
    intro h
    have hv' := congrArg Fin.val h
    omega
  have hvk : v ≠ k := by
    intro h
    have hv' := congrArg Fin.val h
    omega
  have hg : g.val = {u,v,k} := g.eq_three_members hne huk hvk hug hvg hkg
  have hfactual := g.canonicalRow_actual s.general_position.no_three
  have hfmem : g.canonicalRow ∈ s.faces := (s.faces_complete _).mpr hfactual
  obtain ⟨h,hh⟩ := List.get_of_mem hfmem
  have hsites : rowSites (s.faces.get h) = g.val := by
    rw [hh]
    exact g.canonicalRow_sites
  have hbound := s.faces_canonical (s.faces.get h) (List.get_mem s.faces h)
  let j : Fin s.B := ⟨k.val,hkB⟩
  refine ⟨j,h,?_⟩
  calc
    faceVertices (s.faces.get h) = (rowSites (s.faces.get h)).image Fin.val :=
      (rowSites_values _ (by omega) (by omega) hbound.2.2).symm
    _ = g.val.image Fin.val := by rw [hsites]
    _ = {j.val,u.val,v.val} := by
      rw [hg]
      ext z
      simp [j, or_comm, or_left_comm]

/-- Exact identities carried by the small-cycle bridge.  In particular `face`
and `cycle.witness` are the actual two-core face rows and their own witnesses. -/
structure TwoCoreSupportedCycle (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) (hn : n = s.I) where
  cycle : SmallCycleInput n
  face : Fin n → Fin s.faces.length
  boundary_eq : cycle.B = s.B
  radius_eq : cycle.ρ = ρ
  owner_eq : ∀ j : Fin cycle.B,
    cycle.owner j = s.centers ⟨j.val, by
      exact lt_of_lt_of_le
        (lt_of_lt_of_le j.isLt (le_of_eq boundary_eq)) s.boundary_le⟩
  point_eq : ∀ i, cycle.point i = s.centers (twoCoreInnerSite ρ s n hn i)
  witness_eq : ∀ i, cycle.witness i = s.witness (face i)
  face_eq : ∀ i, faceVertices (s.faces.get (face i)) =
    {(cycle.support i).val,(twoCoreInnerSite ρ s n hn i).val,
      (twoCoreInnerSite ρ s n hn (next i)).val}
  winding_ne : (∑ i : Fin n, signedIncrement (cycle.point i) (cycle.point (next i))) ≠ 0

/-- Build the common four/five-point cycle on the input's own inner order.
Every supporting face and witness remains attached to that exact input. -/
theorem twoCore_supported_cycle (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) : Nonempty (TwoCoreSupportedCycle ρ s n hn) := by
  classical
  let site := twoCoreInnerSite ρ s n hn
  let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
  have hn45 : n = 4 ∨ n = 5 := by rcases s.counts with h | h <;> omega
  have hsite : Function.Injective site := twoCoreInnerSite_injective ρ s n hn
  have hnext (i : Fin n) : next i = finRotate n i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rfl
  have hnextne (i : Fin n) : i ≠ next i := by
    rcases hn45 with rfl | rfl <;> fin_cases i <;> decide +kernel
  have hinner (i : Fin n) : s.B ≤ (site i).val := by
    exact (s.inner_order (Fin.cast hn i)).property
  have hwind :
      (E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) ∧
        (∑ i : Fin n, signedIncrement (s.centers (site i))
          (s.centers (site (finRotate n i)))) ≠ 0) ∨
      (E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) ∧
        (∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
          (s.centers (site i))) ≠ 0) := by
    rcases hn45 with h4 | h5
    · cases h4
      exact twoCore_ring_winding_from_coefficients ρ s 4 4 hn (Or.inl rfl)
        triangles4 triangles4_slots triangles4_frame_edge_match
        (twoCore_actualState4_ring ρ s hn)
    · cases h5
      exact twoCore_ring_winding_from_coefficients ρ s 5 10 hn (Or.inr rfl)
        triangles5 triangles5_slots triangles5_frame_edge_match
        (twoCore_actualState5_ring ρ s hn)
  have hring (i : Fin n) : (site i,site (next i)) ∈ E ∨
      (site (next i),site i) ∈ E := by
    rcases hwind with ⟨hf,_⟩ | ⟨hr,_⟩
    · left
      rw [hf]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [hnext]⟩
    · right
      rw [hr]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [hnext]⟩
  have hsmall : 3*ρ < 1 := by
    have h := twoCore_radius_le_sharp ρ s
    nlinarith
  have hsegments (i : Fin n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      vadd (vsmul (1-t) (s.centers (site i)))
        (vsmul t (s.centers (site (next i)))) ≠ (0,0) := by
    rcases hring i with he | he
    · exact (inner_boundary_angle_and_segment s.cover s.general_position.distinct s.normalized
        s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
        hsmall _ he).2 t ht ht1
    · have hraw := (inner_boundary_angle_and_segment s.cover s.general_position.distinct
        s.normalized s.general_position.no_three s.general_position.no_four
        s.general_position.no_boundary_triple hsmall _ he).2 (1-t) (by linarith) (by linarith)
      have hflip : vadd (vsmul (1-(1-t)) (s.centers (site (next i))))
          (vsmul (1-t) (s.centers (site i))) =
        vadd (vsmul (1-t) (s.centers (site i)))
          (vsmul t (s.centers (site (next i)))) := by
        apply Prod.ext <;> simp [vadd,vsmul] <;> ring
      rw [hflip] at hraw
      exact hraw
  have hpoint (i : Fin n) : s.centers (site i) ≠ (0,0) := by
    have h := hsegments i 0 (by norm_num) (by norm_num)
    simpa [vadd,vsmul] using h
  have hfaces (i : Fin n) : ∃ (j : Fin s.B) (h : Fin s.faces.length),
      faceVertices (s.faces.get h) = {j.val,(site i).val,(site (next i)).val} :=
    twoCore_inner_edge_actual_face ρ s (site i) (site (next i))
      (hinner i) (hinner (next i)) (hsite.ne (hnextne i)) (hring i)
  choose support face hface using hfaces
  let owner : Fin s.B → Fin 16 := fun j => ⟨j.val,lt_of_lt_of_le j.isLt s.boundary_le⟩
  have hmemOwner (i : Fin n) : (owner (support i)).val ∈ faceVertices (s.faces.get (face i)) := by
    rw [hface i]
    simp [owner]
  have hmemFirst (i : Fin n) : (site i).val ∈ faceVertices (s.faces.get (face i)) := by
    rw [hface i]
    simp
  have hmemSecond (i : Fin n) : (site (next i)).val ∈ faceVertices (s.faces.get (face i)) := by
    rw [hface i]
    simp
  let cycle : SmallCycleInput n := {
    ρ := ρ
    radius_nonneg := s.radius_nonneg
    radius_lt := s.radius_lt
    B := s.B
    boundary_ge := by rcases s.counts with h | h <;> omega
    owner := fun j => s.centers (owner j)
    owner_injective := by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun x : Fin 16 => x.val) (s.general_position.distinct hij)
    boundary := s.boundary
    point := fun i => s.centers (site i)
    point_injective := by
      intro i j hij
      exact hsite (s.general_position.distinct hij)
    point_nonzero := hpoint
    edge_avoids_origin := hsegments
    support := support
    witness := fun i => s.witness (face i)
    witness_first := by
      intro i
      exact s.witness_equidistant (face i) (site i) (owner (support i))
        (hmemFirst i) (hmemOwner i)
    witness_second := by
      intro i
      exact s.witness_equidistant (face i) (site (next i)) (owner (support i))
        (hmemSecond i) (hmemOwner i)
    witness_first_rod := by
      intro i
      exact s.witness_rods (face i) (site i) (hmemFirst i)
    witness_second_rod := by
      intro i
      exact s.witness_rods (face i) (site (next i)) (hmemSecond i)
    witness_owner_rod := by
      intro i
      exact s.witness_rods (face i) (owner (support i)) (hmemOwner i)
  }
  have hanti (i : Fin n) :
      signedIncrement (cycle.point (next i)) (cycle.point i) =
        -signedIncrement (cycle.point i) (cycle.point (next i)) := by
    let j := cycle.support i
    let b := pointComplex (cycle.owner j)
    have hb0 : 0 < ‖b‖ := by
      have hb := smallCycle_owner_norm n cycle j
      have hr := smallCycle_radius_le_sharp n cycle
      dsimp [b]
      linarith
    have hb : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb0)
    have hnear := smallCycle_edge_owner_dist n cycle i
    have ha := smallCycle_owner_arg n cycle j (cycle.point i) (cycle.point_nonzero i) hnear.1
    have hc := smallCycle_owner_arg n cycle j (cycle.point (next i))
      (cycle.point_nonzero (next i)) hnear.2
    have hforward := signedIncrement_eq_arg_sub (pointComplex_ne_zero (cycle.point_nonzero i))
      (pointComplex_ne_zero (cycle.point_nonzero (next i))) hb ha hc
    have hreverse := signedIncrement_eq_arg_sub (pointComplex_ne_zero (cycle.point_nonzero (next i)))
      (pointComplex_ne_zero (cycle.point_nonzero i)) hb hc ha
    change Complex.arg (pointComplex (cycle.point i) / pointComplex (cycle.point (next i))) =
      -Complex.arg (pointComplex (cycle.point (next i)) / pointComplex (cycle.point i))
    linarith
  have hwindCycle : (∑ i : Fin n,
      signedIncrement (cycle.point i) (cycle.point (next i))) ≠ 0 := by
    intro hz
    rcases hwind with ⟨_,hf⟩ | ⟨_,hr⟩
    · apply hf
      calc
        (∑ i : Fin n, signedIncrement (s.centers (site i))
            (s.centers (site (finRotate n i)))) =
            ∑ i : Fin n, signedIncrement (cycle.point i) (cycle.point (next i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hnext]
        _ = 0 := hz
    · apply hr
      calc
        (∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
            (s.centers (site i))) =
            ∑ i : Fin n, signedIncrement (cycle.point (next i)) (cycle.point i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hnext]
        _ = -(∑ i : Fin n, signedIncrement (cycle.point i) (cycle.point (next i))) := by
              simp_rw [hanti]
              rw [Finset.sum_neg_distrib]
        _ = 0 := by rw [hz]; simp
  refine ⟨{
    cycle := cycle
    face := face
    boundary_eq := rfl
    radius_eq := rfl
    owner_eq := ?_
    point_eq := fun _ => rfl
    witness_eq := fun _ => rfl
    face_eq := ?_
    winding_ne := hwindCycle
  }⟩
  · intro j
    rfl
  · intro i
    exact hface i

end
end DiskCovering.N16.Lower.Classification
