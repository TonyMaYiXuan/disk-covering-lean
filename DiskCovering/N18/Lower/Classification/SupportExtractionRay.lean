module

public import DiskCovering.N18.Lower.Classification.SupportExtractionBoundary
public import DiskCovering.N18.Lower.Classification.SupportLedgerCircle

@[expose] public section

/-! The geometric side of the F₂-supported extraction.  Its selected
triangles have no frontier away from the selected simple circle: the same
nearest-point argument used for the full carrier proves this directly.
Consequently every positive ray from the origin meets a real circle edge.
There is no Jordan-curve, winding-number, or origin-avoidance hypothesis. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (blend dot length length_le_of_sq_le sqDist_pos sqNorm sqNorm_nonneg sqNorm_pos unitDisk_iff vadd vsmul vsub)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def filledCarrier (coeff : Face P → ZMod 2) : Set Point :=
  ⋃ f : {f : Face P // coeff f ≠ 0}, {x | Hull P.diagram.center f.val.val x}

theorem mem_filledCarrier (coeff : Face P → ZMod 2) (x : Point) :
    x ∈ filledCarrier P coeff ↔ ∃ f : Face P, coeff f ≠ 0 ∧ Hull P.diagram.center f.val x := by
  simp [filledCarrier]

theorem filledCarrier_compact (coeff : Face P → ZMod 2) : IsCompact (filledCarrier P coeff) :=
  isCompact_iUnion (fun f : {f : Face P // coeff f ≠ 0} => hull_compact P.diagram.center f.val.val)

theorem filledCarrier_unit (coeff : Face P → ZMod 2) {x : Point}
    (hx : x ∈ filledCarrier P coeff) : inUnitDisk x := by
  obtain ⟨f, _, ⟨b⟩⟩ := (mem_filledCarrier P coeff x).1 hx
  have h := b.disk (0,0) 1 (fun i _ => by
    have hi := P.diagram.normalized i
    simpa [inUnitDisk, sqDist, sub_sq] using hi)
  simpa [inUnitDisk, sqDist, sub_sq] using h

theorem filled_minimum_vertex_height (coeff : Face P → ZMod 2) (x q : Point)
    (hq : ∀ z ∈ filledCarrier P coeff, sqDist x q ≤ sqDist x z)
    (f : Face P) (hf : coeff f ≠ 0) (b : Barycentric P.diagram.center f.val q)
    (i : Vertex P) (hi : i ∈ f.val) : 0 ≤ dot (vsub q x) (vsub (P.diagram.center i) q) := by
  apply quadratic_derivative_nonneg _ (sqNorm (vsub (P.diagram.center i) q)) (sqNorm_nonneg _)
  intro t ht0 ht1
  have hmin := hq (blend t (P.diagram.center i) q)
    ((mem_filledCarrier P coeff _).2 ⟨f, hf, ⟨b.toward i hi t ht0 ht1⟩⟩)
  have hid : sqDist x (blend t (P.diagram.center i) q) - sqDist x q =
      2*t*dot (vsub q x) (vsub (P.diagram.center i) q) +
      t^2*sqNorm (vsub (P.diagram.center i) q) := by
    dsimp [sqDist, blend, dot, vsub, sqNorm]
    ring
  linarith

/-- Outside a filling made only of III faces, every closest point lies on
a nonzero edge of its actual F₂ boundary.  Edges with zero boundary have
two equally selected faces; vertices with zero boundary star have their
entire star selected. -/
theorem filled_minimum_boundary (coeff : Face P → ZMod 2)
    (hIII : ∀ f, coeff f ≠ 0 → III P f)
    (x q : Point) (hxq : q ≠ x) (hqmem : q ∈ filledCarrier P coeff)
    (hq : ∀ z ∈ filledCarrier P coeff, sqDist x q ≤ sqDist x z) :
    ∃ i j : Vertex P, i ≠ j ∧ rawBoundary P coeff s(i,j) ≠ 0 ∧
      Hull P.diagram.center {i,j} q := by
  obtain ⟨f, hf, ⟨b⟩⟩ := (mem_filledCarrier P coeff q).1 hqmem
  let d := vsub q x
  have hd : d ≠ (0,0) := by
    intro h
    exact hxq (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
      (sub_eq_zero.mp (congrArg Prod.snd h)))
  have hheight : ∀ i ∈ f.val, 0 ≤ dot d (vsub (P.diagram.center i) q) :=
    filled_minimum_vertex_height P coeff x q hq f hf b
  obtain ⟨i, hi⟩ := b.positive_exists
  have him : i ∈ f.val := b.mem_of_positive hi
  have hinner : i ∉ P.diagram.toPreparedCover.boundaryOwners :=
    fun ho => Finset.disjoint_left.mp (hIII f hf) him ho
  have hdi := b.positive_height_zero d hheight hi
  by_cases hsecond : ∃ j, j ≠ i ∧ 0 < b.weight j
  · obtain ⟨j, hji, hj⟩ := hsecond
    have hjm : j ∈ f.val := b.mem_of_positive hj
    have hdj := b.positive_height_zero d hheight hj
    have hsupport : ∀ k, k ≠ i → k ≠ j → b.weight k = 0 := by
      intro k hki hkj
      by_contra hkn
      have hk : 0 < b.weight k := lt_of_le_of_ne (b.nonneg k) (Ne.symm hkn)
      have hdk := b.positive_height_zero d hheight hk
      have hid := normal_orient_identity d (P.diagram.center i) (P.diagram.center j)
        (P.diagram.center k) q hdi hdj
      rw [hdk, mul_zero] at hid
      have hzero := (mul_eq_zero.mp hid).resolve_left (ne_of_gt (sqNorm_pos d hd))
      exact P.diagram.general_position.no_three i j k hji.symm hkj.symm hki.symm hzero
    let bp : Barycentric P.diagram.center {i,j} q := by
      refine { b with supported := ?_ }
      intro k hk
      have hne : k ≠ i ∧ k ≠ j := by simpa using hk
      exact hsupport k hne.1 hne.2
    refine ⟨i, j, hji.symm, ?_, ⟨bp⟩⟩
    intro hz
    obtain ⟨g, hgf, hgi, hgj⟩ : ∃ g : Face P, g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
      rcases Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second
        P.diagram.normalizedCover f him hjm hji.symm with hunit | hg
      · exact (inner_pair_not_boundary P hinner hji.symm
          ((boundary_pair_iff P i j hji.symm).2 hunit)).elim
      · exact hg
    have hfgcoeff : coeff f = coeff g := coefficients_equal_across_uncut_edge
      (incident P) coeff hgf.symm
      ((pair_incident_iff P f i j).2 ⟨hji.symm, him, hjm⟩)
      ((pair_incident_iff P g i j).2 ⟨hji.symm, hgi, hgj⟩)
      (incident_card_le_two P _) hz
    have hg : coeff g ≠ 0 := by rwa [← hfgcoeff]
    let bg : Barycentric P.diagram.center g.val q := by
      refine { b with supported := ?_ }
      intro k hk
      exact hsupport k (fun hki => hk (hki ▸ hgi)) (fun hkj => hk (hkj ▸ hgj))
    obtain ⟨k, hk, hki, hkj⟩ := face_exists_third_label f i j
    obtain ⟨l, hl, hli, hlj⟩ := face_exists_third_label g i j
    have hfset := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hji.symm hki.symm hkj.symm him hjm hk
    have hgset := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members g hji.symm hli.symm hlj.symm hgi hgj hl
    have hkl : k ≠ l := by
      intro hkl
      apply hgf
      apply Subtype.ext
      rw [hgset, hfset, hkl]
    have hkg : k ∉ g.val := by rw [hgset]; simp [hki, hkj, hkl]
    have hlf : l ∉ f.val := by rw [hfset]; simp [hli, hlj, hkl.symm]
    exact opposite_sides_not_both_above hd hdi hdj (hheight k hk)
      (filled_minimum_vertex_height P coeff x q hq g hg bg l hl)
      (shared_edge_opposite_sides P f g hji.symm him hjm hk hkg hgi hgj hl hlf)
  · have hzero : ∀ j, j ≠ i → b.weight j = 0 := by
      intro j hji
      exact le_antisymm (le_of_not_gt (fun h => hsecond ⟨j, hji, h⟩)) (b.nonneg j)
    have hqi := b.eq_site_of_single_support i hzero
    by_cases hcut : ∃ j, i ≠ j ∧ rawBoundary P coeff s(i,j) ≠ 0
    · obtain ⟨j, hij, hj⟩ := hcut
      refine ⟨i, j, hij, hj, ?_⟩
      rw [hqi]
      obtain ⟨bi⟩ := hull_singleton_self P.diagram.center i
      refine ⟨{ bi with supported := ?_ }⟩
      intro k hk
      apply bi.supported
      simp only [Finset.mem_singleton]
      intro hki
      subst k
      exact hk (by simp)
    · have hnearzero : ∀ e : Sym2 (Vertex P), i ∈ e → rawBoundary P coeff e = 0 := by
        intro e hie
        obtain ⟨u,v⟩ := e
        rcases Sym2.mem_iff.mp hie with hiu | hiv
        · subst u
          by_cases hiv : i = v
          · subst v
            have hn : ∀ g : Face P, ¬ incident P g s(i,i) := by
              intro g; simp [pair_incident_iff]
            simp [rawBoundary, DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary, hn]
          · exact not_ne_iff.mp (fun hn => hcut ⟨v, hiv, hn⟩)
        · subst v
          change rawBoundary P coeff s(u,i) = 0
          rw [Sym2.eq_swap]
          by_cases hiu : i = u
          · subst u
            have hn : ∀ g : Face P, ¬ incident P g s(i,i) := by
              intro g; simp [pair_incident_iff]
            simp [rawBoundary, DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary, hn]
          · exact not_ne_iff.mp (fun hn => hcut ⟨u, hiu, hn⟩)
      have hstar (g : Face P) (hig : i ∈ g.val) : coeff g ≠ 0 := by
        have heq := coefficients_equal_on_local_path (fun e : Sym2 (Vertex P) => i ∈ e)
          (incident P) coeff (incident_card_le_two P) hnearzero
          (localFaceReach P i f g him hig)
        rwa [← heq]
      have hnd : vsmul (-1) d ≠ (0,0) := by
        intro h
        apply hd
        apply Prod.ext
        · have hx := congrArg Prod.fst h
          dsimp [vsmul] at hx ⊢
          linarith
        · have hy := congrArg Prod.snd h
          dsimp [vsmul] at hy ⊢
          linarith
      obtain ⟨a, hia, hinc⟩ := inner_neighbor_increasing P i hinner (vsmul (-1) d) hnd
      obtain ⟨g, hig, hag⟩ := edge_faces_nonempty P hia
      have hig' : i ∈ g.val := by simpa only [vertices_eq] using hig
      have hag' : a ∈ g.val := by simpa only [vertices_eq] using hag
      obtain ⟨bg⟩ := (site_in_face_iff P g i).2 hig'
      have hge := filled_minimum_vertex_height P coeff x q hq g (hstar g hig')
        (by simpa only [hqi] using bg) a hag'
      dsimp [d] at hinc hge
      rw [hqi] at hinc hge
      dsimp [dot, vsmul, vsub] at hinc hge
      exfalso
      nlinarith

def InnerCycle.carrier (C : InnerCycle P) : Set Point :=
  ⋃ i : Fin C.length, {x | Hull P.diagram.center {C.vertex i, C.vertex (finRotate C.length i)} x}

theorem InnerCycle.carrier_compact (C : InnerCycle P) : IsCompact (C.carrier P) :=
  isCompact_iUnion (fun _ => hull_compact _ _)

theorem InnerCycle.carrier_nonempty (C : InnerCycle P) : (C.carrier P).Nonempty := by
  let i : Fin C.length := ⟨0, C.length_pos⟩
  refine ⟨P.diagram.center (C.vertex i), Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
  obtain ⟨b⟩ := hull_singleton_self P.diagram.center (C.vertex i)
  exact ⟨{ b with supported := fun j hj => b.supported j (by
    simp only [Finset.mem_singleton]
    intro h; subst j; exact hj (by simp)) }⟩

theorem InnerCycle.origin_not_carrier (C : InnerCycle P) : (0,0) ∉ C.carrier P := by
  intro h
  obtain ⟨i, ⟨b⟩⟩ := Set.mem_iUnion.mp h
  obtain ⟨S⟩ := innerBoundary_supported P _ (C.edge_mem i)
  have hrod := b.disk (P.facePoint S.face) P.rho (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact P.face_rods S.face S.first_mem
    · exact P.face_rods S.face S.second_mem)
  have hlen : length (P.facePoint S.face) ≤ P.rho := by
    apply length_le_of_sq_le P.rho_nonneg
    simpa [sqDist, sqNorm] using hrod
  have hfar := P.face_length_gt_U S.guard S.face S.owner_mem
  linarith [P.below_threshold]

theorem SupportedExtraction.origin_mem (S : SupportedExtraction P) :
    (0,0) ∈ filledCarrier P S.coeff := by
  apply (mem_filledCarrier P S.coeff _).2
  refine ⟨S.origin.face, S.origin_selected, ?_⟩
  refine ⟨⟨fun i => if i ∈ S.origin.face.val then S.origin.weight i else 0,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; split_ifs with hi; exact S.origin.nonnegative i hi; norm_num
  · intro i hi; simp [hi]
  · simpa [← Finset.sum_filter] using S.origin.mass
  · simpa [ite_mul, ← Finset.sum_filter] using S.origin.barycenter_x
  · simpa [ite_mul, ← Finset.sum_filter] using S.origin.barycenter_y

theorem SupportedExtraction.minimum_on_circle (S : SupportedExtraction P)
    (x q : Point) (hx : x ∉ filledCarrier P S.coeff) (hq : q ∈ filledCarrier P S.coeff)
    (hmin : ∀ z ∈ filledCarrier P S.coeff, sqDist x q ≤ sqDist x z) : q ∈ S.circle.carrier P := by
  obtain ⟨i, j, hij, hcut, hqedge⟩ := filled_minimum_boundary P S.coeff S.onlyIII x q
    (fun h => hx (h ▸ hq)) hq hmin
  rw [rawBoundary_eq_lift P S.coeff (S.circle.chain P) S.fill_eq] at hcut
  have hedge : s(i,j) ∈ (graph P).edgeSet := by
    by_contra hn
    simp [liftChain, hn] at hcut
  have hchain : S.circle.chain P ⟨s(i,j),hedge⟩ ≠ 0 := by
    simpa [liftChain, hedge] using hcut
  obtain ⟨k, hk⟩ := S.circle.chain_supported P _ hchain
  have hpair := congrArg (fun e : Edge P => e.val.toFinset) hk
  have hset : ({i,j} : Finset (Vertex P)) =
      {S.circle.vertex k,S.circle.vertex (finRotate S.circle.length k)} := by
    simpa [InnerCycle.edge, Sym2.toFinset_mk_eq] using hpair
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  change Hull P.diagram.center _ q
  simpa only [hset] using hqedge

/-- A compact filling has no geometric frontier away from its actual
circle.  Approximate an alleged extra frontier point by outside points and
use their nearest points; the squared parallelogram inequality closes the
argument with one finite positive distance. -/
theorem SupportedExtraction.frontier_subset_circle (S : SupportedExtraction P) :
    frontier (filledCarrier P S.coeff) ⊆ S.circle.carrier P := by
  intro q hfront
  have hq : q ∈ filledCarrier P S.coeff := by
    have h := hfront.1
    rwa [(filledCarrier_compact P S.coeff).isClosed.closure_eq] at h
  by_contra hqnot
  obtain ⟨b, hb, hbmin⟩ := (S.circle.carrier_compact P).exists_isMinOn
    (S.circle.carrier_nonempty P) (show ContinuousOn (fun z : Point => sqDist q z)
      (S.circle.carrier P) by fun_prop [sqDist])
  have hd : 0 < sqDist q b := sqDist_pos (fun h => hqnot (h.symm ▸ hb))
  let U : Set Point := {x | sqDist q x < sqDist q b / 16}
  have hU : IsOpen U := isOpen_lt (by fun_prop [sqDist]) continuous_const
  have hqU : q ∈ U := by
    change sqDist q q < sqDist q b / 16
    have hself : sqDist q q = 0 := by simp [sqDist]
    rw [hself]
    exact div_pos hd (by norm_num)
  have hnot : ¬ U ⊆ filledCarrier P S.coeff := by
    intro hsub
    apply hfront.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hqU) hsub)
  obtain ⟨x, hxU, hx⟩ := Set.not_subset.mp hnot
  obtain ⟨z, hz, hzmin⟩ := (filledCarrier_compact P S.coeff).exists_isMinOn
    ⟨q, hq⟩ (show ContinuousOn (fun y : Point => sqDist x y) (filledCarrier P S.coeff) by
      fun_prop [sqDist])
  have hzmin' := isMinOn_iff.mp hzmin
  have hzC := S.minimum_on_circle P x z hx hz hzmin'
  have hdist := isMinOn_iff.mp hbmin z hzC
  have hxz := hzmin' q hq
  have hswap : sqDist x q = sqDist q x := by dsimp [sqDist]; ring
  have hpar : sqDist q z ≤ 2*sqDist q x + 2*sqDist x z := by
    have hnorm := sqNorm_nonneg (vsub (vadd q z) (vsmul 2 x))
    dsimp [sqNorm, vsub, vadd, vsmul, sqDist] at hnorm ⊢
    nlinarith
  dsimp [U] at hxU
  rw [hswap] at hxz
  nlinarith

theorem hull_pair_blend {i j : Vertex P} (hij : i ≠ j) {x : Point}
    (hx : Hull P.diagram.center {i,j} x) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ blend t (P.diagram.center i) (P.diagram.center j) = x := by
  obtain ⟨b⟩ := hx
  have hsum (g : Vertex P → ℝ) : (∑ k, b.weight k * g k) =
      b.weight i * g i + b.weight j * g j := by
    calc
      _ = ∑ k ∈ ({i,j} : Finset (Vertex P)), b.weight k * g k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp [b.supported k hk]
      _ = _ := by simp [hij]
  have hmass : b.weight i + b.weight j = 1 := by
    simpa using (hsum (fun _ => 1)).symm.trans (by simpa using b.mass)
  have hj : b.weight j = 1 - b.weight i := by linarith
  refine ⟨b.weight i, b.nonneg i, by linarith [b.nonneg j], ?_⟩
  apply Prod.ext
  · have h := (hsum (fun k => (P.diagram.center k).1)).symm.trans b.first
    dsimp [blend]
    simpa only [hj] using h
  · have h := (hsum (fun k => (P.diagram.center k).2)).symm.trans b.second
    dsimp [blend]
    simpa only [hj] using h

/-- Every positive direction meets a real edge of this same simple circle. -/
theorem SupportedExtraction.ray_cover (S : SupportedExtraction P) :
    ∀ u : Point, sqNorm u = 1 → ∃ i : Fin S.circle.length, ∃ a t : ℝ,
      0 ≤ a ∧ a ≤ 1 ∧ 0 < t ∧
      blend a (P.diagram.center (S.circle.vertex i))
        (P.diagram.center (S.circle.vertex (finRotate S.circle.length i))) = vsmul t u := by
  intro u hu
  let T : Set ℝ := Set.Icc 0 2 ∩ (fun t : ℝ => vsmul t u) ⁻¹' filledCarrier P S.coeff
  have hcont : Continuous (fun t : ℝ => vsmul t u) := by fun_prop [vsmul]
  have hcompact : IsCompact T := isCompact_Icc.inter_right
    ((filledCarrier_compact P S.coeff).isClosed.preimage hcont)
  have hzero : (0 : ℝ) ∈ T := ⟨by norm_num, by simpa [vsmul] using S.origin_mem P⟩
  obtain ⟨t, ht, hmax⟩ := hcompact.exists_isMaxOn ⟨0,hzero⟩ continuousOn_id
  have ht2 : t < 2 := by
    have hunit := (unitDisk_iff _).1 (filledCarrier_unit P S.coeff ht.2)
    have hscale : sqNorm (vsmul t u) = t^2*sqNorm u := by dsimp [sqNorm, vsmul]; ring
    rw [hscale, hu, mul_one] at hunit
    nlinarith [ht.1.1]
  have hfront : vsmul t u ∈ frontier (filledCarrier P S.coeff) := by
    refine ⟨?_, ?_⟩
    · rw [(filledCarrier_compact P S.coeff).isClosed.closure_eq]
      exact ht.2
    · intro hint
      let U : Set ℝ := (fun s : ℝ => vsmul s u) ⁻¹' interior (filledCarrier P S.coeff)
      have hU : IsOpen U := isOpen_interior.preimage hcont
      obtain ⟨s, hts, hs2, hsU⟩ := Geometry.Circle.CircleArcConvexity.exists_right_mem_open hU hint ht2
      change vsmul s u ∈ interior (filledCarrier P S.coeff) at hsU
      have hsCarrier : vsmul s u ∈ filledCarrier P S.coeff := interior_subset hsU
      have hsT : s ∈ T := ⟨⟨ht.1.1.trans hts.le, hs2.le⟩, hsCarrier⟩
      exact (not_lt_of_ge (isMaxOn_iff.mp hmax s hsT)) hts
  have hcircle := S.frontier_subset_circle P hfront
  have htpos : 0 < t := by
    apply lt_of_le_of_ne ht.1.1
    intro heq
    apply S.circle.origin_not_carrier P
    simpa [← heq, vsmul] using hcircle
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcircle
  have hne := innerBoundary_ne P _ (S.circle.edge_mem i)
  obtain ⟨a, ha0, ha1, hai⟩ := hull_pair_blend P hne hi
  exact ⟨i, a, t, ha0, ha1, htpos, hai⟩

end
end DiskCovering.N18.Lower.Classification.ActualDisk
