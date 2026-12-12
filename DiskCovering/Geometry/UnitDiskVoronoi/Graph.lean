module

public import DiskCovering.Geometry.UnitDiskVoronoi.Edges
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! Adjacency, connectivity, and straight-site incidence of the finite unit-disk Voronoi dual. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (FourPointCocircular PerturbationCurve blend blend_inUnitDisk cross sqNorm vsmul vsub)

noncomputable section

def VoronoiAdjacent {m : ℕ} (centers : Fin m → Point) (i j : Fin m) : Prop :=
  i ≠ j ∧ ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p

@[symm] theorem VoronoiAdjacent.symm {m : ℕ} {centers : Fin m → Point} {i j : Fin m}
    (h : VoronoiAdjacent centers i j) : VoronoiAdjacent centers j i :=
  ⟨h.1.symm, let ⟨p, hp, hq⟩ := h.2; ⟨p, hq, hp⟩⟩

def voronoiDualGraph {m : ℕ} (centers : Fin m → Point) (i j : Fin m) : Prop :=
  VoronoiAdjacent centers i j

private theorem blend_eq_first_parameter_one {p q : Point} (hpq : p ≠ q)
    {a : ℝ} (h : blend a p q = p) : a = 1 := by
  by_contra ha
  have hcoeff : 1-a ≠ 0 := by
    intro hc
    apply ha
    linarith
  have hvec : vsmul (1-a) (vsub q p) = (0,0) := by
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      dsimp [blend,vsmul,vsub] at hx ⊢
      nlinarith
    · have hy := congrArg Prod.snd h
      dsimp [blend,vsmul,vsub] at hy ⊢
      nlinarith
  have hx : q.1=p.1 := by
    have hx := congrArg Prod.fst hvec
    dsimp [vsmul,vsub] at hx
    rcases mul_eq_zero.mp hx with hzero | hzero
    · exact (hcoeff hzero).elim
    · linarith
  have hy : q.2=p.2 := by
    have hy := congrArg Prod.snd hvec
    dsimp [vsmul,vsub] at hy
    rcases mul_eq_zero.mp hy with hzero | hzero
    · exact (hcoeff hzero).elim
    · linarith
  exact hpq (by ext <;> linarith)

private theorem blend_eq_second_parameter_zero {p q : Point} (hpq : p ≠ q)
    {a : ℝ} (h : blend a p q = q) : a = 0 := by
  have hswap : blend a p q = blend (1-a) q p := by
    ext <;> simp [blend] <;> ring
  have hone := blend_eq_first_parameter_one (Ne.symm hpq) (hswap.symm.trans h)
  linarith

theorem voronoiDualGraph_symmetric {m : ℕ} (centers : Fin m → Point) :
    ∀ {i j}, voronoiDualGraph centers i j → voronoiDualGraph centers j i := by
  intro i j (h : VoronoiAdjacent centers i j)
  exact h.symm

theorem voronoiDualGraph_irrefl {m : ℕ} (centers : Fin m → Point) :
    ∀ i, ¬voronoiDualGraph centers i i := by
  intro i h
  exact h.1 rfl

/-- Each pair of sites in an extracted trivalent face is an edge of the
actual Voronoi adjacency relation, witnessed by that face's common point. -/
theorem VoronoiFace.edge_is_voronoi_adjacent
    {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (a b : Fin 3) (hab : a ≠ b) :
    voronoiDualGraph centers (f.labels a) (f.labels b) := by
  have hne : f.labels a ≠ f.labels b := f.labels.injective.ne hab
  exact ⟨hne, f.witness,
    f.witness_mem hnoThree (f.labels a) (f.labels_mem a),
    f.witness_mem hnoThree (f.labels b) (f.labels_mem b)⟩

private theorem unitDisk_convex :
    Convex ℝ {p : Point | inUnitDisk p} := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  have hsum : a ≤ 1 := by linarith
  have hblend := blend_inUnitDisk ha hsum hp hq
  have heq : a • p + (1-a) • q = blend a p q := by
    ext <;> simp [blend]
  rw [heq]
  exact hblend

theorem voronoiCell_isClosed {m : ℕ} (centers : Fin m → Point) (i : Fin m) :
    IsClosed {p : Point | VoronoiCell centers i p} := by
  have hDisk : IsClosed {p : Point | inUnitDisk p} := by
    change IsClosed {p : Point | sqDist p (0,0) ≤ 1}
    exact isClosed_le (by fun_prop [sqDist]) continuous_const
  have hNear : ∀ j, IsClosed {p : Point |
      sqDist p (centers i) ≤ sqDist p (centers j)} := by
    intro j
    exact isClosed_le (by fun_prop [sqDist]) (by fun_prop [sqDist])
  rw [show {p : Point | VoronoiCell centers i p} =
      {p : Point | inUnitDisk p} ∩
        ⋂ j, {p : Point | sqDist p (centers i) ≤ sqDist p (centers j)} by
    ext p
    simp [VoronoiCell]]
  exact hDisk.inter (isClosed_iInter hNear)

private theorem center_is_own_voronoi_cell {m : ℕ} (centers : Fin m → Point)
    (hcenters : ∀ i, inUnitDisk (centers i)) (i : Fin m) :
    VoronoiCell centers i (centers i) := by
  refine ⟨hcenters i, ?_⟩
  intro j
  simp [sqDist]
  positivity

/-- The actual Voronoi adjacency graph is connected on every nonempty
collection of centers contained in the unit disk.  This follows from the
connected unit disk and the finite closed cover by its Voronoi cells. -/
theorem voronoiDualGraph_reachable {m : ℕ} [NeZero m] (centers : Fin m → Point)
    (hcenters : ∀ i, inUnitDisk (centers i)) :
    ∀ i j, Relation.ReflTransGen (VoronoiAdjacent centers) i j := by
  classical
  intro i j
  by_contra hnot
  let Reach := fun k : Fin m => Relation.ReflTransGen (VoronoiAdjacent centers) i k
  let Cell := fun k : Fin m => {p : Point | VoronoiCell centers k p}
  let A : Set Point := ⋃ k, if Reach k then Cell k else ∅
  let B : Set Point := ⋃ k, if Reach k then ∅ else Cell k
  have hAclosed : IsClosed A := by
    unfold A
    apply isClosed_iUnion_of_finite
    intro k
    by_cases hk : Reach k <;> simp [hk, Cell, voronoiCell_isClosed]
  have hBclosed : IsClosed B := by
    unfold B
    apply isClosed_iUnion_of_finite
    intro k
    by_cases hk : Reach k <;> simp [hk, Cell, voronoiCell_isClosed]
  have hcover : ∀ p, inUnitDisk p → p ∈ A ∨ p ∈ B := by
    intro p hp
    obtain ⟨k, hk⟩ := closest_cell_exists centers p hp
    by_cases hr : Reach k
    · left
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      simp [Cell, hr, hk]
    · right
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      simp [Cell, hr, hk]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    rcases Set.mem_iUnion.1 hpA with ⟨k, hk⟩
    rcases Set.mem_iUnion.1 hpB with ⟨l, hl⟩
    by_cases hrk : Reach k
    · by_cases hrl : Reach l
      · simp [hrl] at hl
      · have hcellK : VoronoiCell centers k p := by simpa [Cell, hrk] using hk
        have hcellL : VoronoiCell centers l p := by simpa [Cell, hrl] using hl
        have hkl : k ≠ l := by
          intro h
          subst l
          exact hrl hrk
        have hedge : VoronoiAdjacent centers k l := ⟨hkl, p, hcellK, hcellL⟩
        exact hrl (hrk.tail hedge)
    · simp [hrk] at hk
  have hconv : Convex ℝ {p : Point | inUnitDisk p} := unitDisk_convex
  have hD : IsConnected {p : Point | inUnitDisk p} :=
    hconv.isConnected ⟨(0,0), by norm_num [inUnitDisk, sqDist]⟩
  have hsub : {p : Point | inUnitDisk p} ⊆ Aᶜ ∪ Bᶜ := by
    intro p hp
    rcases hcover p hp with hA | hB
    · right
      intro hBp
      exact ((Set.disjoint_left.mp hdisj) hA) hBp
    · left
      intro hAp
      exact ((Set.disjoint_left.mp hdisj) hAp) hB
  have hA_nonempty : ({p : Point | inUnitDisk p} ∩ Aᶜ).Nonempty := by
    refine ⟨centers j, hcenters j, ?_⟩
    intro hjA
    rcases Set.mem_iUnion.1 hjA with ⟨k, hk⟩
    by_cases hrk : Reach k
    · have hcellK : VoronoiCell centers k (centers j) := by
        simpa [Cell, hrk] using hk
      have hcellJ := center_is_own_voronoi_cell centers hcenters j
      by_cases hkj : k = j
      · subst k
        exact hnot (by simpa [Reach] using hrk)
      · have hedge : VoronoiAdjacent centers k j := ⟨hkj, centers j, hcellK, hcellJ⟩
        exact hnot (hrk.tail hedge)
    · simp [hrk] at hk
  have hB_nonempty : ({p : Point | inUnitDisk p} ∩ Bᶜ).Nonempty := by
    refine ⟨centers i, hcenters i, ?_⟩
    intro hiB
    rcases Set.mem_iUnion.1 hiB with ⟨k, hk⟩
    by_cases hrk : Reach k
    · simp [hrk] at hk
    · have hcellK : VoronoiCell centers k (centers i) := by
        simpa [Cell, hrk] using hk
      have hcellI := center_is_own_voronoi_cell centers hcenters i
      by_cases hki : k = i
      · subst k
        exact hrk (by simpa [Reach] using
          (Relation.ReflTransGen.refl :
            Relation.ReflTransGen (VoronoiAdjacent centers) i i))
      · have hedge : VoronoiAdjacent centers i k :=
          ⟨Ne.symm hki, centers i, hcellI, hcellK⟩
        exact hrk (Relation.ReflTransGen.single hedge)
  obtain ⟨p, hpD, hpOpen⟩ := hD.2 Aᶜ Bᶜ hAclosed.isOpen_compl hBclosed.isOpen_compl
    hsub hA_nonempty hB_nonempty
  rcases hcover p hpD with hpA | hpB
  · exact hpOpen.1 hpA
  · exact hpOpen.2 hpB

/-- No two actual disjoint-endpoint edges of the Voronoi dual cross properly
when drawn as straight segments between their center labels. -/
theorem voronoiDualGraph_crossing_free {m : ℕ} (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hijEdge : voronoiDualGraph centers i j)
    (hklEdge : voronoiDualGraph centers k l)
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hcross : blend a (centers i) (centers j) = blend b (centers k) (centers l)) : False := by
  exact no_crossing_pair_voronoi_adjacencies centers hnoFour hij hik hil hjk hjl hkl
    ha ha1 hb hb1 hijEdge.2.choose_spec.1 hijEdge.2.choose_spec.2
    hklEdge.2.choose_spec.1 hklEdge.2.choose_spec.2 hcross

/-- No third site center lies on the affine line through two distinct centers
in general position. -/
theorem third_center_not_on_site_line {m : ℕ}
    (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a : ℝ}
    (hpoint : blend a (centers i) (centers j) = centers k) : False := by
  have hvec : vsub (centers k) (centers i) =
      vsmul (1-a) (vsub (centers j) (centers i)) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hpoint
      dsimp [blend,vsub,vsmul] at h ⊢
      nlinarith
    · have h := congrArg Prod.snd hpoint
      dsimp [blend,vsub,vsmul] at h ⊢
      nlinarith
  have hcol : Basic.PerturbationCurve.orientation
      (centers i) (centers j) (centers k) = 0 := by
    change cross (vsub (centers j) (centers i))
      (vsub (centers k) (centers i)) = 0
    rw [hvec]
    dsimp [cross,vsub,vsmul]
    ring
  exact (hnoThree i j k hij hjk hik hcol).elim

/-- Any intersection of two closed straight segments for actual Voronoi graph
edges forces the edges to share a center label. The proof separates interior
crossings, third-center-on-edge cases, and common endpoints. -/
theorem voronoiDualGraph_segment_intersection_shares_endpoint {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m}
    (hij : voronoiDualGraph centers i j)
    (hkl : voronoiDualGraph centers k l)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers k) (centers l)) :
    i = k ∨ i = l ∨ j = k ∨ j = l := by
  by_contra hNo
  have hik : i ≠ k := fun h => hNo (Or.inl h)
  have hil : i ≠ l := fun h => hNo (Or.inr (Or.inl h))
  have hjk : j ≠ k := fun h => hNo (Or.inr (Or.inr (Or.inl h)))
  have hjl : j ≠ l := fun h => hNo (Or.inr (Or.inr (Or.inr h)))
  have hA : a = 0 ∨ a = 1 ∨ (0 < a ∧ a < 1) := by
    by_cases h : 0 < a
    · by_cases h' : a < 1
      · exact Or.inr (Or.inr ⟨h,h'⟩)
      · right
        left
        linarith
    · left
      linarith
  have hB : b = 0 ∨ b = 1 ∨ (0 < b ∧ b < 1) := by
    by_cases h : 0 < b
    · by_cases h' : b < 1
      · exact Or.inr (Or.inr ⟨h,h'⟩)
      · right
        left
        linarith
    · left
      exact le_antisymm (not_lt.mp h) hb0
  rcases hA with haZero | haOne | ⟨haPos,haLt⟩
  · rcases hB with hbZero | hbOne | ⟨hbPos,hbLt⟩
    · have hEq : centers j = centers l := by
        simpa [blend,haZero,hbZero] using hcross
      exact hNo (Or.inr (Or.inr (Or.inr (hinj hEq))))
    · have hEq : centers j = centers k := by
        simpa [blend,haZero,hbOne] using hcross
      exact hNo (Or.inr (Or.inr (Or.inl (hinj hEq))))
    · have hEq : blend b (centers k) (centers l) = centers j := by
        simpa [blend,haZero] using hcross.symm
      exact third_center_not_on_site_line centers hnoThree hkl.1
        (Ne.symm hjl) (Ne.symm hjk) hEq
  · rcases hB with hbZero | hbOne | ⟨hbPos,hbLt⟩
    · have hEq : centers i = centers l := by
        simpa [blend,haOne,hbZero] using hcross
      exact hNo (Or.inr (Or.inl (hinj hEq)))
    · have hEq : centers i = centers k := by
        simpa [blend,haOne,hbOne] using hcross
      exact hNo (Or.inl (hinj hEq))
    · have hEq : blend b (centers k) (centers l) = centers i := by
        simpa [blend,haOne] using hcross.symm
      exact third_center_not_on_site_line centers hnoThree hkl.1
        (Ne.symm hil) (Ne.symm hik) hEq
  · rcases hB with hbZero | hbOne | ⟨hbPos,hbLt⟩
    · have hEq : blend a (centers i) (centers j) = centers l := by
        simpa [blend,hbZero] using hcross
      exact third_center_not_on_site_line centers hnoThree hij.1 hjl hil hEq
    · have hEq : blend a (centers i) (centers j) = centers k := by
        simpa [blend,hbOne] using hcross
      exact third_center_not_on_site_line centers hnoThree hij.1 hjk hik hEq
    · exact no_crossing_pair_voronoi_adjacencies centers hnoFour hij.1 hik hil hjk hjl hkl.1
        haPos haLt hbPos hbLt hij.2.choose_spec.1 hij.2.choose_spec.2
        hkl.2.choose_spec.1 hkl.2.choose_spec.2 hcross

/-- Two lines through one site and two other noncollinear sites meet only at
the shared site; parameters other than `1` represent points away from it. -/
theorem incident_site_lines_intersect_only_at_common_site {m : ℕ}
    (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers i) (centers k)) : False := by
  have hvec : vsmul (1-a) (vsub (centers j) (centers i)) =
      vsmul (1-b) (vsub (centers k) (centers i)) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hcross
      dsimp [blend,vsub,vsmul] at h ⊢
      nlinarith
    · have h := congrArg Prod.snd hcross
      dsimp [blend,vsub,vsmul] at h ⊢
      nlinarith
  have hfactor : (1-a)*(1-b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha))
      (sub_ne_zero.mpr (Ne.symm hb))
  have hdet : (1-a)*(1-b) *
      cross (vsub (centers j) (centers i))
        (vsub (centers k) (centers i)) = 0 := by
    calc
      _ = cross (vsmul (1-a) (vsub (centers j) (centers i)))
          (vsmul (1-b) (vsub (centers k) (centers i))) := by
            dsimp [cross,vsmul]
            ring
      _ = cross (vsmul (1-b) (vsub (centers k) (centers i)))
          (vsmul (1-b) (vsub (centers k) (centers i))) := by rw [hvec]
      _ = 0 := by dsimp [cross,vsmul]; ring
  have hcol : Basic.PerturbationCurve.orientation
      (centers i) (centers j) (centers k) = 0 := by
    have hcrossZero : cross (vsub (centers j) (centers i))
        (vsub (centers k) (centers i)) = 0 := by
      rcases mul_eq_zero.mp hdet with hzero | hzero
      · exact (hfactor hzero).elim
      · exact hzero
    exact hcrossZero
  exact (hnoThree i j k hij hjk hik hcol).elim

/-- Two consecutive straight edges of a noncollinear site cycle intersect
only at their shared center, even when their full closed segments are used. -/
theorem adjacent_site_segments_intersect_at_shared_site {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers j) (centers k)) : a = 0 ∧ b = 1 := by
  by_cases haZero : a=0
  · have hEq : blend b (centers j) (centers k) = centers j := by
      simpa [blend,haZero] using hcross.symm
    have hbOne := blend_eq_first_parameter_one (hinj.ne hjk) hEq
    exact ⟨haZero,hbOne⟩
  · by_cases haOne : a=1
    · have hEq : blend b (centers j) (centers k) = centers i := by
        simpa [blend,haOne] using hcross.symm
      exact (third_center_not_on_site_line centers hnoThree
        hjk (Ne.symm hik) (Ne.symm hij) hEq).elim
    · have haPos : 0<a := lt_of_le_of_ne ha0 (Ne.symm haZero)
      have haLt : a<1 := lt_of_le_of_ne ha1 haOne
      by_cases hbZero : b=0
      · have hEq : blend a (centers i) (centers j) = centers k := by
          simpa [blend,hbZero] using hcross
        exact (third_center_not_on_site_line centers hnoThree hij hjk hik hEq).elim
      · by_cases hbOne : b=1
        · have hEq : blend a (centers i) (centers j) = centers j := by
            simpa [blend,hbOne] using hcross
          have haEq := blend_eq_second_parameter_zero (hinj.ne hij) hEq
          exact (haZero haEq).elim
        · have hswap : blend a (centers i) (centers j) =
              blend (1-a) (centers j) (centers i) := by
            ext <;> simp [blend] <;> ring
          have hlines : blend (1-a) (centers j) (centers i) =
              blend b (centers j) (centers k) := hswap.symm.trans hcross
          have hparamA : 1-a ≠ 1 := by
            intro h
            have haEqZero : a=0 := by linarith
            exact haZero haEqZero
          exact (incident_site_lines_intersect_only_at_common_site centers hnoThree
            (Ne.symm hij) hik hjk hparamA hbOne hlines).elim

/-- The two projection-extreme endpoints of every actual dual edge lie on
the outer circle or are witnesses of actual extracted trivalent faces. -/
theorem voronoiDualGraph_edge_extrema_types {m : ℕ}
    (centers : Fin m → Point) (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j : Fin m} (hedge : voronoiDualGraph centers i j) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (sqNorm pmin = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax) := by
  exact shared_pair_cell_extrema_are_boundary_or_face centers hcenters hnoThree
    hedge.1 hedge.2

end
end DiskCovering.Geometry.UnitDiskVoronoi
