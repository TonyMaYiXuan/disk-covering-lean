module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.UnitDiskVoronoi.Cells
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

/-! Finite unit-circle ties and their exact sorted turn cuts; no mesh or numerical arc cap. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter cross dot length no_bisector_tangent_to_unit_boundary sqDist_eq sqNorm unitDisk_iff vsub)

noncomputable section

def boundaryCellParamSet {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Set ℝ :=
  {u | VoronoiCell centers i (boundaryPoint u)}

def boundaryCellContactTurns {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ boundaryCellParamSet centers i

theorem exists_boundary_turn_param {p : Point} (hp : sqNorm p = 1) :
    ∃ u, u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u = p := by
  have hp' : p.1^2+p.2^2=1 := by simpa [sqNorm] using hp
  have hx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    constructor <;> nlinarith [hp', sq_nonneg (p.1+1), sq_nonneg (p.1-1)]
  let θ : ℝ := Real.arccos p.1
  let α : ℝ := θ/(2*Real.pi)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; exact Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := by dsimp [θ]; exact Real.arccos_le_pi _
  have hpi2 : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hα0 : 0 ≤ α := by dsimp [α]; exact div_nonneg hθ0 hpi2.le
  have hαhalf : α ≤ 1/2 := by
    dsimp [α]
    apply (div_le_iff₀ hpi2).2
    nlinarith [hθpi]
  have hangle : 2*Real.pi*α = θ := by
    dsimp [α]
    field_simp [ne_of_gt hpi2]
  have hcos : Real.cos θ = p.1 := by
    dsimp [θ]
    exact Real.cos_arccos hx.1 hx.2
  have hrad : 1-p.1^2=p.2^2 := by nlinarith [hp']
  have hsin : Real.sin θ = |p.2| := by
    dsimp [θ]
    rw [Real.sin_arccos, hrad, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ p.2
  · refine ⟨α, ⟨hα0, hαhalf.trans (by norm_num : (1/2:ℝ)≤1)⟩, ?_⟩
    apply Prod.ext
    · change Real.cos (2*Real.pi*α)=p.1
      rw [hangle, hcos]
    · change Real.sin (2*Real.pi*α)=p.2
      rw [hangle, hsin, abs_of_nonneg hy]
  · have hyneg : p.2 < 0 := lt_of_not_ge hy
    let u : ℝ := 1-α
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hαhalf]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [hα0]
    have hangle' : 2*Real.pi*u = 2*Real.pi-θ := by
      dsimp [u]
      rw [mul_sub, hangle]
      ring
    have hcos' : Real.cos (2*Real.pi-θ)=Real.cos θ := by
      calc
        Real.cos (2*Real.pi-θ) = Real.cos (-θ+2*Real.pi) := by congr 1; ring
        _ = Real.cos (-θ) := Real.cos_add_two_pi _
        _ = Real.cos θ := Real.cos_neg _
    have hsin' : Real.sin (2*Real.pi-θ)=-Real.sin θ := by
      calc
        Real.sin (2*Real.pi-θ) = Real.sin (-θ+2*Real.pi) := by congr 1; ring
        _ = Real.sin (-θ) := Real.sin_add_two_pi _
        _ = -Real.sin θ := Real.sin_neg _
    refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
    apply Prod.ext
    · change Real.cos (2*Real.pi*u)=p.1
      rw [hangle', hcos', hcos]
    · change Real.sin (2*Real.pi*u)=p.2
      rw [hangle', hsin', hsin, abs_of_neg hyneg]
      ring

theorem boundaryCellParamSet_isClosed {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsClosed (boundaryCellParamSet centers i) := by
  have hpoint : Continuous boundaryPoint := by
    fun_prop [boundaryPoint]
  have hdist (j : Fin n) :
      Continuous (fun u => sqDist (boundaryPoint u) (centers j)) := by
    fun_prop [sqDist, vsub, sqNorm, boundaryPoint]
  have hcell : IsClosed {u | VoronoiCell centers i (boundaryPoint u)} := by
    have hset : {u | VoronoiCell centers i (boundaryPoint u)} =
        ⋂ j : Fin n, {u | sqDist (boundaryPoint u) (centers i) ≤
          sqDist (boundaryPoint u) (centers j)} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, VoronoiCell]
      constructor
      · rintro ⟨_, h⟩ j
        exact h j
      · intro h
        refine ⟨?_, h⟩
        rw [unitDisk_iff, boundaryPoint_sqNorm]
    rw [hset]
    exact isClosed_iInter fun j => isClosed_le (hdist i) (hdist j)
  simpa [boundaryCellParamSet] using hcell

theorem boundaryCellContactTurns_isClosed {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsClosed (boundaryCellContactTurns centers i) := by
  unfold boundaryCellContactTurns
  exact isClosed_Icc.inter (boundaryCellParamSet_isClosed centers i)

theorem boundaryCellContactTurns_isCompact {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsCompact (boundaryCellContactTurns centers i) := by
  apply IsCompact.of_isClosed_subset isCompact_Icc
    (boundaryCellContactTurns_isClosed centers i)
  intro u hu
  exact hu.1

/-- A line meets the unit circle in at most two distinct points, expressed
through the determinant of two chord vectors. -/
private theorem unit_circle_no_three_collinear {p q r : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1) (hr : sqNorm r = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cross (vsub q p) (vsub r p) ≠ 0 := by
  intro hcol
  let dx : ℝ := q.1-p.1
  let dy : ℝ := q.2-p.2
  have hnonzero : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    apply Prod.ext <;> dsimp [dx,dy] at h ⊢ <;> linarith
  by_cases hdx : dx ≠ 0
  · let t : ℝ := (r.1-p.1)/dx
    have hx : r.1-p.1=t*dx := by
      dsimp [t]
      field_simp [hdx]
    have hcol' : dx*(r.2-p.2)=dy*(r.1-p.1) := by
      dsimp [cross,vsub,dx,dy] at hcol ⊢
      nlinarith
    have hyprod : dx*((r.2-p.2)-t*dy)=0 := by
      rw [mul_sub]
      rw [hx] at hcol'
      nlinarith [hcol']
    have hy : r.2-p.2=t*dy := by
      rcases mul_eq_zero.mp hyprod with hzero | hzero
      · exact (hdx hzero).elim
      · linarith
    have hqx : q.1=p.1+dx := by dsimp [dx]; ring
    have hqy : q.2=p.2+dy := by dsimp [dy]; ring
    have hrx : r.1=p.1+t*dx := by linarith
    have hry : r.2=p.2+t*dy := by linarith
    have hqexp : 2*(p.1*dx+p.2*dy)+dx^2+dy^2=0 := by
      dsimp [sqNorm] at hp hq
      rw [hqx,hqy] at hq
      nlinarith only [hp,hq]
    have hrexp : 2*t*(p.1*dx+p.2*dy)+t^2*(dx^2+dy^2)=0 := by
      dsimp [sqNorm] at hp hr
      rw [hrx,hry] at hr
      nlinarith only [hp,hr]
    have hqscaled := congrArg (fun x : ℝ => t*x) hqexp
    have hfactor : t*(t-1)*(dx^2+dy^2)=0 := by linear_combination hrexp - hqscaled
    have hnorm : 0 < dx^2+dy^2 := by
      have : 0 < dx^2 := sq_pos_of_ne_zero hdx
      nlinarith [sq_nonneg dy]
    rcases mul_eq_zero.mp hfactor with hleft | hzero
    · rcases mul_eq_zero.mp hleft with ht0 | ht1
      · apply hpr
        apply Prod.ext
        · rw [hrx]
          simp [ht0]
        · rw [hry]
          simp [ht0]
      · have ht : t=1 := by linarith
        apply hqr
        apply Prod.ext
        · rw [hrx,hqx]
          rw [ht]
          ring
        · rw [hry,hqy]
          rw [ht]
          ring
    · exact (ne_of_gt hnorm) hzero
  · have hdy : dy ≠ 0 := by
      rcases hnonzero with h | h
      · exact (hdx h).elim
      · exact h
    let t : ℝ := (r.2-p.2)/dy
    have hy : r.2-p.2=t*dy := by
      dsimp [t]
      field_simp [hdy]
    have hcol' : dx*(r.2-p.2)=dy*(r.1-p.1) := by
      dsimp [cross,vsub,dx,dy] at hcol ⊢
      nlinarith
    have hxprod : dy*((r.1-p.1)-t*dx)=0 := by
      rw [mul_sub]
      rw [hy] at hcol'
      nlinarith [hcol']
    have hx : r.1-p.1=t*dx := by
      rcases mul_eq_zero.mp hxprod with hzero | hzero
      · exact (hdy hzero).elim
      · linarith
    have hqx : q.1=p.1+dx := by dsimp [dx]; ring
    have hqy : q.2=p.2+dy := by dsimp [dy]; ring
    have hrx : r.1=p.1+t*dx := by linarith
    have hry : r.2=p.2+t*dy := by linarith
    have hqexp : 2*(p.1*dx+p.2*dy)+dx^2+dy^2=0 := by
      dsimp [sqNorm] at hp hq
      rw [hqx,hqy] at hq
      nlinarith only [hp,hq]
    have hrexp : 2*t*(p.1*dx+p.2*dy)+t^2*(dx^2+dy^2)=0 := by
      dsimp [sqNorm] at hp hr
      rw [hrx,hry] at hr
      nlinarith only [hp,hr]
    have hqscaled := congrArg (fun x : ℝ => t*x) hqexp
    have hfactor : t*(t-1)*(dx^2+dy^2)=0 := by linear_combination hrexp - hqscaled
    have hnorm : 0 < dx^2+dy^2 := by
      have : 0 < dy^2 := sq_pos_of_ne_zero hdy
      nlinarith [sq_nonneg dx]
    rcases mul_eq_zero.mp hfactor with hleft | hzero
    · rcases mul_eq_zero.mp hleft with ht0 | ht1
      · apply hpr
        apply Prod.ext
        · rw [hrx]
          simp [ht0]
        · rw [hry]
          simp [ht0]
      · have ht : t=1 := by linarith
        apply hqr
        apply Prod.ext
        · rw [hrx,hqx]
          rw [ht]
          ring
        · rw [hry,hqy]
          rw [ht]
          ring
    · exact (ne_of_gt hnorm) hzero

/-- Two distinct centers can share at most two points of the unit boundary.
The conclusion counts geometric points, so it includes all ties in a
multi-cell contact without choosing a pairwise tie-breaking order. -/
theorem boundary_contact_pair_at_most_two {n : ℕ}
    (centers : Fin n → Point) {i j : Fin n}
    (hcenters : centers i ≠ centers j)
    {p q r : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1) (hr : sqNorm r = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p)
    (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q)
    (hri : VoronoiCell centers i r) (hrj : VoronoiCell centers j r) : False := by
  have tie (x : Point) (hxi : VoronoiCell centers i x)
      (hxj : VoronoiCell centers j x) :
      2*dot x (vsub (centers i) (centers j)) =
        sqNorm (centers i)-sqNorm (centers j) := by
    have heq : sqDist x (centers i)=sqDist x (centers j) :=
      le_antisymm (hxi.2 j) (hxj.2 i)
    dsimp [sqDist,sqNorm,dot,vsub] at heq ⊢
    nlinarith
  let d := vsub (centers i) (centers j)
  let a := vsub p q
  let b := vsub p r
  have hda : dot a d=0 := by
    have hp' := tie p hpi hpj
    have hq' := tie q hqi hqj
    dsimp [dot,vsub,a,d] at *
    nlinarith
  have hdb : dot b d=0 := by
    have hp' := tie p hpi hpj
    have hr' := tie r hri hrj
    dsimp [dot,vsub,b,d] at *
    nlinarith
  have hd : d ≠ (0,0) := by
    intro hz
    apply hcenters
    apply Prod.ext
    · have hz1 := congrArg Prod.fst hz
      dsimp [d,vsub] at hz1
      linarith
    · have hz2 := congrArg Prod.snd hz
      dsimp [d,vsub] at hz2
      linarith
  have hcross : cross a b=0 := by
    by_cases hdx : d.1=0
    · have hdy : d.2 ≠ 0 := by
        intro hzero
        apply hd
        apply Prod.ext <;> simp [hdx,hzero]
      have ha : a.2=0 := by
        have hz : a.2*d.2=0 := by
          have := hda
          dsimp [dot] at this
          rw [hdx] at this
          simpa using this
        rcases mul_eq_zero.mp hz with hz | hz
        · exact hz
        · exact (hdy hz).elim
      have hb : b.2=0 := by
        have hz : b.2*d.2=0 := by
          have := hdb
          dsimp [dot] at this
          rw [hdx] at this
          simpa using this
        rcases mul_eq_zero.mp hz with hz | hz
        · exact hz
        · exact (hdy hz).elim
      dsimp [cross]
      simp [ha,hb]
    · have ha := hda
      have hb := hdb
      dsimp [dot] at ha hb
      have h1 := congrArg (fun x : ℝ => x*b.2) ha
      have h2 := congrArg (fun x : ℝ => x*a.2) hb
      have hprod : cross a b*d.1=0 := by
        dsimp [cross]
        nlinarith [h1,h2]
      rcases mul_eq_zero.mp hprod with hz | hz
      · exact hz
      · exact (hdx hz).elim
  have hcross' : cross (vsub q p) (vsub r p)=0 := by
    have heq : cross (vsub q p) (vsub r p)=cross a b := by
      dsimp [a,b,cross,vsub]
      ring
    rw [heq,hcross]
  exact (unit_circle_no_three_collinear hp hq hr hpq hpr hqr) hcross'

private theorem finite_of_no_three_points {α : Type*} (s : Set α)
    (hno3 : ∀ a b c, a ∈ s → b ∈ s → c ∈ s →
      a ≠ b → a ≠ c → b ≠ c → False) : s.Finite := by
  classical
  by_cases hempty : s = ∅
  · simp [hempty]
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  by_cases hsecond : ∃ b, b ∈ s ∧ b ≠ a
  · obtain ⟨b, hb, hba⟩ := hsecond
    have hsubset : s ⊆ ({a} ∪ {b}) := by
      intro c hc
      by_cases hca : c=a
      · exact Or.inl (Set.mem_singleton_iff.mpr hca)
      · by_cases hcb : c=b
        · exact Or.inr (Set.mem_singleton_iff.mpr hcb)
        · exact False.elim (hno3 a b c ha hb hc (Ne.symm hba)
            (Ne.symm hca) (Ne.symm hcb))
    exact (Set.finite_singleton a).union (Set.finite_singleton b) |>.subset hsubset
  · have hsubset : s ⊆ {a} := by
      intro b hb
      by_cases hba : b=a
      · exact Set.mem_singleton_iff.mpr hba
      · exact False.elim (hsecond ⟨b,hb,hba⟩)
    exact (Set.finite_singleton a).subset hsubset

def boundaryPairTiePoints {n : ℕ} (centers : Fin n → Point)
    (i j : Fin n) : Set Point :=
  {p | i ≠ j ∧ sqNorm p=1 ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p}

def boundaryTiePoints {n : ℕ} (centers : Fin n → Point) : Set Point :=
  ⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2

/-- With distinct centers, the set of all pairwise boundary ties is finite;
its points include all multi-cell ties. -/
theorem boundaryTiePoints_finite {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTiePoints centers).Finite := by
  classical
  unfold boundaryTiePoints
  apply Set.finite_iUnion
  intro ij
  let S : Set Point := boundaryPairTiePoints centers ij.1 ij.2
  by_cases hidx : ij.1=ij.2
  · have hS : S=∅ := by
      ext p
      simp [S,boundaryPairTiePoints,hidx]
    simp [S,hS]
  · have hdistinct : centers ij.1 ≠ centers ij.2 := by
      intro heq
      exact hidx (hcenters heq)
    apply finite_of_no_three_points S
    intro p q r hp hq hr hpq hpr hqr
    rcases hp with ⟨_,hpNorm,hpi,hpj⟩
    rcases hq with ⟨_,hqNorm,hqi,hqj⟩
    rcases hr with ⟨_,hrNorm,hri,hrj⟩
    exact boundary_contact_pair_at_most_two centers hdistinct
      hpNorm hqNorm hrNorm hpq hpr hqr hpi hpj hqi hqj hri hrj

/-- Each fixed pair of distinct centers contributes at most two geometric
boundary tie points. -/
theorem boundaryPairTiePoints_ncard_le_two {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers)
    (i j : Fin n) :
    (boundaryPairTiePoints centers i j).ncard ≤ 2 := by
  classical
  by_cases hij : i=j
  · have hEmpty : boundaryPairTiePoints centers i j = ∅ := by
      ext p
      simp [boundaryPairTiePoints,hij]
    simp [hEmpty]
  · have hdistinct : centers i ≠ centers j := by
      intro heq
      exact hij (hcenters heq)
    have hfinite : (boundaryPairTiePoints centers i j).Finite := by
      apply finite_of_no_three_points
      intro p q r hp hq hr hpq hpr hqr
      simp only [boundaryPairTiePoints,Set.mem_ofPred_eq] at hp hq hr
      rcases hp with ⟨_,hpNorm,hpi,hpj⟩
      rcases hq with ⟨_,hqNorm,hqi,hqj⟩
      rcases hr with ⟨_,hrNorm,hri,hrj⟩
      exact boundary_contact_pair_at_most_two centers hdistinct
        hpNorm hqNorm hrNorm hpq hpr hqr hpi hpj hqi hqj hri hrj
    by_contra hnot
    have hlarge : 2 < (boundaryPairTiePoints centers i j).ncard :=
      Nat.lt_of_not_ge hnot
    obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ :=
      (Set.two_lt_ncard hfinite).mp hlarge
    simp only [boundaryPairTiePoints,Set.mem_ofPred_eq] at hp hq hr
    rcases hp with ⟨_,hpNorm,hpi,hpj⟩
    rcases hq with ⟨_,hqNorm,hqi,hqj⟩
    rcases hr with ⟨_,hrNorm,hri,hrj⟩
    exact boundary_contact_pair_at_most_two centers hdistinct
      hpNorm hqNorm hrNorm hpq hpr hqr hpi hpj hqi hqj hri hrj

/-- For an injective set of `n` centers, at most `2 n²` boundary-turn
geometric tie events occur before identifying duplicate pair descriptions. -/
theorem boundaryTiePoints_ncard_le_two_mul_sq {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTiePoints centers).ncard ≤ 2*n^2 := by
  classical
  change (⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2).ncard ≤ 2*n^2
  calc
    _ ≤ ∑ ij : Fin n × Fin n,
        (boundaryPairTiePoints centers ij.1 ij.2).ncard :=
      Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ij : Fin n × Fin n, (2:ℕ) := by
      apply Finset.sum_le_sum
      intro ij _
      exact boundaryPairTiePoints_ncard_le_two centers hcenters ij.1 ij.2
    _ = 2*n^2 := by simp [Fintype.card_prod,Fintype.card_fin]; ring

/-- Away from the finite pairwise-tie set, a boundary point belongs to a
unique Voronoi cell. -/
theorem boundary_cell_unique_off_ties {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {p : Point} (hp : sqNorm p=1)
    (hnot : p ∉ boundaryTiePoints centers) :
    ∃! i, VoronoiCell centers i p := by
  have hunit : inUnitDisk p := by
    apply (unitDisk_iff _).2
    rw [hp]
  obtain ⟨i, hi⟩ := closest_cell_exists centers p hunit
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne
  apply hnot
  change p ∈ ⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2
  simp only [Set.mem_iUnion]
  exact ⟨(i,j),Ne.symm hne,hp,hi,hj⟩

/-- On any lifted boundary-turn interval containing no pairwise contact, its
unique Voronoi owner is constant, including intervals that cross turn 0/1. -/
theorem boundary_owner_constant_on_tie_free_interval {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {a b : ℝ} (hab : a ≤ b)
    (i : Fin n)
    (hnot : ∀ u, u ∈ Set.Icc a b →
      boundaryPoint u ∉ boundaryTiePoints centers)
    (hstart : VoronoiCell centers i (boundaryPoint a)) :
    ∀ u, u ∈ Set.Icc a b → VoronoiCell centers i (boundaryPoint u) := by
  classical
  let A : Set ℝ := Set.Icc a b ∩ boundaryCellParamSet centers i
  let D : Set ℝ := Set.Icc a b ∩
    ⋃ j : Fin n, if j ≠ i then boundaryCellParamSet centers j else ∅
  have hAclosed : IsClosed A := by
    dsimp [A]
    exact isClosed_Icc.inter (boundaryCellParamSet_isClosed centers i)
  have hDclosed : IsClosed D := by
    dsimp [D]
    exact isClosed_Icc.inter
      (isClosed_iUnion_of_finite fun j => by
        split_ifs with hji
        · exact isClosed_empty
        · exact boundaryCellParamSet_isClosed centers j)
  have hcover : Set.Icc a b ⊆ A ∪ D := by
    intro u hu
    have hunit : inUnitDisk (boundaryPoint u) := by
      apply (unitDisk_iff _).2
      rw [boundaryPoint_sqNorm]
    obtain ⟨j,hjCell⟩ := closest_cell_exists centers (boundaryPoint u) hunit
    by_cases hji : j=i
    · left
      subst j
      exact ⟨hu, by simpa [boundaryCellParamSet] using hjCell⟩
    · right
      refine ⟨hu, ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨j, by simpa [hji, boundaryCellParamSet] using hjCell⟩
  have hAne : (Set.Icc a b ∩ A).Nonempty := by
    refine ⟨a, ⟨le_rfl,hab⟩, ?_⟩
    exact ⟨⟨le_rfl,hab⟩, by simpa [boundaryCellParamSet] using hstart⟩
  by_contra htarget
  push Not at htarget
  obtain ⟨u, hu, hnotOwner⟩ := htarget
  have hunit : inUnitDisk (boundaryPoint u) := by
    apply (unitDisk_iff _).2
    rw [boundaryPoint_sqNorm]
  obtain ⟨j,hjCell⟩ := closest_cell_exists centers (boundaryPoint u) hunit
  have hji : j ≠ i := by
    intro heq
    apply hnotOwner
    rw [← heq]
    exact hjCell
  have hDne : (Set.Icc a b ∩ D).Nonempty := by
    refine ⟨u,hu,⟨hu,?_⟩⟩
    simp only [Set.mem_iUnion]
    exact ⟨j,by simpa [hji, boundaryCellParamSet] using hjCell⟩
  obtain ⟨x,hx,hxAD⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Icc (a := a) (b := b)) A D hAclosed hDclosed
      hcover hAne hDne
  rcases hxAD with ⟨hxA,hxD⟩
  change x ∈ Set.Icc a b ∩ boundaryCellParamSet centers i at hxA
  change x ∈ Set.Icc a b ∩
    (⋃ j : Fin n, if j ≠ i then boundaryCellParamSet centers j else ∅) at hxD
  rcases hxD with ⟨_,hxDUnion⟩
  simp only [Set.mem_iUnion] at hxDUnion
  obtain ⟨j,hjSet⟩ := hxDUnion
  have hji' : j ≠ i := by
    by_contra hji'
    simp [hji'] at hjSet
  have hjSet' : x ∈ boundaryCellParamSet centers j := by
    simpa [hji'] using hjSet
  apply hnot x hx
  change boundaryPoint x ∈ ⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2
  simp only [Set.mem_iUnion]
  exact ⟨(i,j),Ne.symm hji',boundaryPoint_sqNorm x,
    by simpa [boundaryCellParamSet] using hxA.2,
    by simpa [boundaryCellParamSet] using hjSet'⟩

/-- On turns in `[0,1]`, the parametrization of the unit circle is one-to-one
except for the identified endpoints 0 and 1. -/
theorem boundaryPoint_eq_turn_period {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (heq : boundaryPoint u = boundaryPoint v) :
    u=v ∨ (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) := by
  have hu' := hu
  have hv' := hv
  let α := 2*Real.pi*u
  let β := 2*Real.pi*v
  have hcomponents :
      Real.cos α=Real.cos β ∧ Real.sin α=Real.sin β := by
    change (Real.cos α,Real.sin α)=(Real.cos β,Real.sin β) at heq
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
  have hcosdiff : Real.cos (α-β)=1 := by
    rw [Real.cos_sub,hcomponents.1,hcomponents.2]
    nlinarith [Real.sin_sq_add_cos_sq β]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff (α-β)).mp hcosdiff
  have hperiod : (k:ℝ)=u-v := by
    dsimp [α,β] at hk
    have hnonzero : 2*Real.pi ≠ 0 := by positivity
    calc
      (k:ℝ) = ((k:ℝ)*(2*Real.pi))/(2*Real.pi) := by field_simp [hnonzero]
      _ = (2*Real.pi*u-2*Real.pi*v)/(2*Real.pi) := by rw [hk]
      _ = u-v := by field_simp [hnonzero]
  have hklo : (-1:ℝ) ≤ (k:ℝ) := by rw [hperiod]; linarith [hu.1,hv.2]
  have hkhi : (k:ℝ) ≤ 1 := by rw [hperiod]; linarith [hu.2,hv.1]
  have hkZ : (-1:ℤ) ≤ k ∧ k ≤ 1 := by
    constructor
    · exact_mod_cast hklo
    · exact_mod_cast hkhi
  have hkCases : k=(-1:ℤ) ∨ k=0 ∨ k=1 := by omega
  rcases hkCases with hk | hk | hk
  · right
    left
    constructor
    · have : u-v = -1 := by rw [← hperiod]; exact_mod_cast hk
      nlinarith [this,hu.1,hv.2]
    · have : u-v = -1 := by rw [← hperiod]; exact_mod_cast hk
      nlinarith [this,hu.1,hv.2]
  · left
    have : u-v=0 := by rw [← hperiod]; exact_mod_cast hk
    linarith
  · right
    right
    constructor
    · have : u-v=1 := by rw [← hperiod]; exact_mod_cast hk
      nlinarith [this,hu.2,hv.1]
    · have : u-v=1 := by rw [← hperiod]; exact_mod_cast hk
      nlinarith [this,hu.2,hv.1]

private theorem boundaryPoint_fiber_no_three (p : Point)
    {u v w : ℝ}
    (huMem : u ∈ {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p})
    (hvMem : v ∈ {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p})
    (hwMem : w ∈ {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p})
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : False := by
  rcases huMem with ⟨hu,hup⟩
  rcases hvMem with ⟨hv,hvp⟩
  rcases hwMem with ⟨hw,hwp⟩
  have huv' := boundaryPoint_eq_turn_period hu hv (hup.trans hvp.symm)
  rcases huv' with heq | huvEnds | huvEnds
  · exact huv heq
  · rcases huvEnds with ⟨hu0,hv1⟩
    have huw' := boundaryPoint_eq_turn_period hu hw (hup.trans hwp.symm)
    rcases huw' with heq | huwEnds | huwEnds
    · exact huw heq
    · exact hvw (by rw [hv1,huwEnds.2])
    · exact (by norm_num : (0:ℝ) ≠ 1) (hu0.symm.trans huwEnds.1)
  · rcases huvEnds with ⟨hu1,hv0⟩
    have huw' := boundaryPoint_eq_turn_period hu hw (hup.trans hwp.symm)
    rcases huw' with heq | huwEnds | huwEnds
    · exact huw heq
    · exact (by norm_num : (1:ℝ) ≠ 0) (hu1.symm.trans huwEnds.1)
    · exact hvw (by rw [hv0,huwEnds.2])

theorem boundaryPoint_fiber_finite (p : Point) :
    {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p}.Finite := by
  apply finite_of_no_three_points
  intro u v w hu hv hw huv huw hvw
  exact @boundaryPoint_fiber_no_three p u v w hu hv hw huv huw hvw

/-- Any fixed boundary point has at most two turn representatives in
`[0,1]`, counting the duplicated endpoint if it is `(1,0)`. -/
theorem boundaryPoint_fiber_ncard_le_two (p : Point) :
    {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p}.ncard ≤ 2 := by
  have hfinite := boundaryPoint_fiber_finite p
  by_contra hnot
  have hlarge : 2 < ({u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p}).ncard :=
    Nat.lt_of_not_ge hnot
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ :=
    (Set.two_lt_ncard hfinite).mp hlarge
  exact boundaryPoint_fiber_no_three p hu hv hw huv huw hvw

def boundaryTieTurns {n : ℕ} (centers : Fin n → Point) : Set ℝ :=
  {u | u ∈ Set.Icc (0 : ℝ) 1 ∧
    boundaryPoint u ∈ boundaryTiePoints centers}

/-- The boundary's tie events form a finite set of turns as well as a finite
set of geometric points. -/
theorem boundaryTieTurns_finite {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTieTurns centers).Finite := by
  have hEq : boundaryTieTurns centers =
      ⋃ p ∈ boundaryTiePoints centers,
        {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p} := by
    ext u
    simp only [boundaryTieTurns, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hu,hp⟩
      exact ⟨boundaryPoint u,hp,hu,rfl⟩
    · rintro ⟨p,hp,hu,hpEq⟩
      exact ⟨hu,hpEq ▸ hp⟩
  rw [hEq]
  exact (boundaryTiePoints_finite centers hcenters).biUnion
    (fun p hp => boundaryPoint_fiber_finite p)

/-- The finite geometric tie set induces at most twice as many `[0,1]` turn
events; the possible factor of two is only the identified endpoints. -/
theorem boundaryTieTurns_ncard_le_twice_tiePoints {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTieTurns centers).ncard ≤
      2*(boundaryTiePoints centers).ncard := by
  classical
  let T := boundaryTiePoints centers
  let F (p : Point) := {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p}
  have hEq : boundaryTieTurns centers = ⋃ p ∈ T, F p := by
    ext u
    simp only [boundaryTieTurns, T, F, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hu,hp⟩
      exact ⟨boundaryPoint u,hp,hu,rfl⟩
    · rintro ⟨p,hp,hu,hpEq⟩
      exact ⟨hu,hpEq ▸ hp⟩
  have hT : T.Finite := boundaryTiePoints_finite centers hcenters
  have hDisjoint : T.Pairwise fun p q => Disjoint (F p) (F q) := by
    intro p hp q hq hpq
    rw [Set.disjoint_left]
    intro u hu hv
    exact hpq (hu.2.symm.trans hv.2)
  have hFibers : ∀ p ∈ T, (F p).Finite := by
    intro p hp
    exact boundaryPoint_fiber_finite p
  have hUnion := hT.ncard_biUnion hFibers hDisjoint
  rw [hEq]
  calc
    _ = ∑ᶠ p ∈ T, (F p).ncard := hUnion
    _ ≤ 2*T.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hT, Set.ncard_eq_toFinset_card _ hT]
      calc
        _ ≤ ∑ p ∈ hT.toFinset, (2:ℕ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact boundaryPoint_fiber_ncard_le_two p
        _ = 2*hT.toFinset.card := by simp [Finset.sum_const]; ring

/-- The finite tie-turn set admits a strictly increasing event list with no
loss of endpoint or tie data. -/
theorem boundaryTieTurns_sorted_events {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    ∃ events : List ℝ,
      events.SortedLT ∧
      (∀ u, u ∈ events ↔ u ∈ boundaryTieTurns centers) ∧
      events.length=(boundaryTieTurns centers).ncard := by
  let T := boundaryTieTurns centers
  have hT : T.Finite := boundaryTieTurns_finite centers hcenters
  let s := hT.toFinset
  let events := s.sort
  refine ⟨events,s.sortedLT_sort,?_,?_⟩
  · intro u
    change u ∈ s.sort ↔ u ∈ T
    simp only [Finset.mem_sort, s, hT.mem_toFinset]
  · calc
      events.length=s.card := by simp [events]
      _ = T.ncard := by
        simpa [s] using (Set.ncard_eq_toFinset_card T hT).symm

/-- Add the duplicated circle endpoints as cuts and sort the resulting finite
event set. Its consecutive entries delimit every tie-free turn interval. -/
theorem boundaryTieTurns_sorted_cuts {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    ∃ cuts : List ℝ,
      cuts.SortedLT ∧
      (∀ u, u ∈ cuts ↔
        u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers) ∧
      cuts.length ≤ (boundaryTieTurns centers).ncard+2 := by
  let T := boundaryTieTurns centers
  have hT : T.Finite := boundaryTieTurns_finite centers hcenters
  let s := hT.toFinset
  let c := insert (0:ℝ) (insert 1 s)
  let cuts := c.sort
  have hsCard : s.card=T.ncard := by
    dsimp [s]
    exact (Set.ncard_eq_toFinset_card T hT).symm
  refine ⟨cuts,c.sortedLT_sort,?_,?_⟩
  · intro u
    simp only [cuts,Finset.mem_sort,c,Finset.mem_insert, s,hT.mem_toFinset]
    tauto
  · calc
      cuts.length=c.card := by simp [cuts]
      _ ≤ s.card+2 := by
        have h1 := Finset.card_insert_le (1:ℝ) s
        have h0 := Finset.card_insert_le (0:ℝ) (insert 1 s)
        change (insert 0 (insert 1 s)).card ≤ s.card+2
        calc
          _ ≤ (insert 1 s).card+1 := h0
          _ ≤ (s.card+1)+1 := Nat.add_le_add_right h1 1
          _ = s.card+2 := by omega
      _ = T.ncard+2 := by rw [hsCard]

/-- Between consecutive sorted tie/end cuts, a single Voronoi cell owns the
whole open turn gap. Ties at the cut points themselves remain unrestricted. -/
theorem boundary_cut_gap_owner_constant {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    {a b : ℝ} (ha : a ∈ cuts) (hb : b ∈ cuts) (hab : a < b)
    (hgap : ∀ x, x ∈ cuts → x ≤ a ∨ b ≤ x) :
    ∃ i, ∀ u, u ∈ Set.Ioo a b →
      VoronoiCell centers i (boundaryPoint u) := by
  have habounds : a ∈ Set.Icc (0 : ℝ) 1 := by
    rcases (hcuts a).mp ha with ha0 | ha1 | hat
    · simp [ha0]
    · simp [ha1]
    · change a ∈ Set.Icc (0 : ℝ) 1 ∧ _ at hat
      exact hat.1
  have hbbounds : b ∈ Set.Icc (0 : ℝ) 1 := by
    rcases (hcuts b).mp hb with hb0 | hb1 | hbt
    · simp [hb0]
    · simp [hb1]
    · change b ∈ Set.Icc (0 : ℝ) 1 ∧ _ at hbt
      exact hbt.1
  have hnot (x : ℝ) (hx : x ∈ Set.Ioo a b) :
      boundaryPoint x ∉ boundaryTiePoints centers := by
    intro htie
    have hturn : x ∈ boundaryTieTurns centers :=
      ⟨⟨le_trans habounds.1 hx.1.le,
        le_trans hx.2.le hbbounds.2⟩,htie⟩
    have hcut : x ∈ cuts := (hcuts x).2 (Or.inr (Or.inr hturn))
    rcases hgap x hcut with hleft | hright <;> linarith [hx.1,hx.2]
  let mid : ℝ := (a+b)/2
  have hmid : mid ∈ Set.Ioo a b := by
    constructor <;> dsimp [mid] <;> linarith
  obtain ⟨i,hmidCell,hmidUnique⟩ :=
    boundary_cell_unique_off_ties centers (boundaryPoint_sqNorm mid)
      (hnot mid hmid)
  refine ⟨i,?_⟩
  intro u hu
  by_cases hum : u ≤ mid
  · have hunit : inUnitDisk (boundaryPoint u) := by
      apply (unitDisk_iff _).2
      rw [boundaryPoint_sqNorm]
    obtain ⟨j,hj⟩ := closest_cell_exists centers (boundaryPoint u) hunit
    have hno : ∀ x, x ∈ Set.Icc u mid →
        boundaryPoint x ∉ boundaryTiePoints centers := by
      intro x hx
      apply hnot
      exact ⟨lt_of_lt_of_le hu.1 hx.1,lt_of_le_of_lt hx.2 hmid.2⟩
    have hconstant := boundary_owner_constant_on_tie_free_interval
      centers hum j hno hj
    have hjmid := hconstant mid ⟨hum,le_rfl⟩
    have hji : j=i := hmidUnique j hjmid
    simpa [hji] using hj
  · have hmu : mid ≤ u := le_of_not_ge hum
    have hno : ∀ x, x ∈ Set.Icc mid u →
        boundaryPoint x ∉ boundaryTiePoints centers := by
      intro x hx
      apply hnot
      exact ⟨lt_of_lt_of_le hmid.1 hx.1,lt_of_le_of_lt hx.2 hu.2⟩
    exact (boundary_owner_constant_on_tie_free_interval centers hmu i
      hno hmidCell) u ⟨hmu,le_rfl⟩

/-- Every boundary turn is either a cut event or lies in an open gap between
two consecutive cuts; there the owner is unique and constant. -/
theorem boundary_turn_is_cut_or_constant_owner_gap {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ∈ cuts ∨ ∃ a b i,
      a ∈ cuts ∧ b ∈ cuts ∧ u∉cuts ∧ a<u ∧ u<b ∧
      (∀ x, x∈cuts → x≤a ∨ b≤x) ∧
      (∀ v, v ∈ Set.Ioo a b →
        VoronoiCell centers i (boundaryPoint v)) := by
  rcases hu with ⟨huLower,huUpper⟩
  by_cases hcut : u∈cuts
  · exact Or.inl hcut
  · have hu0 : 0<u := by
      by_contra hnot
      have huEq : u=0 := by linarith
      apply hcut
      exact (hcuts u).2 (Or.inl huEq)
    have hu1 : u<1 := by
      by_contra hnot
      have huEq : u=1 := by linarith
      apply hcut
      exact (hcuts u).2 (Or.inr (Or.inl huEq))
    have hzero : (0:ℝ)∈cuts := (hcuts 0).2 (Or.inl rfl)
    have hone : (1:ℝ)∈cuts := (hcuts 1).2 (Or.inr (Or.inl rfl))
    let S : Finset ℝ := cuts.toFinset
    let below := S.filter (fun x => x<u)
    let above := S.filter (fun x => u<x)
    have hzeroS : (0:ℝ)∈S := by simpa [S] using hzero
    have honeS : (1:ℝ)∈S := by simpa [S] using hone
    have hbelow : below.Nonempty := by
      refine ⟨0,Finset.mem_filter.mpr ⟨hzeroS,?_⟩⟩
      exact hu0
    have habove : above.Nonempty := by
      refine ⟨1,Finset.mem_filter.mpr ⟨honeS,?_⟩⟩
      exact hu1
    let a : ℝ := below.max' hbelow
    let b : ℝ := above.min' habove
    have haBelow : a∈below := by dsimp [a]; exact Finset.max'_mem _ _
    have haCut : a∈cuts := by
      have hmem := (Finset.mem_filter.mp haBelow).1
      simpa [S] using hmem
    have hau : a<u := (Finset.mem_filter.mp haBelow).2
    have hbAbove : b∈above := by dsimp [b]; exact Finset.min'_mem _ _
    have hbCut : b∈cuts := by
      have hmem := (Finset.mem_filter.mp hbAbove).1
      simpa [S] using hmem
    have hub : u<b := (Finset.mem_filter.mp hbAbove).2
    have hab : a<b := hau.trans hub
    have hgap : ∀ x, x∈cuts → x≤a ∨ b≤x := by
      intro x hx
      by_cases hxu : x<u
      · left
        have hxBelow : x∈below := Finset.mem_filter.mpr
          ⟨by simpa [S] using hx,hxu⟩
        exact Finset.le_max' _ _ hxBelow
      · have hux : u≤x := le_of_not_gt hxu
        have hne : u≠x := by
          intro heq
          apply hcut
          rw [heq]
          exact hx
        have hux' : u<x := lt_of_le_of_ne hux hne
        right
        have hxAbove : x∈above := Finset.mem_filter.mpr
          ⟨by simpa [S] using hx,hux'⟩
        exact Finset.min'_le _ _ hxAbove
    obtain ⟨i,hiOwner⟩ :=
      boundary_cut_gap_owner_constant centers cuts hcuts haCut hbCut hab hgap
    exact Or.inr ⟨a,b,i,haCut,hbCut,hcut,hau,hub,hgap,hiOwner⟩

/-- A short lifted arc has a nonempty open subarc in one canonical turn. -/
theorem exists_canonical_open_turn_subinterval {a b c : ℝ}
    (hab : a < b) (hspan : b - a < c) (hc1 : c < 1)
    (ha : -c ≤ a) (hb : b ≤ 1 + c) :
    ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧
      ∀ u, u ∈ Set.Ioo x y →
        ∃ v, v ∈ Set.Icc a b ∧ (v = u ∨ v = u + 1 ∨ v + 1 = u) := by
  by_cases ha0 : 0 ≤ a
  · by_cases hb1 : b ≤ 1
    · refine ⟨a, b, ha0, hab, hb1, ?_⟩
      intro u hu
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩, Or.inl rfl⟩
    · have hbGt : 1 < b := lt_of_not_ge hb1
      by_cases ha1 : 1 ≤ a
      · let x := a - 1
        let y := b - 1
        have hx : 0 ≤ x := by dsimp [x]; linarith
        have hxy : x < y := by dsimp [x, y]; linarith
        have hy : y ≤ 1 := by
          dsimp [y]
          linarith [hb, hc1]
        refine ⟨x, y, hx, hxy, hy, ?_⟩
        intro u hu
        refine ⟨u + 1, ?_, Or.inr (Or.inl rfl)⟩
        rcases hu with ⟨hulo, huhi⟩
        constructor <;> dsimp [x, y] at hulo huhi <;> linarith
      · have haLt : a < 1 := lt_of_not_ge ha1
        refine ⟨a, 1, ha0, haLt, by norm_num, ?_⟩
        intro u hu
        refine ⟨u, ?_, Or.inl rfl⟩
        exact ⟨hu.1.le, by linarith [hu.2, hbGt]⟩
  · have haNeg : a < 0 := lt_of_not_ge ha0
    by_cases hb0 : b ≤ 0
    · let x := a + 1
      let y := b + 1
      have hx : 0 ≤ x := by dsimp [x]; linarith [ha, hc1]
      have hxy : x < y := by dsimp [x, y]; linarith
      have hy : y ≤ 1 := by dsimp [y]; linarith
      refine ⟨x, y, hx, hxy, hy, ?_⟩
      intro u hu
      refine ⟨u - 1, ?_, Or.inr (Or.inr ?_)⟩
      · rcases hu with ⟨hulo, huhi⟩
        constructor <;> dsimp [x, y] at hulo huhi <;> linarith
      · ring
    · have hbPos : 0 < b := lt_of_not_ge hb0
      have hbLt : b < 1 := by linarith [hspan, haNeg, hc1]
      refine ⟨0, b, by norm_num, hbPos, hbLt.le, ?_⟩
      intro u hu
      refine ⟨u, ?_, Or.inl rfl⟩
      exact ⟨le_trans haNeg.le hu.1.le, hu.2.le⟩

theorem sorted_cut_pair_is_consecutive {cuts : List ℝ}
    (hsorted : cuts.SortedLT) {a b : ℝ}
    (ha : a∈cuts) (hb : b∈cuts) (hab : a<b)
    (hgap : ∀ x, x∈cuts → x≤a ∨ b≤x) :
    ∃ (k : ℕ) (hk : k+1<cuts.length),
      cuts.get ⟨k,by omega⟩=a ∧ cuts.get ⟨k+1,hk⟩=b := by
  classical
  obtain ⟨ia,hia⟩ :=
    (List.exists_mem_iff_get (p := fun x : ℝ => x=a)).mp ⟨a,ha,rfl⟩
  obtain ⟨ib,hib⟩ :=
    (List.exists_mem_iff_get (p := fun x : ℝ => x=b)).mp ⟨b,hb,rfl⟩
  have hindex : ia < ib := by
    by_cases heq : ia = ib
    · have habEq : a=b := by
        calc
          a = cuts.get ia := hia.symm
          _ = cuts.get ib := by rw [heq]
          _ = b := hib
      linarith
    · by_cases hlt : ia < ib
      · exact hlt
      · have hgt : ib < ia := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hlt' := hsorted.strictMono_get hgt
        rw [hib,hia] at hlt'
        linarith
  have hindexVal : ia.val < ib.val := Fin.lt_def.mp hindex
  have hnext : ib.val = ia.val+1 := by
    by_contra hnotNext
    have hmidIndex : ia.val+1 < ib.val := by omega
    let imid : Fin cuts.length := ⟨ia.val+1,by omega⟩
    have hiaMid : ia < imid := Fin.lt_def.mpr (by simp [imid])
    have hmidIb : imid < ib := Fin.lt_def.mpr (by simp [imid]; omega)
    have hiaMidVal := hsorted.strictMono_get hiaMid
    have hmidIbVal := hsorted.strictMono_get hmidIb
    let x := cuts.get imid
    have hxMem : x∈cuts := by
      obtain ⟨x',hx',hxeq⟩ :=
        (List.exists_mem_iff_get (p := fun y : ℝ => y=x)).2 ⟨imid,rfl⟩
      exact hxeq ▸ hx'
    have hxa : a<x := by
      rw [← hia]
      simpa [x] using hiaMidVal
    have hxb : x<b := by
      rw [← hib]
      simpa [x] using hmidIbVal
    rcases hgap x hxMem with hleft | hright
    · linarith
    · linarith
  have hk : ia.val+1<cuts.length := by omega
  have hidx : (⟨ia.val+1,hk⟩ : Fin cuts.length)=ib := Fin.ext hnext.symm
  refine ⟨ia.val,by omega,?_ ,?_⟩
  · simpa [hia]
  · simpa [hidx] using hib

/-- No list member lies strictly between consecutive entries of a strictly
sorted cut list. -/
private theorem sorted_cut_pair_members_outside {cuts : List ℝ}
    (hsorted : cuts.SortedLT) (k : ℕ) (hk : k+1<cuts.length)
    {x : ℝ} (hx : x∈cuts) :
    x≤cuts.get ⟨k,by omega⟩ ∨ cuts.get ⟨k+1,hk⟩≤x := by
  let i₀ : Fin cuts.length := ⟨k,by omega⟩
  let i₁ : Fin cuts.length := ⟨k+1,hk⟩
  obtain ⟨j,hjx⟩ :=
    (List.exists_mem_iff_get (p := fun y : ℝ => y=x)).mp ⟨x,hx,rfl⟩
  by_cases hjle : j.val≤k
  · by_cases heq : j=i₀
    · left
      calc
        x=cuts.get j := hjx.symm
        _=cuts.get i₀ := by rw [heq]
        _≤cuts.get i₀ := le_rfl
    · have hval : j.val<k := by
        by_contra hnotlt
        have hEqVal : j.val=k := by omega
        apply heq
        apply Fin.ext
        simpa [i₀] using hEqVal
      have hjv : cuts.get j<cuts.get i₀ := by
        have hval := hsorted.getElem_lt_getElem_of_lt
          (i:=j.val) (j:=k) (hi:=j.isLt) (hj:=by omega) hval
        simpa [i₀] using hval
      left
      exact le_of_lt (by
        calc
          x=cuts.get j := hjx.symm
          _<cuts.get i₀ := hjv)
  · have hafter : k+1≤j.val := by omega
    by_cases heq : i₁=j
    · right
      calc
        cuts.get i₁=cuts.get j := by rw [heq]
        _=x := hjx
        _≤x := le_rfl
    · have hval : k+1<j.val := by
        by_contra hnotlt
        have hEqVal : k+1=j.val := by omega
        have hEq : i₁=j := by
          apply Fin.ext
          simpa [i₁] using hEqVal
        exact (heq hEq).elim
      have hjv : cuts.get i₁<cuts.get j := by
        have hval := hsorted.getElem_lt_getElem_of_lt
          (i:=k+1) (j:=j.val) (hi:=by omega) (hj:=j.isLt) hval
        simpa [i₁] using hval
      right
      exact le_of_lt (by
        calc
          cuts.get i₁<cuts.get j := hjv
          _=x := hjx)

/-- Consecutive entries of a sorted tie-cut list delimit tie-free open gaps,
and each such gap has a constant Voronoi owner. -/
theorem boundary_sorted_cut_gap_owner {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    (k : ℕ) (hk : k+1 < cuts.length) :
    ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
        (cuts.get ⟨k+1,hk⟩) →
      VoronoiCell centers i (boundaryPoint u) := by
  let i₀ : Fin cuts.length := ⟨k,by omega⟩
  let i₁ : Fin cuts.length := ⟨k+1,hk⟩
  let a : ℝ := cuts.get i₀
  let b : ℝ := cuts.get i₁
  have hi01 : i₀ < i₁ := by
    apply Fin.lt_def.mpr
    simp [i₀,i₁]
  have hab : a<b := by
    dsimp [a,b]
    exact hsorted.strictMono_get hi01
  have ha : a∈cuts := by
    have hmem : ∃ x ∈ cuts, x=a :=
      (List.exists_mem_iff_get (p := fun x : ℝ => x=a)).2 ⟨i₀,rfl⟩
    obtain ⟨x,hx,hxa⟩ := hmem
    exact hxa ▸ hx
  have hb : b∈cuts := by
    have hmem : ∃ x ∈ cuts, x=b :=
      (List.exists_mem_iff_get (p := fun x : ℝ => x=b)).2 ⟨i₁,rfl⟩
    obtain ⟨x,hx,hxb⟩ := hmem
    exact hxb ▸ hx
  have hgap : ∀ x, x∈cuts → x≤a ∨ b≤x := by
    intro x hx
    obtain ⟨j,hjx⟩ :=
      (List.exists_mem_iff_get (p := fun y : ℝ => y=x)).mp ⟨x,hx,rfl⟩
    by_cases hjle : j.val≤k
    · by_cases heq : j=i₀
      · left
        calc
          x = cuts.get j := hjx.symm
          _ = a := by simp [a,heq]
          _ ≤ a := le_rfl
      · have hval : j.val < k := by
          by_contra hnotlt
          have hEqVal : j.val=k := by omega
          apply heq
          apply Fin.ext
          simpa [i₀] using hEqVal
        have hjv : cuts.get j < cuts.get i₀ := by
          have hval := hsorted.getElem_lt_getElem_of_lt
            (i := j.val) (j := k) (hi := j.isLt) (hj := by omega) hval
          simpa [i₀] using hval
        have hxlt : x<a := by
          calc
            x = cuts.get j := hjx.symm
            _ < cuts.get i₀ := hjv
            _ = a := rfl
        exact Or.inl hxlt.le
    · have hafter : k+1≤j.val := by omega
      by_cases heq : i₁=j
      · right
        calc
          b = cuts.get j := by simp [b,heq]
          _ = x := hjx
          _ ≤ x := le_rfl
      · have hval : k+1 < j.val := by
          by_contra hnotlt
          have hEqVal : k+1=j.val := by omega
          apply heq
          apply Fin.ext
          simpa [i₁] using hEqVal
        have hjv : cuts.get i₁ < cuts.get j := by
          have hval := hsorted.getElem_lt_getElem_of_lt
            (i := k+1) (j := j.val) (hi := by omega) (hj := j.isLt) hval
          simpa [i₁] using hval
        have hxb : b<x := by
          calc
            b = cuts.get i₁ := rfl
            _ < cuts.get j := hjv
            _ = x := hjx
        exact Or.inr hxb.le
  simpa [a,b,i₀,i₁] using
    boundary_cut_gap_owner_constant centers cuts hcuts ha hb hab hgap

/-- A nonempty open gap between consecutive cuts has only one Voronoi owner.
The midpoint is not a cut, so it is not a multi-cell boundary tie. -/
theorem boundary_sorted_cut_gap_owner_unique {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u∈cuts ↔
      u=0 ∨ u=1 ∨ u∈boundaryTieTurns centers)
    (k : ℕ) (hk : k+1<cuts.length) {i j : Fin n}
    (hi : ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
        (cuts.get ⟨k+1,hk⟩) → VoronoiCell centers i (boundaryPoint u))
    (hj : ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
        (cuts.get ⟨k+1,hk⟩) → VoronoiCell centers j (boundaryPoint u)) :
    i=j := by
  let a := cuts.get ⟨k,by omega⟩
  let b := cuts.get ⟨k+1,hk⟩
  have hab : a<b := by
    dsimp [a,b]
    exact hsorted.strictMono_get (by
      apply Fin.lt_def.mpr
      simp)
  let u := (a+b)/2
  have hu : u∈Set.Ioo a b := by
    constructor <;> dsimp [u] <;> linarith
  have haMem : a∈cuts := by
    obtain ⟨x,hx,hxa⟩ := (List.exists_mem_iff_get
      (p := fun x : ℝ => x=a)).2 ⟨⟨k,by omega⟩,rfl⟩
    exact hxa ▸ hx
  have hbMem : b∈cuts := by
    obtain ⟨x,hx,hxb⟩ := (List.exists_mem_iff_get
      (p := fun x : ℝ => x=b)).2 ⟨⟨k+1,hk⟩,rfl⟩
    exact hxb ▸ hx
  have cutBounds (x : ℝ) (hx : x∈cuts) : x∈Set.Icc (0:ℝ) 1 := by
    rcases (hcuts x).mp hx with hx0|hx1|hxtie
    · rw [hx0]
      norm_num
    · rw [hx1]
      norm_num
    · simpa [boundaryTieTurns] using hxtie.1
  have huBounds : u∈Set.Icc (0:ℝ) 1 := by
    have haB := cutBounds a haMem
    have hbB := cutBounds b hbMem
    rcases haB with ⟨ha0,ha1⟩
    rcases hbB with ⟨hb0,hb1⟩
    constructor
    · dsimp [u]
      linarith
    · dsimp [u]
      linarith
  have huNotCut : u∉cuts := by
    intro huMem
    rcases sorted_cut_pair_members_outside hsorted k hk huMem with hleft|hright
    · have hleft' : u≤a := by simpa [a] using hleft
      linarith [hu.1]
    · have hright' : b≤u := by simpa [b] using hright
      linarith [hu.2]
  have huNotTie : boundaryPoint u∉boundaryTiePoints centers := by
    intro htie
    have hturn : u∈boundaryTieTurns centers := ⟨huBounds,htie⟩
    exact huNotCut ((hcuts u).2 (Or.inr (Or.inr hturn)))
  obtain ⟨owner,howner,hunique⟩ := boundary_cell_unique_off_ties centers
    (boundaryPoint_sqNorm u) huNotTie
  have hi' := hi u hu
  have hj' := hj u hu
  exact (hunique i hi').trans (hunique j hj').symm

/-- A cell owning the open gap also owns both cut endpoints, by closedness of
its Voronoi contact set. -/
theorem boundary_gap_owner_touches_endpoints {n : ℕ}
    (centers : Fin n → Point) {a b : ℝ} (hab : a<b) (i : Fin n)
    (howner : ∀ u, u ∈ Set.Ioo a b →
      VoronoiCell centers i (boundaryPoint u)) :
    VoronoiCell centers i (boundaryPoint a) ∧
    VoronoiCell centers i (boundaryPoint b) := by
  have hsubset : Set.Ioo a b ⊆ boundaryCellParamSet centers i := by
    intro u hu
    simpa [boundaryCellParamSet] using howner u hu
  have hclosed : IsClosed (boundaryCellParamSet centers i) :=
    boundaryCellParamSet_isClosed centers i
  have hclosure : closure (Set.Ioo a b) ⊆
      boundaryCellParamSet centers i := closure_minimal hsubset hclosed
  have hIcc : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
    rw [← closure_Ioo (ne_of_lt hab)]
  have ha : a ∈ Set.Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Set.Icc a b := ⟨hab.le,le_rfl⟩
  constructor
  · simpa [boundaryCellParamSet] using hclosure (hIcc ha)
  · simpa [boundaryCellParamSet] using hclosure (hIcc hb)

/-- Each indexed open sector's owner participates in the Voronoi contact at
both endpoints of that sector. -/
theorem boundary_sorted_cut_gap_touches_endpoints {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    (k : ℕ) (hk : k+1<cuts.length) :
    ∃ i, VoronoiCell centers i (boundaryPoint (cuts.get ⟨k,by omega⟩)) ∧
      VoronoiCell centers i (boundaryPoint (cuts.get ⟨k+1,hk⟩)) := by
  obtain ⟨i,howner⟩ := boundary_sorted_cut_gap_owner
    centers cuts hsorted hcuts k hk
  have hab : cuts.get ⟨k,by omega⟩ < cuts.get ⟨k+1,hk⟩ := by
    have hval := hsorted.getElem_lt_getElem_of_lt
      (i:=k) (j:=k+1) (hi:=by omega) (hj:=hk) (by omega)
    simpa using hval
  have hiEnds := boundary_gap_owner_touches_endpoints centers hab i howner
  exact ⟨i, hiEnds.1, hiEnds.2⟩

theorem boundaryTiePoints_of_two_cells {n : ℕ}
    (centers : Fin n → Point) {i j : Fin n} (hij : i≠j)
    {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    p ∈ boundaryTiePoints centers := by
  change p ∈ ⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2
  simp only [Set.mem_iUnion,boundaryPairTiePoints,Set.mem_ofPred_eq]
  exact ⟨(i,j),hij,hp,hi,hj⟩

theorem boundaryTiePoints_unit {n : ℕ} {centers : Fin n → Point} {p : Point}
    (hp : p ∈ boundaryTiePoints centers) : sqNorm p = 1 := by
  change p ∈ ⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2 at hp
  obtain ⟨ij, hij⟩ := Set.mem_iUnion.mp hp
  have hdata : ij.1 ≠ ij.2 ∧ sqNorm p = 1 ∧
      VoronoiCell centers ij.1 p ∧ VoronoiCell centers ij.2 p := by
    simpa [boundaryPairTiePoints] using hij
  exact hdata.2.1

/-- Under the generic-position condition excluding boundary circumcenters, each
boundary tie has exactly two owners. -/
theorem boundary_tie_has_exactly_two_owners {n : ℕ}
    (centers : Fin n → Point)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} (hp : p ∈ boundaryTiePoints centers) :
    ∃ i j, i ≠ j ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p ∧
      ∀ k, VoronoiCell centers k p → k = i ∨ k = j := by
  classical
  change p ∈ ⋃ ij : Fin n × Fin n,
    boundaryPairTiePoints centers ij.1 ij.2 at hp
  obtain ⟨ij, hijmem⟩ := Set.mem_iUnion.mp hp
  have hdata : ij.1 ≠ ij.2 ∧ sqNorm p = 1 ∧
      VoronoiCell centers ij.1 p ∧ VoronoiCell centers ij.2 p := by
    simpa [boundaryPairTiePoints] using hijmem
  rcases hdata with ⟨hij, hpunit, hi, hj⟩
  refine ⟨ij.1, ij.2, hij, hi, hj, ?_⟩
  intro k hk
  by_cases hki : k = ij.1
  · exact Or.inl hki
  by_cases hkj : k = ij.2
  · exact Or.inr hkj
  have hik : ij.1 ≠ k := by
    intro heq
    exact hki heq.symm
  have hjk : ij.2 ≠ k := by
    intro heq
    exact hkj heq.symm
  have hdij : sqDist p (centers ij.1) = sqDist p (centers ij.2) :=
    le_antisymm (hi.2 ij.2) (hj.2 ij.1)
  have hdik : sqDist p (centers ij.1) = sqDist p (centers k) :=
    le_antisymm (hi.2 k) (hk.2 ij.1)
  exact (hnoBoundary ij.1 ij.2 k hij hjk hik ⟨p, hpunit, hdij, hdik⟩).elim

/-- Adjacent gap owners either agree or meet in a boundary tie at their
shared cut point; ties involving further cells remain present in the set. -/
theorem boundary_sorted_cut_owner_transition {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    (k : ℕ) (hk : k+2<cuts.length) :
    ∃ i j,
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k,by omega⟩)
          (cuts.get ⟨k+1,by omega⟩) →
        VoronoiCell centers i (boundaryPoint u)) ∧
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k+1,by omega⟩)
          (cuts.get ⟨k+2,by omega⟩) →
        VoronoiCell centers j (boundaryPoint u)) ∧
      (i=j ∨ boundaryPoint (cuts.get ⟨k+1,by omega⟩) ∈
        boundaryTiePoints centers) := by
  have hkLeft : k+1<cuts.length := by omega
  have hkRight : (k+1)+1<cuts.length := by omega
  obtain ⟨i,hiGap⟩ := boundary_sorted_cut_gap_owner
    centers cuts hsorted hcuts k hkLeft
  obtain ⟨j,hjGap⟩ := boundary_sorted_cut_gap_owner
    centers cuts hsorted hcuts (k+1) hkRight
  have habLeft : cuts.get ⟨k,by omega⟩ < cuts.get ⟨k+1,hkLeft⟩ := by
    have hval := hsorted.getElem_lt_getElem_of_lt
      (i:=k) (j:=k+1) (hi:=by omega) (hj:=hkLeft) (by omega)
    simpa using hval
  have habRight : cuts.get ⟨k+1,hkLeft⟩ < cuts.get ⟨k+2,hk⟩ := by
    have hval := hsorted.getElem_lt_getElem_of_lt
      (i:=k+1) (j:=k+2) (hi:=hkLeft) (hj:=hk) (by omega)
    simpa using hval
  have hiEnds := boundary_gap_owner_touches_endpoints centers habLeft i hiGap
  have hjEnds := boundary_gap_owner_touches_endpoints centers habRight j hjGap
  have hiAtCut := hiEnds.2
  have hjAtCut := hjEnds.1
  have hchange : i=j ∨ boundaryPoint (cuts.get ⟨k+1,by omega⟩) ∈
      boundaryTiePoints centers := by
    by_cases heq : i=j
    · exact Or.inl heq
    · exact Or.inr (boundaryTiePoints_of_two_cells centers heq
        (boundaryPoint_sqNorm _) hiAtCut hjAtCut)
  exact ⟨i,j,hiGap,hjGap,hchange⟩

noncomputable def boundaryDistanceDifference {n : ℕ} (centers : Fin n → Point)
    (i j : Fin n) (u : ℝ) : ℝ :=
  sqDist (boundaryPoint u) (centers i) -
    sqDist (boundaryPoint u) (centers j)

theorem hasDerivAt_boundaryDistanceDifference {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) :
    HasDerivAt (boundaryDistanceDifference centers i j)
      (-4*Real.pi*cross (vsub (centers j) (centers i)) (boundaryPoint u)) u := by
  let a := centers i
  let b := centers j
  let θ : ℝ → ℝ := fun t => 2*Real.pi*t
  let c₀ : ℝ := sqNorm a-sqNorm b
  let c₁ : ℝ := -2*a.1+2*b.1
  let c₂ : ℝ := -2*a.2+2*b.2
  have hθ : HasDerivAt θ (2*Real.pi) u := by
    simpa [θ, mul_comm] using (hasDerivAt_id u).const_mul (2*Real.pi)
  have hcos₀ : HasDerivAt (fun t => Real.cos (θ t))
      (-(2*Real.pi)*Real.sin (θ u)) u := by
    simpa [θ, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_cos (θ u)).comp u hθ
  have hsin₀ : HasDerivAt (fun t => Real.sin (θ t))
      ((2*Real.pi)*Real.cos (θ u)) u := by
    simpa [θ, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sin (θ u)).comp u hθ
  have hmain : HasDerivAt
      (fun t => c₀+(c₁*Real.cos (θ t)+c₂*Real.sin (θ t)))
      (c₁*(-(2*Real.pi)*Real.sin (θ u))+
        c₂*((2*Real.pi)*Real.cos (θ u))) u := by
    simpa using ((hcos₀.const_mul c₁).add (hsin₀.const_mul c₂)).const_add c₀
  have heq : boundaryDistanceDifference centers i j =
      (fun t => c₀+(c₁*Real.cos (θ t)+c₂*Real.sin (θ t))) := by
    funext t
    simp [boundaryDistanceDifference, sqDist_eq, boundaryPoint, a, b,
      θ, c₀, c₁, c₂, dot, sqNorm]
    ring
  rw [heq]
  convert hmain using 1
  simp [a, b, c₁, c₂, θ, boundaryPoint, cross, vsub]
  ring

theorem exists_strict_side_of_boundary_tie {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) (hijIndex : i ≠ j)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ k, inUnitDisk (centers k))
    (ε : ℝ) (hε : 0 < ε)
    (htie : boundaryDistanceDifference centers i j u = 0)
    (P : ℝ → Prop) (hP : ∀ᶠ t in nhds u, P t) :
    ∃ v, |v-u| < ε ∧
      boundaryDistanceDifference centers i j v < 0 ∧ P v := by
  have hcentersNe : centers i ≠ centers j := by
    intro heq
    exact hijIndex (hcenters heq)
  have hdist : sqDist (boundaryPoint u) (centers i) =
      sqDist (boundaryPoint u) (centers j) := by
    exact sub_eq_zero.mp (by simpa [boundaryDistanceDifference] using htie)
  have hcross : cross (vsub (centers j) (centers i)) (boundaryPoint u) ≠ 0 := by
    intro hzero
    exact no_bisector_tangent_to_unit_boundary
      (hdisks i) (hdisks j) hcentersNe (by rw [boundaryPoint_sqNorm]) hzero hdist
  have hderiv := hasDerivAt_boundaryDistanceDifference centers i j u
  have hderivNe : deriv (boundaryDistanceDifference centers i j) u ≠ 0 := by
    rw [hderiv.deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)) hcross
  by_cases hpos : 0 < deriv (boundaryDistanceDifference centers i j) u
  · have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos htie
    have hclose : ∀ᶠ t in nhdsWithin u (Set.Iio u),
        u-ε < t := by
      have hmem : ∀ᶠ t in nhds u, u-ε < t := by
        filter_upwards [Ioi_mem_nhds (a := u-ε)
          (b := u) (by linarith)] with t ht
        exact ht
      exact hmem.filter_mono nhdsWithin_le_nhds
    have hlocal : ∀ᶠ t in nhdsWithin u (Set.Iio u),
        SignType.sign (boundaryDistanceDifference centers i j t) = SignType.sign (t-u) ∧
          u-ε < t ∧ t < u ∧ P t := by
      filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, hclose,
        self_mem_nhdsWithin, hP.filter_mono nhdsWithin_le_nhds] with t h₁ h₂ h₃ h₄
      exact ⟨h₁,h₂,h₃,h₄⟩
    have : Filter.NeBot (nhdsWithin u (Set.Iio u)) := inferInstance
    obtain ⟨v,hv⟩ := hlocal.exists
    have hvNeg : boundaryDistanceDifference centers i j v < 0 := by
      apply sign_eq_neg_one_iff.mp
      rw [hv.1]
      exact sign_eq_neg_one_iff.mpr (sub_neg.mpr hv.2.2.1)
    have hvDist : |v-u| < ε := by
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2.2.1.le)]
      linarith [hv.2.1]
    exact ⟨v,hvDist,hvNeg,hv.2.2.2⟩

  · have hneg : deriv (boundaryDistanceDifference centers i j) u < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hderivNe
    have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hneg htie
    have hclose : ∀ᶠ t in nhdsWithin u (Set.Ioi u),
        t < u+ε := by
      have hmem : ∀ᶠ t in nhds u, t < u+ε := by
        filter_upwards [Iio_mem_nhds (a := u+ε)
          (b := u) (by linarith)] with t ht
        exact ht
      exact hmem.filter_mono nhdsWithin_le_nhds
    have hlocal : ∀ᶠ t in nhdsWithin u (Set.Ioi u),
        SignType.sign (boundaryDistanceDifference centers i j t) = SignType.sign (u-t) ∧
          t < u+ε ∧ u < t ∧ P t := by
      filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, hclose,
        self_mem_nhdsWithin, hP.filter_mono nhdsWithin_le_nhds] with t h₁ h₂ h₃ h₄
      exact ⟨h₁,h₂,h₃,h₄⟩
    have : Filter.NeBot (nhdsWithin u (Set.Ioi u)) := inferInstance
    obtain ⟨v,hv⟩ := hlocal.exists
    have hvNeg : boundaryDistanceDifference centers i j v < 0 := by
      apply sign_eq_neg_one_iff.mp
      rw [hv.1]
      exact sign_eq_neg_one_iff.mpr (sub_neg.mpr hv.2.2.1)
    have hvDist : |v-u| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hv.2.2.1.le)]
      linarith [hv.2.1]
    exact ⟨v,hvDist,hvNeg,hv.2.2.2⟩

theorem exists_positive_side_of_boundary_tie {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) (hij : i ≠ j)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ k, inUnitDisk (centers k))
    (ε : ℝ) (hε : 0 < ε)
    (htie : boundaryDistanceDifference centers i j u = 0) :
    ∃ v, |v-u| < ε ∧ boundaryDistanceDifference centers i j v > 0 := by
  have hswap (t : ℝ) : boundaryDistanceDifference centers j i t =
      -boundaryDistanceDifference centers i j t := by
    simp [boundaryDistanceDifference]
  have hswapTie : boundaryDistanceDifference centers j i u = 0 := by
    rw [hswap u, htie]
    simp
  have htrue : ∀ᶠ t in nhds u, True := Filter.Eventually.of_forall fun _ => True.intro
  obtain ⟨v,hnear,hneg,_⟩ := exists_strict_side_of_boundary_tie
    centers j i u (Ne.symm hij) hcenters hdisks ε hε hswapTie
      (fun _ => True) htrue
  have hpositive : boundaryDistanceDifference centers i j v > 0 := by
    rw [hswap v] at hneg
    linarith
  exact ⟨v,hnear,hpositive⟩

end
end DiskCovering.Geometry.UnitDiskVoronoi
