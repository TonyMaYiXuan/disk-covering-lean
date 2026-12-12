module

public import DiskCovering.N29.Lower.Classification.OrderedBoundary
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N29.Lower.Classification.OrderedBoundary
meta import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Set Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def arcGap {b : ℕ} (t : TurnBox b) (i : Fin b) : ℝ := (t i.succ).val-(t i.castSucc).val

/-- The first cut at or past u brackets it on a strictly positive step,
even if some other consecutive cuts coincide. -/
private theorem first_crossing {b : ℕ} (t : Fin (b+1) → ℝ) {u : ℝ}
    (hlo : t 0 < u) (hhi : u ≤ t (Fin.last b)) :
    ∃ i : Fin b, t i.castSucc < u ∧ u ≤ t i.succ := by
  let S := Finset.univ.filter (fun j : Fin (b+1) => u ≤ t j)
  have hn : S.Nonempty := ⟨Fin.last b,by simp [S,hhi]⟩
  let j := S.min' hn
  have hj : j ∈ S := Finset.min'_mem S hn
  have hju := (Finset.mem_filter.mp hj).2
  have hj0 : j.val ≠ 0 := by
    intro h
    have he : j = 0 := Fin.ext (by simpa using h)
    rw [he] at hju
    exact (not_le_of_gt hlo) hju
  let i : Fin b := ⟨j.val-1,by have := j.isLt; omega⟩
  have his : i.succ = j := Fin.ext (by dsimp [i]; omega)
  refine ⟨i,?_,by simpa only [his] using hju⟩
  by_contra! h
  have hm : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hmin : j ≤ i.castSucc := Finset.min'_le _ _ hm
  have hval : j.val ≤ i.val := hmin
  dsimp [i] at hval
  omega

theorem ArcFamily.nearest_at {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point} {t : TurnBox b}
    (hf : ArcFamily o e t) (i : Fin b) {u : ℝ}
    (hu : u ∈ Icc (t i.castSucc).val (t i.succ).val) (j : Fin n) :
    sqDist (boundaryPoint u) (e (o i)) ≤ sqDist (boundaryPoint u) (e j) := by
  let a := (t i.castSucc).val
  let z := (t i.succ).val
  have h (v : Icc (0:ℝ) 1) := hf.2.2.2 i v j
  by_cases he : a=z
  · have hua : u=a := by change a ≤ u ∧ u ≤ z at hu; linarith [hu.1,hu.2]
    rw [hua]
    simpa [a] using h ⟨0,by norm_num⟩
  have hz : 0 < z-a := sub_pos.mpr (lt_of_le_of_ne (hf.2.1 i) he)
  let s : ℝ := (u-a)/(z-a)
  have h0 : 0≤s := div_nonneg (sub_nonneg.mpr hu.1) hz.le
  have h1 : s≤1 := (div_le_one hz).mpr (sub_le_sub_right hu.2 a)
  have hid : (1-s)*a+s*z = u := by dsimp [s]; field_simp [hz.ne']; ring
  have hnear := h ⟨s,h0,h1⟩
  change sqDist (boundaryPoint ((1-s)*a+s*z)) _ ≤ sqDist (boundaryPoint ((1-s)*a+s*z)) _ at hnear
  rwa [hid] at hnear

theorem ArcFamily.cell_at {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point} {t : TurnBox b}
    (hf : ArcFamily o e t) (i : Fin b) {u : ℝ}
    (hu : u ∈ Icc (t i.castSucc).val (t i.succ).val) :
    VoronoiCell e (o i) (boundaryPoint u) :=
  ⟨(unitDisk_iff _).mpr (boundaryPoint_sqNorm u).le,hf.nearest_at i hu⟩

def arcStart {b : ℕ} (t : TurnBox b) (i : Fin b) : Point :=
  boundaryPoint (t i.castSucc).val

def switchPoint {b : ℕ} (t : TurnBox b) (i : Fin b) : Point :=
  boundaryPoint (t i.succ).val

theorem ArcFamily.switch_next {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point} {t : TurnBox b}
    (hf : ArcFamily o e t) (i : Fin b) : switchPoint t i = arcStart t (cycleNext i) := by
  by_cases hi : i.val+1 < b
  · have he : (cycleNext i).castSucc = i.succ := Fin.ext (Nat.mod_eq_of_lt hi)
    simp only [switchPoint,arcStart,he]
  · have he : i.val+1=b := by have := i.isLt; omega
    have hn : (cycleNext i).castSucc = (0 : Fin (b+1)) := by
      apply Fin.ext
      change (i.val+1)%b = 0
      rw [he,Nat.mod_self]
    have hl : i.succ = Fin.last b := Fin.ext he
    rw [switchPoint,arcStart,hl,hn,hf.1,boundaryPoint_period_one]

theorem ArcFamily.arc_transport {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point} {t : TurnBox b}
    (hf : ArcFamily o e t) (i : Fin b) :
    arcStart t (cycleNext i) = rotatePoint (arcGap t i) (arcStart t i) := by
  rw [← hf.switch_next i,arcStart,switchPoint,rotatePoint_boundaryPoint]
  congr 1
  dsimp [arcGap]
  ring

theorem ArcFamily.switch_cells {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point} {t : TurnBox b}
    (hf : ArcFamily o e t) (i : Fin b) :
    VoronoiCell e (o i) (switchPoint t i) ∧ VoronoiCell e (o (cycleNext i)) (switchPoint t i) := by
  refine ⟨hf.cell_at i ⟨hf.2.1 i,le_rfl⟩,?_⟩
  rw [hf.switch_next]
  exact hf.cell_at _ ⟨le_rfl,hf.2.1 _⟩

theorem ArcFamily.switch_incidence {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point} {t : TurnBox b}
    {r : ℝ} (hf : ArcFamily o e t) (hc : covers n e r) (i : Fin b) :
    sqNorm (switchPoint t i) = 1 ∧
    sqDist (switchPoint t i) (e (o i)) = sqDist (switchPoint t i) (e (o (cycleNext i))) ∧
    sqDist (switchPoint t i) (e (o i)) ≤ r^2 := by
  obtain ⟨hl,hr⟩ := hf.switch_cells i
  exact ⟨boundaryPoint_sqNorm _,le_antisymm (hl.2 _) (hr.2 _),cell_distance_le hc hl⟩

/-- Injectivity is physical label injectivity. A single strict rim witness
on the original configuration forces its listed arc to have positive span. -/
theorem ArcFamily.positive_gap_of_strictOwner {n b : ℕ} {o : Fin b → Fin n}
    {e : Fin n → Point} {t : TurnBox b} (hf : ArcFamily o e t) (inj : Function.Injective o)
    (i : Fin b) (hs : StrictOwner e (o i)) : 0 < arcGap t i := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨u,hlo,hhi,heq⟩ := Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.exists_boundary_turn_in_period p.property (t 0).val
  obtain ⟨k,hk0,hk1⟩ := first_crossing (fun j => (t j).val) hlo (by rw [hf.1]; exact hhi)
  have hek : o k = o i := by
    by_contra hne
    have hnear := hf.nearest_at k ⟨hk0.le,hk1⟩ (o i)
    rw [heq] at hnear
    exact (not_le_of_gt (hp (o k) hne)) hnear
  obtain rfl := inj hek
  exact sub_pos.mpr (hk0.trans_le hk1)

theorem ArcFamily.strictMono {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point}
    {t : TurnBox b} (hf : ArcFamily o e t) (inj : Function.Injective o)
    (hs : ∀ i, StrictOwner e (o i)) : StrictMono (fun j => (t j).val) := by
  intro i j hij
  have h : ∀ m (hm : m < b+1), i.val < m → (t i).val < (t ⟨m,hm⟩).val := by
    intro m
    induction m with
    | zero => intro hm hi; omega
    | succ m ih =>
      intro hm hi
      let k : Fin b := ⟨m,by omega⟩
      have hstep : (t k.castSucc).val < (t k.succ).val :=
        sub_pos.mp (hf.positive_gap_of_strictOwner inj k (hs k))
      by_cases hsame : i.val=m
      · have he : i = k.castSucc := Fin.ext hsame
        rw [he]
        exact hstep
      · exact (ih (by omega) (by omega)).trans hstep
  exact h j.val j.isLt hij

theorem ArcFamily.gap_sum {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point}
    {t : TurnBox b} (hf : ArcFamily o e t) : ∑ i,arcGap t i = 1 := by
  let f : ℕ → ℝ := fun j => if hj : j < b+1 then (t ⟨j,hj⟩).val else 0
  have he (i : Fin b) : arcGap t i = f (i.val+1)-f i.val := by
    have h₁ : i.val+1 < b+1 := by omega
    have h₀ : i.val < b+1 := by omega
    simp only [arcGap,f,dite_eq_left h₁,dite_eq_left h₀]; rfl
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) b,Finset.sum_range_sub]
  have hzero : f 0 = (t 0).val := by simp [f]
  have hlast : f b = (t (Fin.last b)).val := by simp [f,Fin.last]
  rw [hlast,hzero,hf.1]
  ring

def arcTurnCap : ℚ := 71150021/1000000000

/-- The original seed cap is strictly below the sine of pi times this turn. -/
theorem arc_sine_margin : (Root.cap : ℝ) < Real.sin (Real.pi*(arcTurnCap : ℝ)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound (arcTurnCap/2)
    (221667696/1000000000) 1 (by native_decide)).1
  have he : 2*Real.pi*((arcTurnCap/2 : ℚ) : ℝ) = Real.pi*(arcTurnCap : ℝ) := by push_cast; ring
  rw [he] at h
  exact (show (Root.cap : ℝ) < ((221667696/1000000000 : ℚ) : ℝ) by norm_num [Root.cap]).trans_le h

/-- The two real endpoints of a listed cell are covered by its actual
physical owner. Their chord lies on the short branch by the 1/6 arc bound. -/
theorem ArcFamily.gap_lt_cap {n b : ℕ} {o : Fin b → Fin n} {e : Fin n → Point}
    {t : TurnBox b} {r : ℝ} (hf : ArcFamily o e t) (hc : covers n e r)
    (hU : r ≤ (Root.cap : ℝ)) (i : Fin b) : arcGap t i < (arcTurnCap : ℝ) := by
  let a := (t i.castSucc).val
  let z := (t i.succ).val
  have haz : a≤z := hf.2.1 i
  have hsz : z-a≤1/6 := hf.2.2.1 i
  have h₁ := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc (hf.cell_at i (u := a) ⟨le_rfl,haz⟩))
  have h₂ := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc (hf.cell_at i (u := z) ⟨haz,le_rfl⟩))
  have ht := length_vsub_triangle (boundaryPoint a) (e (o i)) (boundaryPoint z)
  rw [length_vsub_swap (e (o i)) (boundaryPoint z)] at ht
  apply Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 2 (Root.cap : ℝ) (arcTurnCap : ℝ) r a z
    (by norm_num [arcTurnCap]) (by norm_num [arcTurnCap]) hU
    (sub_nonneg.mpr haz) (by linarith) (by norm_num [arcTurnCap]; linarith)
  · change length (Geometry.Basic.vsub (boundaryPoint a) (boundaryPoint z)) ≤ (2 : ℝ)*r
    linarith only [ht,h₁,h₂]
  · exact mul_lt_mul_of_pos_left arc_sine_margin (by norm_num : (0 : ℝ)<2)

/-- All estimates hold on the very same stabilized family and the very
same original physical labels, with one exactly telescoping turn. -/
structure StrictArcFamily {n b : ℕ} (o : Fin b → Fin n) (d : Fin n → Point) (t : TurnBox b) : Prop where
  closed_arcs : ArcFamily o d t
  turns_strict : StrictMono (fun j => (t j).val)
  gap_positive : ∀ i, 0 < arcGap t i
  gap_capped : ∀ i, arcGap t i < (arcTurnCap : ℝ)
  degree_one : ∑ i,arcGap t i = 1

theorem OrderedFamily.strict_arcs {n : ℕ} {d : Fin n → Point} {r : ℝ}
    {pairs : Finset (Fin n × Fin n)} (h : OrderedFamily (positiveOwners d) pairs d)
    (hc : covers n d r) (hU : r ≤ (Root.cap : ℝ)) :
    ∃ (o : Fin (positiveOwners d).card → Fin n) (t : TurnBox (positiveOwners d).card),
      Listed (positiveOwners d) pairs o ∧ StrictArcFamily o d t := by
  obtain ⟨o,t,hlisted,hf⟩ := h
  have hs (i) : StrictOwner d (o i) := by
    apply mem_positiveOwners.mp
    rw [← hlisted.2.1]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact ⟨o,t,hlisted,hf,hf.strictMono hlisted.1 hs,
    fun i => hf.positive_gap_of_strictOwner hlisted.1 i (hs i),
    fun i => hf.gap_lt_cap hc hU i,hf.gap_sum⟩

theorem Recurs.strict_arcs {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} (hf : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) :
    ∃ (o : Fin (positiveOwners d).card → Fin n) (t : TurnBox (positiveOwners d).card),
      Listed (positiveOwners d) K.2 o ∧ StrictArcFamily o d t :=
  hf.ordered_boundary.strict_arcs hc hU

end
end DiskCovering.N29.Lower.Classification
