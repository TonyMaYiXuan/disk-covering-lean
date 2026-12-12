module

public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Actual Delaunay faces around the origin.

The construction minimizes the finite affine upper envelope on the closed
unit disk, then maximizes squared norm among its minimizers.  The second
extremum handles a point on a Delaunay edge or at a site without adding a
general-position assumption involving the origin.  A minimizer with only
one or two active owners admits a forbidden displacement along its level
line; hence the selected minimizer supplies an actual three-owner face.
-/

namespace DiskCovering.N20.Lower.Classification.OriginFace
open Geometry.Basic (InTriangle PerturbationCurve PreparedCover PreparedRadialCover cross disk_contains_barycentric dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg sqNorm_pos unitDisk_iff vadd vsmul vsub)
open Geometry.Rod (orient orient_cyclic triangle_of_halfplanes)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def power {m : ℕ} (c : Fin m → Point) (x p : Point) (i : Fin m) : ℝ :=
  2 * dot p (vsub (c i) x) - sqNorm (c i)

def maxList {m : ℕ} (c : Fin m → Point) (x p : Point) : List (Fin m) → ℝ
  | [] => -8
  | i :: is => max (power c x p i) (maxList c x p is)

def envelope {m : ℕ} (c : Fin m → Point) (x p : Point) : ℝ :=
  maxList c x p (List.finRange m)

theorem maxList_le_iff {m : ℕ} (c : Fin m → Point) (x p : Point)
    (s : List (Fin m)) (b : ℝ) :
    maxList c x p s ≤ b ↔ -8 ≤ b ∧ ∀ i ∈ s, power c x p i ≤ b := by
  induction s with
  | nil => simp [maxList]
  | cons a as ih => simp [maxList, max_le_iff, ih, and_left_comm]

theorem maxList_lt_iff {m : ℕ} (c : Fin m → Point) (x p : Point)
    (s : List (Fin m)) (b : ℝ) :
    maxList c x p s < b ↔ -8 < b ∧ ∀ i ∈ s, power c x p i < b := by
  induction s with
  | nil => simp [maxList]
  | cons a as ih => simp [maxList, max_lt_iff, ih, and_left_comm]

theorem envelope_le_iff {m : ℕ} (c : Fin m → Point) (x p : Point) (b : ℝ) :
    envelope c x p ≤ b ↔ -8 ≤ b ∧ ∀ i, power c x p i ≤ b := by
  simp [envelope, maxList_le_iff]

theorem envelope_lt_iff {m : ℕ} (c : Fin m → Point) (x p : Point) (b : ℝ) :
    envelope c x p < b ↔ -8 < b ∧ ∀ i, power c x p i < b := by
  simp [envelope, maxList_lt_iff]

theorem power_le {m : ℕ} (c : Fin m → Point) (x p : Point) (i : Fin m) :
    power c x p i ≤ envelope c x p :=
  ((envelope_le_iff c x p _).mp le_rfl).2 i

theorem maxList_attained {m : ℕ} (c : Fin m → Point) (x p : Point) (s : List (Fin m)) :
    maxList c x p s = -8 ∨ ∃ i ∈ s, power c x p i = maxList c x p s := by
  induction s with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    by_cases h : power c x p a ≤ maxList c x p as
    · simp only [maxList, max_eq_right h]
      rcases ih with hh | ⟨i,hi,he⟩
      · exact Or.inl hh
      · exact Or.inr ⟨i, by simp [hi], he⟩
    · right
      refine ⟨a, by simp, ?_⟩
      simp only [maxList, max_eq_left (le_of_not_ge h)]

theorem envelope_attained {m : ℕ} (c : Fin m → Point) (x p : Point)
    (hbase : -8 < envelope c x p) : ∃ i, power c x p i = envelope c x p := by
  rcases maxList_attained c x p (List.finRange m) with h | ⟨i,_,hi⟩
  · change envelope c x p = -8 at h
    linarith
  · exact ⟨i,hi⟩

theorem envelope_continuous {m : ℕ} (c : Fin m → Point) (x : Point) :
    Continuous (envelope c x) := by
  have h (s : List (Fin m)) : Continuous (fun p => maxList c x p s) := by
    induction s with
    | nil => exact continuous_const
    | cons i is ih =>
      exact (show Continuous (fun p => power c x p i) by fun_prop [power, dot]).max ih
  exact h _

theorem disk_compact : IsCompact {p : Point | inUnitDisk p} := by
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset (isClosed_le (by fun_prop [inUnitDisk, sqDist]) continuous_const)
  intro p hp
  have hn := (unitDisk_iff p).mp hp
  change p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1
  dsimp [sqNorm] at hn
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
    ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩

theorem power_identity {m : ℕ} (c : Fin m → Point) (x p : Point) (i : Fin m) :
    power c x p i = sqNorm p - sqDist p (c i) - 2*dot p x := by
  dsimp [power, sqNorm, sqDist, dot, vsub]
  ring

theorem power_lower {m : ℕ} (c : Fin m → Point) (x p : Point) (i : Fin m)
    (hp : inUnitDisk p) (hc : inUnitDisk (c i)) (hx : sqNorm x ≤ (1/10 : ℝ)^2) :
    -8 < power c x p i := by
  have hpn := (unitDisk_iff p).mp hp
  have hcn := (unitDisk_iff (c i)).mp hc
  have hpc : -2 ≤ 2*dot p (c i) := by
    dsimp [dot, sqNorm] at *
    nlinarith [sq_nonneg (p.1+(c i).1), sq_nonneg (p.2+(c i).2)]
  have hpLen : length p ≤ 1 := length_le_of_sq_le (by norm_num) (by simpa using hpn)
  have hxLen : length x ≤ 1/10 := length_le_of_sq_le (by norm_num) hx
  have hpx := dot_le_length_mul p x
  have hprod : length p * length x ≤ (1/10 : ℝ) := by
    calc
      length p * length x ≤ 1 * (1/10 : ℝ) :=
        mul_le_mul hpLen hxLen (length_nonneg x) (by norm_num)
      _ = _ := by ring
  have hid : power c x p i = 2*dot p (c i) - 2*dot p x - sqNorm (c i) := by
    dsimp [power, dot, vsub]; ring
  rw [hid]
  linarith

theorem exists_extremal {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    (hρ : ρ < 1/3) (x : Point) (hx : sqNorm x ≤ (1/10 : ℝ)^2) :
    ∃ p : Point, sqNorm p < 1 ∧ -8 < envelope C.center x p ∧
      (∀ q, inUnitDisk q → envelope C.center x p ≤ envelope C.center x q) ∧
      (∀ q, inUnitDisk q → envelope C.center x q = envelope C.center x p →
        sqNorm q ≤ sqNorm p) := by
  have hzero : inUnitDisk (0,0) := by norm_num [inUnitDisk,sqDist]
  have he0 : envelope C.center x (0,0) ≤ 0 := by
    apply (envelope_le_iff _ _ _ _).mpr
    refine ⟨by norm_num, ?_⟩
    intro i
    simpa [power, dot] using
      neg_nonpos.mpr (sqNorm_nonneg (C.center i))
  obtain ⟨p₀,hp₀,hmin₀⟩ := disk_compact.exists_isMinOn ⟨(0,0),hzero⟩
    (envelope_continuous C.center x).continuousOn
  let K : Set Point := {p | inUnitDisk p} ∩
    {p | envelope C.center x p = envelope C.center x p₀}
  have hK : IsCompact K := disk_compact.inter_right
    (isClosed_eq (envelope_continuous C.center x) continuous_const)
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn ⟨p₀,hp₀,rfl⟩
    (show Continuous (sqNorm : Point → ℝ) by fun_prop [sqNorm]).continuousOn
  have hmin : ∀ q, inUnitDisk q → envelope C.center x p ≤ envelope C.center x q := by
    intro q hq
    rw [hp.2]
    exact (isMinOn_iff.mp hmin₀) q hq
  have hep : envelope C.center x p ≤ 0 := (hmin (0,0) hzero).trans he0
  have hpunit : inUnitDisk p := hp.1
  have hpstrict : sqNorm p < 1 := by
    have hle := (unitDisk_iff p).mp hpunit
    by_contra hn
    have heq : sqNorm p = 1 := by linarith
    obtain ⟨i,hi⟩ := C.cover.2 p hpunit
    have hpower := power_le C.center x p i
    rw [power_identity,heq] at hpower
    have hpLen : length p = 1 := by
      nlinarith [length_sq p,length_nonneg p]
    have hxLen : length x ≤ 1/10 := length_le_of_sq_le (by norm_num) hx
    have hdot := dot_le_length_mul p x
    rw [hpLen,one_mul] at hdot
    nlinarith [C.cover.1]
  let i₀ : Fin C.m := ⟨0,C.positive⟩
  have hbase : -8 < envelope C.center x p :=
    (power_lower C.center x p i₀ hpunit (C.normalized i₀) hx).trans_le
      (power_le C.center x p i₀)
  refine ⟨p,hpstrict,hbase,hmin,?_⟩
  intro q hq heq
  exact (isMaxOn_iff.mp hmax) q ⟨hq,heq.trans hp.2⟩

def move (p d : Point) (t : ℝ) : Point := vadd p (vsmul t d)

theorem power_move {m : ℕ} (c : Fin m → Point) (x p d : Point) (t : ℝ) (i : Fin m) :
    power c x (move p d t) i = power c x p i + 2*t*dot d (vsub (c i) x) := by
  dsimp [power,move,vadd,vsmul,dot]; ring

theorem exists_small_step {m : ℕ} (c : Fin m → Point) (x p d : Point)
    (hp : sqNorm p < 1) : ∃ t : ℝ, 0 < t ∧ inUnitDisk (move p d t) ∧
      ∀ i, power c x p i ≠ envelope c x p →
        power c x (move p d t) i < envelope c x p := by
  classical
  let U : Set ℝ := {t | sqNorm (move p d t) < 1 ∧
    ∀ i, power c x p i ≠ envelope c x p → power c x (move p d t) i < envelope c x p}
  have heq : U = {t | sqNorm (move p d t) < 1} ∩
      ⋂ i : Fin m, (if power c x p i = envelope c x p then Set.univ
        else {t | power c x (move p d t) i < envelope c x p}) := by
    ext t
    simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr Iff.rfl (forall_congr' fun i => by split_ifs <;> simp_all)
  have hU : IsOpen U := by
    rw [heq]
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop [sqNorm,move,vadd,vsmul]) continuous_const
    · apply isOpen_iInter_of_finite
      intro i
      split_ifs
      · exact isOpen_univ
      · exact isOpen_lt (by fun_prop [power,move,vadd,vsmul,dot]) continuous_const
  have h0 : (0 : ℝ) ∈ U := by
    refine ⟨by simpa [move,vadd,vsmul] using hp, ?_⟩
    intro i hi
    simpa [move,vadd,vsmul] using lt_of_le_of_ne (power_le c x p i) hi
  obtain ⟨t,ht,_ht1,htU⟩ := Geometry.Circle.CircleArcConvexity.exists_right_mem_open hU h0 (by norm_num : (0 : ℝ)<1)
  exact ⟨t,ht,(unitDisk_iff _).mpr htU.1.le,htU.2⟩

theorem no_descent {m : ℕ} (c : Fin m → Point) (x p : Point)
    (hp : sqNorm p < 1) (hbase : -8 < envelope c x p)
    (hmin : ∀ q, inUnitDisk q → envelope c x p ≤ envelope c x q)
    (d : Point) : ¬ ∀ i, power c x p i = envelope c x p → dot d (vsub (c i) x) < 0 := by
  intro hd
  obtain ⟨t,ht,hq,hother⟩ := exists_small_step c x p d hp
  have hlt : envelope c x (move p d t) < envelope c x p := by
    apply (envelope_lt_iff _ _ _ _).mpr
    refine ⟨hbase,?_⟩
    intro i
    by_cases hi : power c x p i = envelope c x p
    · rw [power_move,hi]
      have hprod := mul_neg_of_pos_of_neg (by positivity : 0<2*t) (hd i hi)
      linarith
    · exact hother i hi
  exact not_lt_of_ge (hmin _ hq) hlt

theorem no_flat_positive {m : ℕ} (c : Fin m → Point) (x p : Point)
    (hp : sqNorm p < 1) (hbase : -8 < envelope c x p)
    (hmin : ∀ q, inUnitDisk q → envelope c x p ≤ envelope c x q)
    (hmax : ∀ q, inUnitDisk q → envelope c x q = envelope c x p → sqNorm q ≤ sqNorm p)
    (d : Point) (hd : d ≠ (0,0)) (hpd : 0 ≤ dot p d)
    (hflat : ∀ i, power c x p i = envelope c x p → dot d (vsub (c i) x) = 0) : False := by
  obtain ⟨t,ht,hq,hother⟩ := exists_small_step c x p d hp
  have hle : envelope c x (move p d t) ≤ envelope c x p := by
    apply (envelope_le_iff _ _ _ _).mpr
    refine ⟨hbase.le,?_⟩
    intro i
    by_cases hi : power c x p i = envelope c x p
    · rw [power_move,hi,hflat i hi]; simp
    · exact (hother i hi).le
  have hsame := le_antisymm hle (hmin _ hq)
  have hb := hmax _ hq hsame
  have hid : sqNorm (move p d t) = sqNorm p + 2*t*dot p d + t^2*sqNorm d := by
    dsimp [sqNorm,move,vadd,vsmul,dot]; ring
  have hpos := mul_pos (sq_pos_of_pos ht) (sqNorm_pos d hd)
  have hnonneg := mul_nonneg (show 0≤2*t by positivity) hpd
  linarith

theorem no_flat {m : ℕ} (c : Fin m → Point) (x p : Point)
    (hp : sqNorm p < 1) (hbase : -8 < envelope c x p)
    (hmin : ∀ q, inUnitDisk q → envelope c x p ≤ envelope c x q)
    (hmax : ∀ q, inUnitDisk q → envelope c x q = envelope c x p → sqNorm q ≤ sqNorm p)
    (d : Point) (hd : d ≠ (0,0))
    (hflat : ∀ i, power c x p i = envelope c x p → dot d (vsub (c i) x) = 0) : False := by
  by_cases hpd : 0 ≤ dot p d
  · exact no_flat_positive c x p hp hbase hmin hmax d hd hpd hflat
  · let e := vsmul (-1) d
    have he : e ≠ (0,0) := by
      intro hz
      apply hd
      have h₁ := congrArg Prod.fst hz
      have h₂ := congrArg Prod.snd hz
      apply Prod.ext <;> dsimp [e,vsmul] at * <;> linarith
    have hpe : 0 ≤ dot p e := by
      have hid : dot p e = -dot p d := by dsimp [e,vsmul,dot]; ring
      rw [hid]; linarith
    apply no_flat_positive c x p hp hbase hmin hmax e he hpe
    intro i hi
    have hh := hflat i hi
    dsimp [e,vsmul,dot] at *
    linarith

def perp (a : Point) : Point := (-a.2,a.1)

theorem perp_ne {a : Point} (ha : a ≠ (0,0)) : perp a ≠ (0,0) := by
  intro h
  apply ha
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [perp] at * <;> linarith

theorem three_active {m : ℕ} (c : Fin m → Point) (hc : Function.Injective c) (x p : Point)
    (hp : sqNorm p < 1) (hbase : -8 < envelope c x p)
    (hmin : ∀ q, inUnitDisk q → envelope c x p ≤ envelope c x q)
    (hmax : ∀ q, inUnitDisk q → envelope c x q = envelope c x p → sqNorm q ≤ sqNorm p) :
    ∃ i j k : Fin m, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      power c x p i = envelope c x p ∧ power c x p j = envelope c x p ∧
      power c x p k = envelope c x p := by
  classical
  obtain ⟨i,hi⟩ := envelope_attained c x p hbase
  have htwo : ∃ j, j ≠ i ∧ power c x p j = envelope c x p := by
    by_contra! hn
    have hone : ∀ l, power c x p l = envelope c x p → l = i := by
      intro l hl
      by_contra hli
      exact hn l hli hl
    by_cases hz : vsub (c i) x = (0,0)
    · apply no_flat c x p hp hbase hmin hmax (1,0) (by norm_num)
      intro l hl
      rw [hone l hl,hz]
      norm_num [dot]
    · apply no_flat c x p hp hbase hmin hmax (perp (vsub (c i) x)) (perp_ne hz)
      intro l hl
      rw [hone l hl]
      dsimp [perp,dot]; ring
  obtain ⟨j,hji,hj⟩ := htwo
  have hthird : ∃ k, k ≠ i ∧ k ≠ j ∧ power c x p k = envelope c x p := by
    by_contra! hn
    have htwoOnly : ∀ l, power c x p l = envelope c x p → l = i ∨ l = j := by
      intro l hl
      by_cases hli : l = i
      · exact Or.inl hli
      · right
        by_contra hlj
        exact hn l hli hlj hl
    let d := perp (vsub (c i) (c j))
    have hne : vsub (c i) (c j) ≠ (0,0) := by
      intro he
      apply hji
      apply hc
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      apply Prod.ext <;> dsimp [vsub] at * <;> linarith
    have hd : d ≠ (0,0) := perp_ne hne
    have hequal : dot d (vsub (c i) x) = dot d (vsub (c j) x) := by
      dsimp [d,perp,vsub,dot]; ring
    have hneg : ¬dot d (vsub (c i) x) < 0 := by
      intro h
      apply no_descent c x p hp hbase hmin d
      intro l hl
      rcases htwoOnly l hl with rfl | rfl
      · exact h
      · rwa [← hequal]
    have hpos : ¬0 < dot d (vsub (c i) x) := by
      intro h
      apply no_descent c x p hp hbase hmin (vsmul (-1) d)
      intro l hl
      have hminus (a : Point) : dot (vsmul (-1) d) a = -dot d a := by
        dsimp [vsmul,dot]; ring
      rw [hminus]
      rcases htwoOnly l hl with rfl | rfl
      · linarith
      · rw [← hequal]; linarith
    have hz : dot d (vsub (c i) x) = 0 := by linarith
    apply no_flat c x p hp hbase hmin hmax d hd
    intro l hl
    rcases htwoOnly l hl with rfl | rfl
    · exact hz
    · rwa [← hequal]
  obtain ⟨k,hki,hkj,hk⟩ := hthird
  exact ⟨i,j,k,Ne.symm hji,Ne.symm hkj,Ne.symm hki,hi,hj,hk⟩

theorem active_cell {m : ℕ} (c : Fin m → Point) (x p : Point) (hp : inUnitDisk p)
    (i : Fin m) (hi : power c x p i = envelope c x p) : VoronoiCell c i p := by
  refine ⟨hp,?_⟩
  intro j
  have hj := power_le c x p j
  rw [← hi,power_identity,power_identity] at hj
  linarith

theorem origin_in_triangle_of_no_descent (a b c : Point)
    (harea : orient a b c ≠ 0)
    (hnd : ∀ d : Point, ¬(dot d a < 0 ∧ dot d b < 0 ∧ dot d c < 0)) :
    InTriangle a b c (0,0) := by
  have positiveCase (a b c : Point) (harea : 0 < orient a b c)
      (hnd : ∀ d : Point, ¬(dot d a < 0 ∧ dot d b < 0 ∧ dot d c < 0)) :
      InTriangle a b c (0,0) := by
    have edge (a b c : Point) (habc : 0 < orient a b c)
        (hh : ∀ d : Point, ¬(dot d a < 0 ∧ dot d b < 0 ∧ dot d c < 0)) :
        0 ≤ orient a b (0,0) := by
      by_contra! hn
      let d : Point := (b.2-a.2,a.1-b.1)
      apply hh d
      have ha : dot d a = orient a b (0,0) := by
        dsimp [d,dot,orient,cross,vsub]; ring
      have hb : dot d b = orient a b (0,0) := by
        dsimp [d,dot,orient,cross,vsub]; ring
      have hc : dot d c = orient a b (0,0)-orient a b c := by
        dsimp [d,dot,orient,cross,vsub]; ring
      exact ⟨by rw [ha]; exact hn, by rw [hb]; exact hn, by rw [hc]; linarith⟩
    apply triangle_of_halfplanes harea (edge a b c harea hnd)
    · exact edge b c a (by rwa [← orient_cyclic])
        (fun d h => hnd d ⟨h.2.2,h.1,h.2.1⟩)
    · exact edge c a b (by rwa [orient_cyclic])
        (fun d h => hnd d ⟨h.2.1,h.2.2,h.1⟩)
  by_cases hp : 0 < orient a b c
  · exact positiveCase a b c hp hnd
  · have hrev : orient a c b = -orient a b c := by
      dsimp [orient,cross,vsub]; ring
    have hpos : 0 < orient a c b := by
      rw [hrev]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) harea)
    obtain ⟨w,hw,hs,hx,hy⟩ := positiveCase a c b hpos
      (fun d h => hnd d ⟨h.1,h.2.2,h.2.1⟩)
    refine ⟨![w 0,w 2,w 1], ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> (simp; apply hw)
    all_goals (simp [Fin.sum_univ_succ] at hs hx hy ⊢; linarith)

theorem triangle_translate_origin (a b c x : Point)
    (h : InTriangle (vsub a x) (vsub b x) (vsub c x) (0,0)) : InTriangle a b c x := by
  obtain ⟨w,hw,hs,hx,hy⟩ := h
  refine ⟨w,hw,hs,?_,?_⟩
  · simp [Fin.sum_univ_succ,vsub] at hs hx ⊢
    nlinarith only [hx, congrArg (fun t : ℝ => t * x.1) hs]
  · simp [Fin.sum_univ_succ,vsub] at hs hy ⊢
    nlinarith only [hy, congrArg (fun t : ℝ => t * x.2) hs]

/-- Every point of a fixed neighborhood of zero lies in some actual face.
The triangle is closed, so this includes both edge and site degeneracies. -/
theorem nearby_actual_face {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    (hρ : ρ < 1/3) (x : Point) (hx : sqNorm x ≤ (1/10 : ℝ)^2) :
    ∃ f : C.Face, InTriangle (C.center (f.labels 0))
      (C.center (f.labels 1)) (C.center (f.labels 2)) x := by
  obtain ⟨p,hp,hbase,hmin,hmax⟩ := exists_extremal C hρ x hx
  have hpunit : inUnitDisk p := (unitDisk_iff p).mpr hp.le
  obtain ⟨i,j,k,hij,hjk,hik,hi,hj,hk⟩ :=
    three_active C.center C.centers_injective x p hp hbase hmin hmax
  obtain ⟨f,_hf,hfp⟩ := triple_voronoi_tie_mem_faces C.center C.general_position.no_three
    hij hjk hik (active_cell C.center x p hpunit i hi)
      (active_cell C.center x p hpunit j hj)
      (active_cell C.center x p hpunit k hk)
  refine ⟨f,triangle_translate_origin _ _ _ x ?_⟩
  apply origin_in_triangle_of_no_descent
  · have ha := C.general_position.no_three (f.labels 0) (f.labels 1) (f.labels 2)
      (f.labels.injective.ne (by decide : (0 : Fin 3)≠1))
      (f.labels.injective.ne (by decide : (1 : Fin 3)≠2))
      (f.labels.injective.ne (by decide : (0 : Fin 3)≠2))
    have he : orient (vsub (C.center (f.labels 0)) x) (vsub (C.center (f.labels 1)) x)
        (vsub (C.center (f.labels 2)) x) =
          Geometry.Basic.PerturbationCurve.orientation (C.center (f.labels 0))
            (C.center (f.labels 1)) (C.center (f.labels 2)) := by
      dsimp [orient,Geometry.Basic.PerturbationCurve.orientation,cross,vsub]; ring
    rwa [he]
  · intro d hnegative
    apply no_descent C.center x p hp hbase hmin d
    intro l hl
    have hcell := active_cell C.center x p hpunit l hl
    have hmem : l ∈ f.val := by
      apply (f.owners_iff C.general_position.no_three C.general_position.no_four
        C.general_position.no_boundary_three l).mp
      simpa only [hfp] using hcell
    rcases (f.mem_iff_labels l).mp hmem with rfl | rfl | rfl
    · exact hnegative.1
    · exact hnegative.2.1
    · exact hnegative.2.2

theorem exists_origin_face {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    (hρ : ρ < 1/3) : ∃ f : C.Face, InTriangle (C.center (f.labels 0))
      (C.center (f.labels 1)) (C.center (f.labels 2)) (0,0) :=
  nearby_actual_face C hρ (0,0) (by norm_num [sqNorm])

theorem distance_swap (a b : Point) : sqDist a b = sqDist b a := by
  dsimp [sqDist]; ring

/-- The shared physical witness controls the entire triangle, including its
boundary.  A face near zero cannot contain a boundary owner when the stated
strict radial margin is positive. -/
theorem containing_face_all_inner {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    (f : C.Face) (x : Point)
    (hx : InTriangle (C.center (f.labels 0)) (C.center (f.labels 1)) (C.center (f.labels 2)) x)
    (hsmall : 3*ρ + length x < 1) :
    ∀ i ∈ f.val, i ∉ C.boundaryOwners := by
  obtain ⟨w,hw,hs,hx₁,hx₂⟩ := hx
  let v : Fin 3 → Point := ![C.center (f.labels 0),C.center (f.labels 1),C.center (f.labels 2)]
  have hrod : ∀ j : Fin 3, sqDist (v j) (C.faceWitness f) ≤ ρ^2 := by
    intro j
    have h := C.faceWitness_rods f (f.labels_mem j)
    rw [distance_swap] at h
    fin_cases j <;> simpa [v] using h
  have hnear : sqDist x (C.faceWitness f) ≤ ρ^2 :=
    disk_contains_barycentric w v x (C.faceWitness f) ρ hw hs hx₁ hx₂ hrod
  have hxw : length (vsub x (C.faceWitness f)) ≤ ρ :=
    length_le_of_sq_le C.cover.1 hnear
  intro i hi hboundary
  have hwi : length (vsub (C.faceWitness f) (C.center i)) ≤ ρ :=
    length_le_of_sq_le C.cover.1 (C.faceWitness_rods f hi)
  have hci : length (vsub (C.center i) (0,0)) ≤ 2*ρ+length x := by
    have h₁ := length_vsub_triangle (C.center i) (C.faceWitness f) (0,0)
    have h₂ := length_vsub_triangle (C.faceWitness f) x (0,0)
    rw [length_vsub_swap (C.center i) (C.faceWitness f)] at h₁
    rw [length_vsub_swap (C.faceWitness f) x] at h₂
    have hx0 : length (vsub x (0,0)) = length x := by simp [vsub]
    rw [hx0] at h₂
    linarith
  obtain ⟨q,hq,hcell⟩ : ∃ q, sqNorm q = 1 ∧ VoronoiCell C.center i q := by
    simpa only [Geometry.Basic.PreparedCover.boundaryOwners,unitBoundaryCells,Finset.mem_filter,
      Finset.mem_univ,true_and] using hboundary
  have hqi : length (vsub q (C.center i)) ≤ ρ :=
    length_le_of_sq_le C.cover.1 (cell_distance_le C.cover hcell)
  have htri := length_vsub_triangle q (C.center i) (0,0)
  have hq0 : length (vsub q (0,0)) = 1 := by
    have hqLen : length q = 1 := by nlinarith [length_sq q,length_nonneg q]
    simpa [vsub] using hqLen
  rw [hq0] at htri
  linarith

theorem exists_origin_inner_face {budget : ℕ} {ρ : ℝ} (C : PreparedRadialCover budget ρ)
    (hρ : ρ < 1/3) : ∃ f : C.toPreparedCover.Face,
      InTriangle (C.center (f.labels 0)) (C.center (f.labels 1)) (C.center (f.labels 2)) (0,0) ∧
      ∀ i ∈ f.val, i ∉ C.toPreparedCover.boundaryOwners := by
  obtain ⟨f,hf⟩ := exists_origin_face C.toPreparedCover hρ
  refine ⟨f,hf,containing_face_all_inner C.toPreparedCover f (0,0) hf ?_⟩
  have hz : length (0,0) = 0 := by simp [length,sqNorm]
  rw [hz]
  linarith

end
end DiskCovering.N20.Lower.Classification.OriginFace
