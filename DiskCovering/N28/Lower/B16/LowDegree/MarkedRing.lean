module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.TangentRing
public import DiskCovering.N28.Lower.B16.LowDegree.WeakNine
public import DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand

@[expose] public section

/-! Full ordinary no-ear ring rows use the weak constraints, sixteen true
SOO triangles, and the complementary area after those triangles are removed.
The same original receiver is used for a whole advancing shell fan. -/
namespace DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing Classification.AnnularReading B15.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.WeakNine

/-- The pass through all fan slots in original order, including repeated
receiver labels within the same fan. -/
def slots (w : List Nat) : List (Nat×Nat) :=
  (List.finRange w.length).flatMap fun i => (List.range w[i.val]).map (i.val,·)
def slot (w : List Nat) (a : Fin 16) := (slots w).getD a.val (0,0)
def coversSlots (w : List Nat) : Bool := decide (∀ a : Fin 16,
  (slot w a).1<w.length ∧ (slot w a).2<w.getD (slot w a).1 0 ∧
    ((w.take (slot w a).1).sum+(slot w a).2)%16=a.val)
theorem checkedSlots {w : List Nat} (h : coversSlots w=true) (a : Fin 16) :
    (slot w a).1<w.length ∧ (slot w a).2<w.getD (slot w a).1 0 ∧
      ((w.take (slot w a).1).sum+(slot w a).2)%16=a.val := by
  unfold coversSlots at h
  exact (of_decide_eq_true h) a

def own (i : Fin 16) := siteAt (16+i.val)
def recSite (w : List Nat) (i : Fin 16) := siteAt (32+(slot w i).1)

def minus (a b c : Site) : List Arc := [⟨a,b,-1⟩,⟨b,c,-1⟩,⟨c,a,-1⟩]
def bandArcs (recv : Fin 16 → Site) : List Arc :=
  cycle 16 16 ++ (List.ofFn (fun j : Fin 16 => minus (own j) (own (finRotate 16 j)) (recv j))).flatten

def extra (w : List Nat) : List Shape :=
  (List.ofFn fun j : Fin 16 => Shape.face (own j) (own (finRotate 16 j)) (recSite w j)) ++
  [.area (bandArcs (recSite w)) (22*triangleCap)]
def allowed (w : List Nat) (q : Charge) : Bool :=
  DiskCovering.N28.Lower.B16.LowDegree.TangentRing.accepts w q || ((shape q).any fun t => (Weak.list ⟨w,#[]⟩).any (fun h => shape h==some t) || (extra w).contains t)

theorem rawRatEq_iff (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) (hd2 : 0 < d2) :
    Lower.NativeKernel.rawRatEq n1 d1 n2 d2 = true ↔ (n1 : ℚ) / d1 = (n2 : ℚ) / d2 := by
  unfold Lower.NativeKernel.rawRatEq
  have hd2q : (d2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd2)
  by_cases hd1 : d1 = 0
  · subst hd1
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, Nat.cast_zero, div_zero]
    constructor
    · intro h; simp [h]
    · intro h
      have h0 : (n2 : ℚ) = 0 := (div_eq_zero_iff.mp h.symm).resolve_right hd2q
      exact_mod_cast h0
  · have hd1q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd1
    simp only [beq_eq_false_iff_ne.mpr hd1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rw [div_eq_div_iff hd1q hd2q]
    exact_mod_cast Iff.rfl

theorem rawSite_eq (i : Nat) : Lower.NativeKernel.rawSite i = siteAt i := by
  apply Fin.ext
  rfl

theorem fromRawArc_inj : Function.Injective fromRawArc := by
  intro a b h
  cases a; cases b
  simp only [fromRawArc, Arc.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

theorem rawArcs_beq_iff (a b : List Lower.NativeKernel.RawArc) :
    (a == b) = decide (a.map fromRawArc = b.map fromRawArc) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => congrArg _ h, fun h => List.map_injective_iff.mpr fromRawArc_inj h⟩

theorem rawCycle_eq (off n : Nat) :
    (Lower.NativeKernel.rawCycle off n).map fromRawArc = cycle off n := by
  unfold Lower.NativeKernel.rawCycle cycle
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fromRawArc, rawSite_eq]

theorem rawWeakFaces_eq (w : List Nat) :
    Lower.NativeKernel.rawWeakFaces w =
      List.ofFn (fun j : Fin w.length =>
        (siteAt (32 + j.val), siteAt (16 + (Weak.support w j).val),
          siteAt (32 + (j.val + 1) % w.length))) := by
  have haux : ∀ (k : Nat) (l : List Nat) (j acc : Nat),
      Lower.NativeKernel.rawWeakFacesAux k l j acc =
        List.ofFn (fun i : Fin l.length =>
          (siteAt (32 + (j + i.val)),
            siteAt (16 + (acc + (l.take (i.val + 1)).sum) % 16),
            siteAt (32 + (j + i.val + 1) % k))) := by
    intro k l
    induction l with
    | nil =>
      intro j acc
      simp [Lower.NativeKernel.rawWeakFacesAux]
    | cons d rest ih =>
      intro j acc
      unfold Lower.NativeKernel.rawWeakFacesAux
      dsimp only
      rw [ih (j + 1) (acc + d)]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_ofFn, rawSite_eq, Nat.add_zero]
          rfl
        | succ i =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, List.take_succ_cons, List.sum_cons]
          have h1 : j + 1 + i = j + (i + 1) := by omega
          have h2 : acc + d + (rest.take (i + 1)).sum = acc + (d + (rest.take (i + 1)).sum) := by omega
          rw [h1, h2]
  have h0 := haux w.length w 0 0
  unfold Lower.NativeKernel.rawWeakFaces
  rw [h0]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, Nat.zero_add, Weak.support, Fin.val_ofNat]

theorem rawTangentMatch_iff (k : Nat) (wn : Int) (wd : Nat) (an : Int) (ad : Nat)
    (hwd : 0 < wd) (had : 0 < ad) (start : Nat) (ex : List Lower.NativeKernel.RawAdj) :
    Lower.NativeKernel.rawTangentMatch k wn wd an ad start ex = true ↔
      ex.map (DiskCovering.N28.Lower.B16.LowDegree.TangentRing.signature ∘ fromRawAdj) =
        List.ofFn (fun i : Fin ex.length =>
          (siteAt (32 + (start + i.val)), siteAt (32 + (start + i.val + 1) % k),
            (wn : ℚ) / wd, (an : ℚ) / ad)) := by
  induction ex generalizing start with
  | nil => simp [Lower.NativeKernel.rawTangentMatch]
  | cons x rest ih =>
    unfold Lower.NativeKernel.rawTangentMatch
    simp only [Bool.and_eq_true, beq_iff_eq, rawRatEq_iff _ _ _ _ hwd, rawRatEq_iff _ _ _ _ had,
      ih (start + 1), List.map_cons, Function.comp_def, DiskCovering.N28.Lower.B16.LowDegree.TangentRing.signature, fromRawAdj,
      rawSite_eq]
    constructor
    · rintro ⟨⟨⟨⟨hi, hj⟩, hw⟩, ha⟩, hrest⟩
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        cases m with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_ofFn, Nat.add_zero, hi, hj, hw, ha]
        | succ m =>
          have hm' : m < rest.length := by simp at hm1; omega
          have hget := congrArg (fun l => l[m]?) hrest
          rw [List.getElem?_eq_getElem (by simpa using hm'), List.getElem?_ofFn,
            dite_eq_left hm'] at hget
          have heq := Option.some.inj hget
          have h1 : start + 1 + m = start + (m + 1) := by omega
          simp only [List.getElem_cons_succ, List.getElem_ofFn, heq, h1]
    · intro h
      have h0 := congrArg (fun l => l[0]?) h
      simp only [List.getElem?_cons_zero, List.getElem?_ofFn, List.length_cons, Nat.zero_lt_succ,
        ↓reduceDIte, Option.some.injEq, Nat.add_zero, Prod.mk.injEq] at h0
      refine ⟨⟨⟨⟨h0.1, h0.2.1⟩, h0.2.2.1⟩, h0.2.2.2⟩, ?_⟩
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        have hm' : m + 1 < (x :: rest).length := by simp at hm1 ⊢; exact hm1
        have hget := congrArg (fun l => l[m + 1]?) h
        rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hm1, List.getElem?_ofFn,
          dite_eq_left hm'] at hget
        have heq := Option.some.inj hget
        have h1 : start + (m + 1) = start + 1 + m := by omega
        simp only [List.getElem_ofFn, heq, h1]

theorem rawTangentAccepts_eq (w : List Nat) (q : Lower.NativeKernel.RawCharge) :
    Lower.NativeKernel.rawTangentAccepts w.length (Lower.NativeKernel.rawCycle 32 w.length) q =
      DiskCovering.N28.Lower.B16.LowDegree.TangentRing.accepts w (fromRawCharge q) := by
  cases q with
  | mixedArea arcs mu cn cd ex =>
    rw [Bool.eq_iff_iff]
    unfold Lower.NativeKernel.rawTangentAccepts fromRawCharge DiskCovering.N28.Lower.B16.LowDegree.TangentRing.accepts
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      rawArcs_beq_iff, rawCycle_eq, rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000),
      List.map_map]
    have hcap : (((22 - (w.length : Int)) * 129903810568 : Int) : ℚ) / (100000000000 : Nat) =
        (22 - (w.length : ℚ)) * triangleCap := by
      unfold triangleCap; push_cast; ring
    rw [hcap]
    have ht0 : ((-9 : Int) : ℚ) / (32 : Nat) = -DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.slope 0 / 4 ∧
        ((-62403810568 : Int) : ℚ) / (100000000000 : Nat) = DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.intercept 0 - triangleCap := by
      norm_num [DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.slope, DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.intercept, triangleCap]
    have ht1 : ((-1 : Int) : ℚ) / (12 : Nat) = -DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.slope 1 / 4 ∧
        ((-348557158520 : Int) : ℚ) / (1500000000000 : Nat) = DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.intercept 1 - triangleCap := by
      norm_num [DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.slope, DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.intercept, triangleCap]
    have ht2 : ((9 : Int) : ℚ) / (80 : Nat) = -DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.slope 2 / 4 ∧
        ((2356252313080 : Int) : ℚ) / (6500000000000 : Nat) = DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.intercept 2 - triangleCap := by
      norm_num [DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.slope, DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle.intercept, triangleCap]
    rw [rawTangentMatch_iff _ _ _ _ _ (by decide) (by decide),
      rawTangentMatch_iff _ _ _ _ _ (by decide) (by decide),
      rawTangentMatch_iff _ _ _ _ _ (by decide) (by decide)]
    simp only [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2, Nat.zero_add]
    constructor
    · rintro ⟨⟨⟨ha, hc⟩, hlen⟩, hm⟩
      refine ⟨ha, hc, ?_⟩
      rcases hm with (h0 | h1) | h2
      · refine ⟨0, h0.trans ?_⟩
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2; simp [DiskCovering.N28.Lower.B16.LowDegree.TangentRing.expected]
      · refine ⟨1, h1.trans ?_⟩
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2; simp [DiskCovering.N28.Lower.B16.LowDegree.TangentRing.expected]
      · refine ⟨2, h2.trans ?_⟩
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2; simp [DiskCovering.N28.Lower.B16.LowDegree.TangentRing.expected]
    · rintro ⟨ha, hc, t, ht⟩
      have hlen : ex.length = w.length := by
        have := congrArg List.length ht
        simpa using this
      refine ⟨⟨⟨ha, hc⟩, hlen⟩, ?_⟩
      fin_cases t
      · left; left
        refine ht.trans (List.ext_getElem (by simp [hlen]) ?_)
        intro i hi1 hi2; simp [DiskCovering.N28.Lower.B16.LowDegree.TangentRing.expected]
      · left; right
        refine ht.trans (List.ext_getElem (by simp [hlen]) ?_)
        intro i hi1 hi2; simp [DiskCovering.N28.Lower.B16.LowDegree.TangentRing.expected]
      · right
        refine ht.trans (List.ext_getElem (by simp [hlen]) ?_)
        intro i hi1 hi2; simp [DiskCovering.N28.Lower.B16.LowDegree.TangentRing.expected]
  | _ => rfl

theorem rawWeakAccepts_eq (w : List Nat) (q : Lower.NativeKernel.RawCharge) :
    Lower.NativeKernel.rawWeakAccepts w.length (Lower.NativeKernel.rawCycle 0 16)
        (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 w.length)
        (Lower.NativeKernel.rawWeakFaces w) q =
      (shape (fromRawCharge q)).any (fun t => (Weak.list ⟨w, #[]⟩).any (fun h => shape h == some t)) := by
  have hmem (f : Shape) :
      (Weak.list ⟨w, #[]⟩).any (fun h => shape h == some f) = true ↔
        ∃ h ∈ Weak.list ⟨w, #[]⟩, shape h = some f := by
    simp only [List.any_eq_true, beq_iff_eq]
  cases q with
  | equalPair h x y _ _ _ =>
    rw [Bool.eq_iff_iff]
    change (decide (h.val < 16) && (x.val == 16 + h.val) && (y.val == 16 + (h.val + 1) % 16)) = true ↔
      (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.eqPair h x y)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hmem]
    constructor
    · rintro ⟨⟨hlt, hx⟩, hy⟩
      refine ⟨(Weak.atOwner ⟨w, #[]⟩ ⟨h.val, hlt⟩)[0]'(by simp [Weak.atOwner]), ?_, ?_⟩
      · unfold Weak.list
        apply List.mem_append_left
        apply List.mem_append_left
        rw [List.mem_flatten]
        exact ⟨Weak.atOwner ⟨w, #[]⟩ ⟨h.val, hlt⟩, List.mem_ofFn.mpr ⟨⟨h.val, hlt⟩, rfl⟩, by simp [Weak.atOwner]⟩
      · simp only [Weak.atOwner, List.getElem_cons_zero, shape, Option.some.injEq, Shape.eqPair.injEq]
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
        · simp [siteAt, Fin.ofNat, Nat.mod_eq_of_lt (show h.val < 86 by omega)]
        · simp [siteAt, Fin.ofNat, Nat.mod_eq_of_lt (show 16 + h.val < 86 by omega), hx]
        · simp [siteAt, Fin.ofNat, Nat.mod_eq_of_lt (show 16 + (h.val + 1) % 16 < 86 by omega), hy]
    · rintro ⟨g, hg, hsh⟩
      unfold Weak.list at hg
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hown | hshl
        · obtain ⟨l, hl, hg'⟩ := List.mem_flatten.mp hown
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          simp only [Weak.atOwner, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl
          · simp only [shape, Option.some.injEq, Shape.eqPair.injEq] at hsh
            rcases hsh with ⟨rfl, rfl, rfl⟩
            have hi := i.isLt
            simp [siteAt, Fin.ofNat, Nat.mod_eq_of_lt (show i.val < 86 by omega),
              Nat.mod_eq_of_lt (show 16 + i.val < 86 by omega),
              Nat.mod_eq_of_lt (show 16 + (i.val + 1) % 16 < 86 by omega), hi]
          · simp [shape] at hsh
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hshl
          simp [Weak.atShell, shape] at hsh
      · simp only [Weak.tails, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl <;> simp [shape] at hsh
  | diagonal h _ =>
    rw [Bool.eq_iff_iff]
    change decide (h.val < 16) = true ↔
      (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.unit h)) = true
    simp only [decide_eq_true_eq, hmem]
    constructor
    · intro hlt
      refine ⟨(Weak.atOwner ⟨w, #[]⟩ ⟨h.val, hlt⟩)[1]'(by simp [Weak.atOwner]), ?_, ?_⟩
      · unfold Weak.list
        apply List.mem_append_left
        apply List.mem_append_left
        rw [List.mem_flatten]
        exact ⟨Weak.atOwner ⟨w, #[]⟩ ⟨h.val, hlt⟩, List.mem_ofFn.mpr ⟨⟨h.val, hlt⟩, rfl⟩, by simp [Weak.atOwner]⟩
      · simp only [Weak.atOwner, List.getElem_cons_succ, List.getElem_cons_zero, shape,
          Option.some.injEq, Shape.unit.injEq]
        exact Fin.ext (by simp [siteAt, Fin.ofNat, Nat.mod_eq_of_lt (show h.val < 86 by omega)])
    · rintro ⟨g, hg, hsh⟩
      unfold Weak.list at hg
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hown | hshl
        · obtain ⟨l, hl, hg'⟩ := List.mem_flatten.mp hown
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          simp only [Weak.atOwner, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl
          · simp [shape] at hsh
          · simp only [shape, Option.some.injEq, Shape.unit.injEq] at hsh
            subst h
            have hi := i.isLt
            simp [siteAt, Fin.ofNat, Nat.mod_eq_of_lt (show i.val < 86 by omega), hi]
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hshl
          simp [Weak.atShell, shape] at hsh
      · simp only [Weak.tails, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl <;> simp [shape] at hsh
  | face a b c _ _ _ _ =>
    rw [Bool.eq_iff_iff]
    change (Lower.NativeKernel.rawWeakFaces w).contains (a, b, c) = true ↔
      (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.face a b c)) = true
    simp only [List.contains_iff_mem, rawWeakFaces_eq, List.mem_ofFn, hmem]
    constructor
    · rintro ⟨j, hj⟩
      simp only [Prod.mk.injEq] at hj
      refine ⟨Weak.atShell ⟨w, #[]⟩ j, ?_, ?_⟩
      · unfold Weak.list
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_ofFn.mpr ⟨j, rfl⟩
      · simp only [Weak.atShell, shape, Option.some.injEq, Shape.face.injEq]
        exact ⟨hj.1, hj.2.1, hj.2.2⟩
    · rintro ⟨g, hg, hsh⟩
      unfold Weak.list at hg
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hown | hshl
        · obtain ⟨l, hl, hg'⟩ := List.mem_flatten.mp hown
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          simp only [Weak.atOwner, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl <;> simp [shape] at hsh
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hshl
          simp only [Weak.atShell, shape, Option.some.injEq, Shape.face.injEq] at hsh
          exact ⟨j, by simp [hsh]⟩
      · simp only [Weak.tails, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl <;> simp [shape] at hsh
  | upperArea arcs _ cn cd =>
    rw [Bool.eq_iff_iff]
    change ((arcs == Lower.NativeKernel.rawCycle 16 16 &&
        Lower.NativeKernel.rawRatEq cn cd 4909344801584 100000000000) ||
      (arcs == Lower.NativeKernel.rawCycle 32 w.length &&
        Lower.NativeKernel.rawRatEq cn cd ((22 - (w.length : Int)) * 129903810568) 100000000000)) = true ↔
      (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.area (arcs.map fromRawArc) ((cn : ℚ) / cd))) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, rawArcs_beq_iff,
      decide_eq_true_eq, rawCycle_eq,
      rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000), hmem]
    have hc1 : ((4909344801584 : Int) : ℚ) / (100000000000 : Nat) = 38 * triangleCap - 27 / 100 := by
      norm_num [triangleCap]
    have hc2 : (((22 - (w.length : Int)) * 129903810568 : Int) : ℚ) / (100000000000 : Nat) =
        ((22 : ℚ) - w.length) * triangleCap := by
      unfold triangleCap; push_cast; ring
    rw [hc1, hc2]
    constructor
    · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · refine ⟨(Weak.tails ⟨w, #[]⟩)[0]'(by simp [Weak.tails]),
          List.mem_append_right _ (by simp [Weak.tails]), ?_⟩
        simp [Weak.tails, shape, ha, hc]
      · refine ⟨(Weak.tails ⟨w, #[]⟩)[1]'(by simp [Weak.tails]),
          List.mem_append_right _ (by simp [Weak.tails]), ?_⟩
        simp [Weak.tails, shape, ha, hc]
    · rintro ⟨g, hg, hsh⟩
      unfold Weak.list at hg
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hown | hshl
        · obtain ⟨l, hl, hg'⟩ := List.mem_flatten.mp hown
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          simp only [Weak.atOwner, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl <;> simp [shape] at hsh
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hshl
          simp [Weak.atShell, shape] at hsh
      · simp only [Weak.tails, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · simp only [shape, Option.some.injEq, Shape.area.injEq] at hsh
          exact Or.inl ⟨hsh.1.symm, hsh.2.symm⟩
        · simp only [shape, Option.some.injEq, Shape.area.injEq] at hsh
          exact Or.inr ⟨hsh.1.symm, hsh.2.symm⟩
        · simp [shape] at hsh
  | winding arcs _ =>
    rw [Bool.eq_iff_iff]
    change (arcs == Lower.NativeKernel.rawCycle 0 16) = true ↔
      (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.wind (arcs.map fromRawArc))) = true
    simp only [rawArcs_beq_iff, decide_eq_true_eq, rawCycle_eq, hmem]
    constructor
    · intro ha
      refine ⟨(Weak.tails ⟨w, #[]⟩)[2]'(by simp [Weak.tails]),
        List.mem_append_right _ (by simp [Weak.tails]), ?_⟩
      simp [Weak.tails, shape, ha]
    · rintro ⟨g, hg, hsh⟩
      unfold Weak.list at hg
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hown | hshl
        · obtain ⟨l, hl, hg'⟩ := List.mem_flatten.mp hown
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          simp only [Weak.atOwner, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl <;> simp [shape] at hsh
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hshl
          simp [Weak.atShell, shape] at hsh
      · simp only [Weak.tails, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · simp [shape] at hsh
        · simp [shape] at hsh
        · simp only [shape, Option.some.injEq, Shape.wind.injEq] at hsh
          exact hsh.symm
  | rod _ _ _ _ _ | lowerNorm _ _ _ _ | upperNorm _ _ _ _ | mixedArea _ _ _ _ _ | weightedArea _ _ _ _ _ | lowerArea _ _ _ _ =>
    rfl

theorem rawSlots_toList (w : List Nat) : (Lower.NativeKernel.rawSlots w).toList = slots w := by
  have haux : ∀ (l : List Nat) (off : Nat),
      Lower.NativeKernel.rawSlotsAux l off =
        (List.finRange l.length).flatMap fun i => (List.range (l.getD i.val 0)).map (off + i.val, ·) := by
    intro l
    induction l with
    | nil => intro off; rfl
    | cons d rest ih =>
      intro off
      unfold Lower.NativeKernel.rawSlotsAux
      rw [ih (off + 1)]
      change (List.range d).map (off, ·) ++ _ =
        (List.finRange (rest.length + 1)).flatMap
          (fun i => (List.range ((d :: rest).getD i.val 0)).map (off + i.val, ·))
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, Nat.add_zero, List.getD_cons_zero,
        Fin.val_succ, List.getD_cons_succ]
      congr 1
      apply List.flatMap_congr
      intro i _
      congr 1
      funext j
      simp only [Prod.mk.injEq, and_true]
      omega
  unfold Lower.NativeKernel.rawSlots slots
  rw [List.toList_toArray, haux w 0]
  apply List.flatMap_congr
  intro i _
  simp [List.getD_eq_getElem?_getD, i.isLt]

theorem rawSlots_getD (w : List Nat) (a : Fin 16) :
    (Lower.NativeKernel.rawSlots w).getD a.val (0, 0) = slot w a := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, rawSlots_toList]
  exact List.getD_eq_getElem?_getD.symm

theorem rawPrefixSums_getD (w : List Nat) (i : Nat) :
    (Lower.NativeKernel.rawPrefixSums w).getD i w.sum = (w.take i).sum := by
  have hgo : ∀ (l : List Nat) (s : Nat) (acc : Array Nat),
      (Lower.NativeKernel.rawPrefixSums.go l s acc).toList =
        acc.toList ++ (List.range l.length).map (fun j => s + (l.take j).sum) := by
    intro l
    induction l with
    | nil => intro s acc; simp [Lower.NativeKernel.rawPrefixSums.go]
    | cons d rest ih =>
      intro s acc
      unfold Lower.NativeKernel.rawPrefixSums.go
      rw [ih (s + d) (acc.push s)]
      simp only [Array.toList_push, List.append_assoc, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.take_zero, List.sum_nil, Nat.add_zero, List.singleton_append,
        List.map_map, Function.comp_def, List.take_succ_cons, List.sum_cons]
      congr 2
      apply List.map_congr_left
      intro j _
      omega
  have hlist : (Lower.NativeKernel.rawPrefixSums w).toList =
      (List.range w.length).map (fun j => (w.take j).sum) := by
    unfold Lower.NativeKernel.rawPrefixSums
    simpa using hgo w 0 (Array.mkEmpty w.length)
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hlist]
  by_cases hi : i < w.length
  · simp [List.getElem?_map, List.getElem?_range hi]
  · have hge : w.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by simp [hge]), Option.getD_none, List.take_of_length_le hge]

theorem rawCoversSlots_eq (w : List Nat) :
    Lower.NativeKernel.rawCoversSlots w (Lower.NativeKernel.rawSlots w) = coversSlots w := by
  rw [Bool.eq_iff_iff]
  unfold Lower.NativeKernel.rawCoversSlots coversSlots
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h a
    have ha := h a.val a.isLt
    rw [rawSlots_getD] at ha
    have hsz : w.toArray.size = w.length := List.size_toArray
    have hlt : (slot w a).1 < w.length := by simpa [hsz] using ha.1.1
    have hget : w.toArray.getD (slot w a).1 0 = w.getD (slot w a).1 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_toArray]
    have hpref := rawPrefixSums_getD w (slot w a).1
    have hpref2 : (Lower.NativeKernel.rawPrefixSums w).getD (slot w a).1 0 = (w.take (slot w a).1).sum := by
      have hlen : (Lower.NativeKernel.rawPrefixSums w).size = w.length := by
        have hgo : ∀ (l : List Nat) (s : Nat) (acc : Array Nat),
            (Lower.NativeKernel.rawPrefixSums.go l s acc).size = acc.size + l.length := by
          intro l; induction l with
          | nil => intros; simp [Lower.NativeKernel.rawPrefixSums.go]
          | cons d rest ih => intros; simp [Lower.NativeKernel.rawPrefixSums.go, ih]; omega
        simpa [Lower.NativeKernel.rawPrefixSums] using hgo w 0 (Array.mkEmpty w.length)
      rw [Array.getD_eq_getD_getElem?] at hpref ⊢
      rw [Array.getElem?_eq_getElem (by omega)] at hpref ⊢
      exact hpref
    exact ⟨hlt, hget ▸ ha.1.2, hpref2 ▸ ha.2⟩
  · intro h a ha
    let af : Fin 16 := ⟨a, ha⟩
    have haf := h af
    rw [rawSlots_getD w af]
    have hsz : w.toArray.size = w.length := List.size_toArray
    have hget : w.toArray.getD (slot w af).1 0 = w.getD (slot w af).1 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_toArray]
    have hpref := rawPrefixSums_getD w (slot w af).1
    have hlen : (Lower.NativeKernel.rawPrefixSums w).size = w.length := by
      have hgo : ∀ (l : List Nat) (s : Nat) (acc : Array Nat),
          (Lower.NativeKernel.rawPrefixSums.go l s acc).size = acc.size + l.length := by
        intro l; induction l with
        | nil => intros; simp [Lower.NativeKernel.rawPrefixSums.go]
        | cons d rest ih => intros; simp [Lower.NativeKernel.rawPrefixSums.go, ih]; omega
      simpa [Lower.NativeKernel.rawPrefixSums] using hgo w 0 (Array.mkEmpty w.length)
    have hpref2 : (Lower.NativeKernel.rawPrefixSums w).getD (slot w af).1 0 = (w.take (slot w af).1).sum := by
      rw [Array.getD_eq_getD_getElem?] at hpref ⊢
      rw [Array.getElem?_eq_getElem (by omega : (slot w af).1 < (Lower.NativeKernel.rawPrefixSums w).size)] at hpref ⊢
      exact hpref
    exact ⟨⟨by simpa [hsz] using haf.1, by simpa [hget] using haf.2.1⟩, by simpa [hpref2] using haf.2.2⟩

theorem rawMarkedFaces_eq (w : List Nat) :
    Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w) =
      List.ofFn (fun j : Fin 16 => (own j, own (finRotate 16 j), recSite w j)) := by
  unfold Lower.NativeKernel.rawMarkedFaces
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < 16 := by simp at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, rawSite_eq, own, recSite,
      Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, rawSlots_getD w ⟨i, hi⟩]

theorem rawBandArcs_eq (w : List Nat) :
    (Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16)
        (Lower.NativeKernel.rawSlots w)).map fromRawArc = bandArcs (recSite w) := by
  unfold Lower.NativeKernel.rawBandArcs bandArcs
  rw [List.map_append, rawCycle_eq, List.map_flatMap, List.flatten_eq_flatMap]
  congr 1
  have h1 : (List.range 16).flatMap (fun j =>
      (Lower.NativeKernel.rawMinus (Lower.NativeKernel.rawSite (16 + j))
        (Lower.NativeKernel.rawSite (16 + (j + 1) % 16))
        (Lower.NativeKernel.rawSite (32 + ((Lower.NativeKernel.rawSlots w).getD j (0, 0)).1))).map fromRawArc) =
      (List.ofFn (fun j : Fin 16 => minus (own j) (own (finRotate 16 j)) (recSite w j))).flatMap id := by
    rw [List.ofFn_eq_map, List.flatMap_map]
    have hr : List.range 16 = (List.finRange 16).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hr, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    simp only [id_eq, Lower.NativeKernel.rawMinus, minus, List.map_cons,
      List.map_nil, fromRawArc, rawSite_eq, own, recSite, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      rawSlots_getD w j]
  exact h1

theorem rawMarkedAllowed_eq (w : List Nat) (q : Lower.NativeKernel.RawCharge) :
    Lower.NativeKernel.rawMarkedAllowed w.length
        (Lower.NativeKernel.rawCycle 0 16) (Lower.NativeKernel.rawCycle 16 16)
        (Lower.NativeKernel.rawCycle 32 w.length)
        (Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w))
        (Lower.NativeKernel.rawWeakFaces w)
        (Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w)) q =
      allowed w (fromRawCharge q) := by
  unfold Lower.NativeKernel.rawMarkedAllowed allowed
  rw [rawTangentAccepts_eq, rawWeakAccepts_eq]
  cases htan : DiskCovering.N28.Lower.B16.LowDegree.TangentRing.accepts w (fromRawCharge q)
  · simp only [Bool.false_or]
    cases hwk : (shape (fromRawCharge q)).any (fun t => (Weak.list ⟨w, #[]⟩).any (fun h => shape h == some t))
    · simp only [Bool.false_or]
      cases q with
      | face a b c _ _ _ _ =>
        change (Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w)).contains (a, b, c) =
          ((Weak.list ⟨w, #[]⟩).any (fun h => shape h == some (.face a b c)) || (extra w).contains (.face a b c))
        change (Weak.list ⟨w, #[]⟩).any (fun h => shape h == some (.face a b c)) = false at hwk
        rw [hwk, Bool.false_or, Bool.eq_iff_iff]
        simp only [List.contains_iff_mem, rawMarkedFaces_eq, extra, List.mem_append, List.mem_ofFn,
          List.mem_singleton, reduceCtorEq, or_false]
        constructor
        · rintro ⟨j, hj⟩
          simp only [Prod.mk.injEq] at hj
          exact ⟨j, by rw [hj.1, hj.2.1, hj.2.2]⟩
        · rintro ⟨j, hj⟩
          simp only [Shape.face.injEq] at hj
          exact ⟨j, by rw [hj.1, hj.2.1, hj.2.2]⟩
      | upperArea arcs _ cn cd =>
        change (arcs == Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w) &&
            Lower.NativeKernel.rawRatEq cn cd (22 * 129903810568) 100000000000) =
          ((Weak.list ⟨w, #[]⟩).any (fun h => shape h == some (.area (arcs.map fromRawArc) ((cn : ℚ) / cd))) ||
            (extra w).contains (.area (arcs.map fromRawArc) ((cn : ℚ) / cd)))
        change (Weak.list ⟨w, #[]⟩).any (fun h => shape h == some (.area (arcs.map fromRawArc) ((cn : ℚ) / cd))) = false at hwk
        rw [hwk, Bool.false_or, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, rawArcs_beq_iff, decide_eq_true_eq, rawBandArcs_eq,
          rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000), List.contains_iff_mem, extra,
          List.mem_append, List.mem_ofFn, List.mem_singleton, reduceCtorEq, exists_false, false_or,
          Shape.area.injEq]
        have hc : ((22 * 129903810568 : Int) : ℚ) / (100000000000 : Nat) = 22 * triangleCap := by
          norm_num [triangleCap]
        rw [hc]
      | equalPair h x y _ _ _ =>
        change false = ((Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.eqPair h x y)) ||
          (extra w).contains (.eqPair h x y))
        change (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.eqPair h x y)) = false at hwk
        rw [hwk, Bool.false_or, eq_comm, Bool.eq_false_iff]
        intro hmem
        simp only [List.contains_iff_mem, extra, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, exists_false, or_self] at hmem
      | diagonal h _ =>
        change false = ((Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.unit h)) ||
          (extra w).contains (.unit h))
        change (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.unit h)) = false at hwk
        rw [hwk, Bool.false_or, eq_comm, Bool.eq_false_iff]
        intro hmem
        simp only [List.contains_iff_mem, extra, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, exists_false, or_self] at hmem
      | winding arcs _ =>
        change false = ((Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.wind (arcs.map fromRawArc))) ||
          (extra w).contains (.wind (arcs.map fromRawArc)))
        change (Weak.list ⟨w, #[]⟩).any (fun g => shape g == some (.wind (arcs.map fromRawArc))) = false at hwk
        rw [hwk, Bool.false_or, eq_comm, Bool.eq_false_iff]
        intro hmem
        simp only [List.contains_iff_mem, extra, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, exists_false, or_self] at hmem
      | rod _ _ _ _ _ | lowerNorm _ _ _ _ | upperNorm _ _ _ _ | mixedArea _ _ _ _ _ | weightedArea _ _ _ _ _ | lowerArea _ _ _ _ =>
        simp [fromRawCharge, shape]
    · cases q <;> simp_all [fromRawCharge, shape]
  · simp

noncomputable section
open scoped Classical BigOperators

theorem band_area (r : Fin 16 → Site) (p : Site → Point) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (bandArcs r) p=DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 16 16) p-
      ∑ i : Fin 16,shoelace (p (own i)) (p (own (finRotate 16 i))) (p (r i)) := by
  let value (a : Arc) := (a.sign:ℝ)*cross (p a.i) (p a.j)
  have neg (i : Fin 16) :
      ((minus (own i) (own (finRotate 16 i)) (r i)).map value).sum =
        -(2*shoelace (p (own i)) (p (own (finRotate 16 i))) (p (r i))) := by
    simp [minus,value,shoelace]; ring
  have flatten : ∀ xs : List (List Arc),(xs.flatten.map value).sum=(xs.map (fun l => (l.map value).sum)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  change (((cycle 16 16 ++ _).map value).sum)/2=_
  rw [List.map_append,List.sum_append,flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,neg,Finset.sum_neg_distrib,←Finset.mul_sum]
  change (_ + -(2*_))/2=_/2-_; ring

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev)
variable (H : Classification.AnnularReading.Faces A S O)
abbrev w := Classification.AnnularReading.word A S

def layoutWith (h16 : C.count=16) (hk : k≤11) (tail : Site → Point) : Layout A (w S) := by
  let e : (w S).length=k := Classification.AnnularReading.word_length A S
  refine ⟨h16,by simpa [w] using hk,rev,O,UnmarkedRing.Reading.castSource e S,fun i => ?_,tail⟩
  rw [cast_edge]
  exact H.support (Fin.cast e i)

def layout (h16 : C.count=16) (hk : k≤11) := layoutWith S O H h16 hk (fun _ => (0,0))

private theorem same_corners (a : Fin 16) (v : Fin 28) :
    ({v,C.owner (O.map a),C.owner (O.map (finRotate 16 a))} : Finset _) =
      {C.owner (O.edge a),C.owner (C.next (O.edge a)),v} := by
  have st := O.step a
  cases rev
  · change O.map (finRotate 16 a)=finRotate C.count (O.map a) at st
    simp only [Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,boundary_next_eq_finRotate,←st]
    apply Finset.ext
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · change finRotate C.count (O.map (finRotate 16 a))=O.map a at st
    simp only [Classification.AnnularReading.Reading.edge,ite_true,boundary_next_eq_finRotate,st]
    apply Finset.ext
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

include H in
theorem receiver (sw : coversSlots (w S)=true) (a : Fin 16) :
    let t:=slot (w S) a
    let h:=checkedSlots sw a
    A.rim.vertex (S.map ⟨t.1,(Classification.AnnularReading.word_length A S) ▸ h.1⟩)=tip A (O.edge a) := by
  let t:=slot (w S) a
  obtain ⟨h₀,h₁,h₂⟩ := checkedSlots sw a
  let i : Fin k := ⟨t.1,(Classification.AnnularReading.word_length A S) ▸ h₀⟩
  have atSlot : (w S).getD t.1 0=A.advance (S.map i) := by
    rw [List.getD_eq_getElem?_getD]
    change ((List.ofFn fun j : Fin k => A.advance (S.map j))[t.1]?).getD 0 = _
    have bound : t.1 < k := i.isLt
    rw [List.getElem?_ofFn, dite_eq_left bound]
    rfl
  let j : Fin (A.advance (S.map i)) := ⟨t.2,atSlot ▸ h₁⟩
  obtain ⟨f,hf⟩ := H.middle i j
  have en : Fin.ofNat 16 (((w S).take i.val).sum+j.val)=a := Fin.ext h₂
  have nx : Fin.ofNat 16 (((w S).take i.val).sum+(j.val+1))=finRotate 16 a := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,←h₂]
    change (_+(t.2+1))%16=(_%16+1)%16
    rw [Nat.mod_add_mod]
    change (((w S).take t.1).sum+(t.2+1))%16 = _
    rw [Nat.add_assoc]
  rw [en,nx] at hf
  have ns := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).1)
  change A.rim.vertex (S.map i)=tip A (O.edge a)
  symm
  apply exact_tip A ns (f:=f)
  rw [hf]
  exact same_corners O a (A.rim.vertex (S.map i))

theorem physical_points_with (tail : Site → Point) (h16 : C.count=16) (hk : k≤11) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) (sw : coversSlots (w S)=true) :
    ∀ q,allowed (w S) q=true → q.Physical (layoutWith S O H h16 hk tail).point := by
  let T := layoutWith S O H h16 hk tail
  have wt := T.physical (s:=⟨w S,#[]⟩) hn hu hx hd
  let p := fun j => reflected rev (d (C.owner (O.map j)))
  have own_p (j : Fin 16) : T.point (own j)=p j := T.owner j
  have tip_p (j : Fin 16) : T.point (recSite (w S) j)=reflected rev (d (tip A (O.edge j))) := by
    let t:=slot (w S) j
    have hh := checkedSlots sw j
    have hsite := T.shellSite (⟨t.1,hh.1⟩:Fin (w S).length)
    have e := Classification.AnnularReading.word_length A S
    change _ = reflected rev (d (A.rim.vertex ((UnmarkedRing.Reading.castSource e S).map
      (⟨t.1,hh.1⟩ : Fin (w S).length)))) at hsite
    rw [cast_map] at hsite
    exact hsite.trans (congrArg (fun v => reflected rev (d v)) (receiver S O H sw j))
  have tri (a : Fin 16) : (Shape.face (own a) (own (finRotate 16 a)) (recSite (w S) a)).Holds T.point := by
    let f:=ordinary A (O.edge a)
    have vertices' : f.val={C.owner (O.map a),C.owner (O.map (finRotate 16 a)),tip A (O.edge a)} := by
      rw [B15.BoundaryBand.vertices A (O.edge a)]
      have st:=O.step a
      cases rev
      · change O.map (finRotate 16 a)=finRotate C.count (O.map a) at st
        simp only [Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,(boundary_next_eq_finRotate C),st]
      · change finRotate C.count (O.map (finRotate 16 a))=O.map a at st
        simp only [Classification.AnnularReading.Reading.edge,ite_true,(boundary_next_eq_finRotate C),st,Finset.insert_comm]
    have in_cell (j : Fin 28) (hj : j∈f.val) := f.witness_mem hn.no_three_collinear j hj
    have l:=in_cell _ (show C.owner (O.map a)∈f.val by rw [vertices']; simp)
    have r:=in_cell _ (show C.owner (O.map (finRotate 16 a))∈f.val by rw [vertices']; simp)
    have t:=in_cell _ (show tip A (O.edge a)∈f.val by rw [vertices']; simp)
    refine ⟨reflected rev f.witness,?_⟩
    simp only [own_p,tip_p,p,reflected_distance]
    exact ⟨le_antisymm (l.2 _) (r.2 _),le_antisymm (l.2 _) (t.2 _),cell_distance_le hn.covering l⟩
  have rem : (Shape.area (bandArcs (recSite (w S))) (22*triangleCap)).Holds T.point := by
    change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
    rw [band_area,UnmarkedRing.Layout.cycle_points T.point p (fun i => own_p i)]
    simp_rw [own_p,tip_p]
    push_cast
    exact oriented_remainder A O h16 ho hn
  intro q hy
  rcases Bool.or_eq_true_iff.mp hy with hTan|hBase
  · exact DiskCovering.N28.Lower.B16.LowDegree.TangentRing.physical T hn hTan
  obtain ⟨t,ht,hit⟩ := (Option.any_eq_true _ _).mp hBase
  apply (physical_iff ht T.point).mpr
  rcases Bool.or_eq_true_iff.mp hit with hit|hit
  · obtain ⟨b,hb,bq⟩ := List.any_eq_true.mp hit
    exact (physical_iff (beq_iff_eq.mp bq) T.point).mp (wt b hb)
  · rcases List.mem_append.mp (List.contains_iff_mem.mp hit) with h|h
    · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp h
      exact tri a
    · simpa only [List.mem_singleton.mp h] using rem

theorem physical_points (h16 : C.count=16) (hk : k≤11) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) (sw : coversSlots (w S)=true) :
    ∀ q,allowed (w S) q=true → q.Physical (layout S O H h16 hk).point :=
  physical_points_with S O H (fun _ => (0,0)) h16 hk ho hn hu hx hd sw

include H in
theorem physical (h16 : C.count=16) (hk : k≤11) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) (sw : coversSlots (w S)=true) :
    ∃ z : Site → Point,∀ q,allowed (w S) q=true → q.Physical z := ⟨_,physical_points S O H h16 hk ho hn hu hx hd sw⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
