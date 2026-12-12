module

public import DiskCovering.N28.Lower.B17.K10.Evidence.Catalog
public import DiskCovering.N28.Lower.B17.K10.Shell.DegreeGate

import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenCoverage
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.B17.K10.TenChart DiskCovering.N28.Lower.B17.K10.TenBodies DiskCovering.N28.Lower.B17.K10.TenOrientation DiskCovering.N28.Lower.B17.K10.TenPortShape DiskCovering.N28.Lower.B17.K10.TenEvidence

def isReflection (n : Nat) := decide (10≤n)
def offset (n : Nat) : Fin 10 := Fin.ofNat 10 n
def moved (X : Finset Tile) (n : Nat) := DiskCovering.N28.Lower.B17.K10.TenSymmetry.relabel (isReflection n) (offset n) X
def fixedWord (w n : Nat) := decide (∀ i : Fin 10,
  digits w (DiskCovering.N28.Lower.B17.K10.TenSymmetry.perm (isReflection n) (offset n) i)=digits w i)

def visible (X : Finset Tile) :=
  (candidates.filter (fun t => decide (corners t∈X ∧ form (corners t)=t))).toFinset

structure View where
  m : Nat
  shellDeg : Vector Nat 10
  faces : Array (Finset Triple)

def view (X : Finset Tile) : View :=
  ⟨Classification.OneDeepPatch.internal X 10,Vector.ofFn (fun i=>Classification.OneDeepPatch.internal X (DiskCovering.N28.Lower.B17.K10.TenChart.shell i)),
   ((List.range 20).map (fun n=>visible (moved X n))).toArray⟩

/-- Materialize the 1,012 actual labelled core readings and their symmetry
images once, independently of the annular word. -/
def views := TenBodies.Original.entries.filterMap fun e =>
  (lookupKey TenBodies.Original.bodies TenBodies.Original.moves e.1).map (fun (b,r,t)=>view (image b r t))

def affordable (m : Nat) (ff : Finset Triple) (s : Info) := decide
  (s.source.fee≤DiskCovering.N28.Lower.B17.StarLoss.units m ∧ (s.source.faces.map corners).Nodup ∧ ∀ f∈s.source.faces,f∈ff)

def accepted (w : Nat) (sources : List Info) (sym : List Nat) (v : View) :=
  (List.finRange 10).any (fun i=>decide (v.shellDeg[i.val]+digits w i+1<4)) ||
  Shell.TenShell.DegreeGate.rejected w v.m ||
  sym.any (fun n=>v.faces[n]?.any fun ff=>sources.any (affordable v.m ff))

def checked (w : Nat) :=
  let sources:=Evidence.TenEvidence.Catalog.items.filter (fun p=>DiskCovering.N28.Lower.B17.K10.TenEvidence.word p.key==w)
  let sym:=(List.range 20).filter (fixedWord w)
  views.all (accepted w sources sym)

private theorem allLtGo_iff (n : Nat) (p : Nat → Bool) (i : Nat) :
    Lower.NativeKernel.allLtGo n p i = true ↔ ∀ k, i ≤ k → k < n → p k = true := by
  unfold Lower.NativeKernel.allLtGo
  split
  · rename_i hlt
    by_cases hp : p i = true
    · rw [ite_eq_left hp, allLtGo_iff n p (i + 1)]
      constructor
      · intro h k hle hkl
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
        · exact hp
        · exact h k hlt' hkl
      · intro h k hle hkl
        exact h k (Nat.le_of_lt hle) hkl
    · rw [ite_eq_right hp]
      constructor
      · intro h; cases h
      · intro h; exact False.elim (hp (h i (Nat.le_refl i) hlt))
  · rename_i hge
    constructor
    · intro _ k hle hkl; omega
    · intro _; rfl
termination_by n - i

private theorem allLt_eq (n : Nat) (p : Nat → Bool) :
    Lower.NativeKernel.allLt n p = (List.finRange n).all (fun i : Fin n => p i.val) := by
  rw [Bool.eq_iff_iff, Lower.NativeKernel.allLt, allLtGo_iff, List.all_eq_true]
  constructor
  · intro h i _; exact h i.val (Nat.zero_le _) i.isLt
  · intro h k _ hk; exact h ⟨k, hk⟩ (List.mem_finRange _)

private theorem anyLtGo_iff (n : Nat) (p : Nat → Bool) (i : Nat) :
    Lower.NativeKernel.anyLtGo n p i = true ↔ ∃ k, i ≤ k ∧ k < n ∧ p k = true := by
  unfold Lower.NativeKernel.anyLtGo
  split
  · rename_i hlt
    by_cases hp : p i = true
    · rw [ite_eq_left hp]
      exact ⟨fun _ => ⟨i, Nat.le_refl i, hlt, hp⟩, fun _ => rfl⟩
    · rw [ite_eq_right hp, anyLtGo_iff n p (i + 1)]
      constructor
      · rintro ⟨k, hle, hkl, hk⟩
        exact ⟨k, Nat.le_of_lt hle, hkl, hk⟩
      · rintro ⟨k, hle, hkl, hk⟩
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
        · exact absurd hk hp
        · exact ⟨k, hlt', hkl, hk⟩
  · rename_i hge
    constructor
    · intro h; cases h
    · rintro ⟨k, _, hkl, _⟩; omega
termination_by n - i

private theorem anyLt_eq (n : Nat) (p : Nat → Bool) :
    Lower.NativeKernel.anyLt n p = (List.finRange n).any (fun i : Fin n => p i.val) := by
  rw [Bool.eq_iff_iff, Lower.NativeKernel.anyLt, anyLtGo_iff, List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk, hpk⟩; exact ⟨⟨k, hk⟩, List.mem_finRange _, hpk⟩
  · rintro ⟨i, _, hpi⟩; exact ⟨i.val, Nat.zero_le _, i.isLt, hpi⟩

private theorem all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private theorem any_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private def tripleIdxAux (t : Triple) (i : Nat) : List Triple → Option Nat
  | [] => none
  | x :: xs => if x == t then some i else tripleIdxAux t (i + 1) xs

private theorem tripleIdxAux_eq_some {t : Triple} {i : Nat} {l : List Triple} {k : Nat}
    (h : tripleIdxAux t i l = some k) : i ≤ k ∧ k - i < l.length ∧ l[k - i]? = some t := by
  induction l generalizing i with
  | nil => simp [tripleIdxAux] at h
  | cons x xs ih =>
    unfold tripleIdxAux at h
    by_cases hx : (x == t) = true
    · rw [ite_eq_left hx, Option.some.injEq] at h
      subst h
      simp [beq_iff_eq.mp hx]
    · rw [ite_eq_right hx] at h
      obtain ⟨hle, hlt, hget⟩ := ih h
      have heq : k - i = (k - (i + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [heq, List.getElem?_cons_succ]
      exact hget

private def collectTripleIdxs (l : List Triple) : List Triple → Option (List Nat)
  | [] => some []
  | f :: fs => do
    let idx ← tripleIdxAux f 0 l
    let rest ← collectTripleIdxs l fs
    return idx :: rest

private theorem collectTripleIdxs_eq_some {l fs : List Triple} {idxs : List Nat}
    (h : collectTripleIdxs l fs = some idxs) :
    (∀ f ∈ fs, ∃ k ∈ idxs, k < l.length ∧ l.getD k (0, 0, 0) = f) ∧
    (∀ k ∈ idxs, k < l.length ∧ l.getD k (0, 0, 0) ∈ fs) := by
  induction fs generalizing idxs with
  | nil =>
    simp only [collectTripleIdxs, Option.some.injEq] at h
    subst h
    simp
  | cons f rest ih =>
    unfold collectTripleIdxs at h
    cases hi : tripleIdxAux f 0 l with
    | none => simp [hi] at h
    | some idx =>
      rw [hi] at h
      dsimp only [bind, Option.bind] at h
      cases hr : collectTripleIdxs l rest with
      | none => simp [hr] at h
      | some rs =>
        rw [hr] at h
        change some (idx :: rs) = some idxs at h
        cases h
        obtain ⟨_, hlt, hget⟩ := tripleIdxAux_eq_some hi
        simp only [Nat.sub_zero] at hlt hget
        have hgetD : l.getD idx (0, 0, 0) = f := by
          rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
        obtain ⟨hf, hk⟩ := ih hr
        constructor
        · intro f' hf'
          rcases List.mem_cons.mp hf' with rfl | hf''
          · exact ⟨idx, List.mem_cons_self, hlt, hgetD⟩
          · obtain ⟨k, hkr, hklt, hkget⟩ := hf f' hf''
            exact ⟨k, List.mem_cons_of_mem idx hkr, hklt, hkget⟩
        · intro k hk'
          rcases List.mem_cons.mp hk' with rfl | hk''
          · exact ⟨hlt, hgetD ▸ List.mem_cons_self⟩
          · obtain ⟨hklt, hmem⟩ := hk k hk''
            exact ⟨hklt, List.mem_cons_of_mem f hmem⟩

private theorem foldl_or_testBit (l : List Nat) (acc k : Nat) :
    (l.foldl (fun m i => m ||| (1 <<< i)) acc).testBit k = (acc.testBit k || decide (k ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, List.mem_cons]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    tauto

private def srcMaskAux (fs : List Triple) : Option Nat :=
  (collectTripleIdxs candidates fs).map (·.foldl (fun m i => m ||| (1 <<< i)) 0)

private def ffMask (ff : Finset Triple) : Nat :=
  (List.range candidates.length).foldl
    (fun m i => if candidates.getD i (0, 0, 0) ∈ ff then m ||| (1 <<< i) else m) 0

private theorem ffMaskLoop_testBit (ff : Finset Triple) (n k : Nat) :
    ((List.range n).foldl
      (fun m i => if candidates.getD i (0, 0, 0) ∈ ff then m ||| (1 <<< i) else m) 0).testBit k =
      decide (k < n ∧ candidates.getD k (0, 0, 0) ∈ ff) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hmem : candidates.getD n (0, 0, 0) ∈ ff
    · rw [ite_eq_left hmem, Nat.testBit_or, ih, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hlt, hf⟩ | hkn)
        · exact ⟨Nat.lt_succ_of_lt hlt, hf⟩
        · subst hkn; exact ⟨Nat.lt_succ_self _, hmem⟩
      · rintro ⟨hlt, hf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact Or.inl ⟨hlt', hf⟩
        · exact Or.inr rfl
    · rw [ite_eq_right hmem, ih, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hlt, hf⟩; exact ⟨Nat.lt_succ_of_lt hlt, hf⟩
      · rintro ⟨hlt, hf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact ⟨hlt', hf⟩
        · exact absurd hf hmem

private theorem srcMask_subset_iff {fs : List Triple} {sm : Nat}
    (hsm : srcMaskAux fs = some sm) (ff : Finset Triple) :
    ((sm &&& ffMask ff) == sm) = decide (∀ f ∈ fs, f ∈ ff) := by
  unfold srcMaskAux at hsm
  cases hc : collectTripleIdxs candidates fs with
  | none => simp [hc] at hsm
  | some idxs =>
    rw [hc, Option.map_some, Option.some.injEq] at hsm
    subst hsm
    obtain ⟨hf_to_k, hk_to_f⟩ := collectTripleIdxs_eq_some hc
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    set sm := idxs.foldl (fun m i => m ||| (1 <<< i)) 0
    have hsm_bit (k : Nat) : sm.testBit k = decide (k ∈ idxs) := by
      simp only [sm, foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
    constructor
    · intro heq f hf
      obtain ⟨k, hk_in, hk_lt, hgetD⟩ := hf_to_k f hf
      have htb := congrArg (fun n => n.testBit k) heq
      have hsmk : sm.testBit k = true := by rw [hsm_bit]; exact decide_eq_true hk_in
      rw [Nat.testBit_and, hsmk, Bool.true_and] at htb
      have hffk : (ffMask ff).testBit k = true := htb
      rw [ffMask, ffMaskLoop_testBit, decide_eq_true_eq, hgetD] at hffk
      exact hffk.2
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases hsk : sm.testBit k
      · simp
      · have hk_in : k ∈ idxs := by
          have := hsk; rw [hsm_bit, decide_eq_true_eq] at this; exact this
        obtain ⟨hk_lt, hk_mem⟩ := hk_to_f k hk_in
        have hffk : (ffMask ff).testBit k = true := by
          rw [ffMask, ffMaskLoop_testBit, decide_eq_true_eq]
          exact ⟨hk_lt, hall _ hk_mem⟩
        simp [hffk]

private def addWordBucket (m : Std.HashMap Nat (List (Nat × Nat) × List Info)) (s : Info) :
    Std.HashMap Nat (List (Nat × Nat) × List Info) :=
  let w := DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key
  if (s.source.faces.map corners).Nodup then
    let cur := m.getD w ([], [])
    match srcMaskAux s.source.faces with
    | some sm => m.insert w ((s.source.fee, sm) :: cur.1, cur.2)
    | none => m.insert w (cur.1, s :: cur.2)
  else m

private def wordBuckets : Std.HashMap Nat (List (Nat × Nat) × List Info) :=
  Evidence.TenEvidence.Catalog.items.foldl addWordBucket ∅

private theorem wordBuckets_spec (w : Nat) :
    let bucket := wordBuckets.getD w ([], [])
    ∀ mDeg ff,
      (bucket.1.any (fun p => decide (p.1 ≤ DiskCovering.N28.Lower.B17.StarLoss.units mDeg) && ((p.2 &&& ffMask ff) == p.2)) ||
       bucket.2.any (affordable mDeg ff)) =
      (Evidence.TenEvidence.Catalog.items.filter (fun p => DiskCovering.N28.Lower.B17.K10.TenEvidence.word p.key == w)).any (affordable mDeg ff) := by
  let evalB (mDeg : Nat) (ff : Finset Triple) (b : List (Nat × Nat) × List Info) : Bool :=
    b.1.any (fun p => decide (p.1 ≤ DiskCovering.N28.Lower.B17.StarLoss.units mDeg) && ((p.2 &&& ffMask ff) == p.2)) ||
      b.2.any (affordable mDeg ff)
  have hstep : ∀ (m0 : Std.HashMap Nat (List (Nat × Nat) × List Info)) (s : Info)
      (u mDeg : Nat) (ff : Finset Triple),
      evalB mDeg ff ((addWordBucket m0 s).getD u ([], [])) =
        ((if DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key == u then affordable mDeg ff s else false) ||
          evalB mDeg ff (m0.getD u ([], []))) := by
    intro m0 s u mDeg ff
    unfold addWordBucket evalB
    by_cases hnd : (s.source.faces.map corners).Nodup
    · rw [ite_eq_left hnd]
      dsimp only
      cases hsm : srcMaskAux s.source.faces with
      | none =>
        dsimp only
        by_cases hkey : (DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key == u) = true
        · rw [ite_eq_left hkey, beq_iff_eq.mp hkey, Std.HashMap.getD_insert, beq_self_eq_true,
            ite_eq_left rfl, List.any_cons, ← Bool.or_assoc,
            Bool.or_comm ((m0.getD u ([], [])).1.any _) (affordable mDeg ff s), Bool.or_assoc]
        · rw [ite_eq_right hkey, Std.HashMap.getD_insert, ite_eq_right hkey, Bool.false_or]
      | some sm =>
        dsimp only
        by_cases hkey : (DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key == u) = true
        · have haff : (decide (s.source.fee ≤ DiskCovering.N28.Lower.B17.StarLoss.units mDeg) && ((sm &&& ffMask ff) == sm)) =
              affordable mDeg ff s := by
            rw [srcMask_subset_iff hsm ff]
            unfold affordable
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq, hnd, true_and]
          rw [ite_eq_left hkey, beq_iff_eq.mp hkey, Std.HashMap.getD_insert, beq_self_eq_true,
            ite_eq_left rfl, List.any_cons, haff, Bool.or_assoc]
        · rw [ite_eq_right hkey, Std.HashMap.getD_insert, ite_eq_right hkey, Bool.false_or]
    · rw [ite_eq_right hnd]
      have haff_f : affordable mDeg ff s = false := by
        unfold affordable
        exact decide_eq_false (fun h => hnd h.2.1)
      rw [haff_f]
      by_cases hkey : (DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key == u) = true
      · rw [ite_eq_left hkey, Bool.false_or]
      · rw [ite_eq_right hkey, Bool.false_or]
  have hfold : ∀ (items : List Info) (m0 : Std.HashMap Nat (List (Nat × Nat) × List Info))
      (u mDeg : Nat) (ff : Finset Triple),
      evalB mDeg ff ((items.foldl addWordBucket m0).getD u ([], [])) =
        ((items.filter (fun p => DiskCovering.N28.Lower.B17.K10.TenEvidence.word p.key == u)).any (affordable mDeg ff) ||
          evalB mDeg ff (m0.getD u ([], []))) := by
    intro items
    induction items with
    | nil => intro m0 u mDeg ff; rfl
    | cons s rest ih =>
      intro m0 u mDeg ff
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih (addWordBucket m0 s) u mDeg ff, hstep m0 s u mDeg ff]
      by_cases hkey : (DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key == u) = true
      · rw [ite_eq_left hkey, ite_eq_left hkey, List.any_cons, ← Bool.or_assoc,
          Bool.or_comm _ (affordable mDeg ff s)]
      · rw [ite_eq_right hkey, ite_eq_right hkey, Bool.false_or]
  dsimp only
  intro mDeg ff
  have hres := hfold Evidence.TenEvidence.Catalog.items ∅ w mDeg ff
  have hempty : evalB mDeg ff ((∅ : Std.HashMap Nat (List (Nat × Nat) × List Info)).getD w ([], [])) = false := by
    simp [evalB]
  rw [hempty, Bool.or_false] at hres
  exact hres

private def viewsArr : Array View := views.toArray
private def viewsM : Array Nat := viewsArr.map View.m
private def viewsCap : Array Nat := viewsArr.map fun v => DiskCovering.N28.Lower.B17.StarLoss.units v.m

private def viewsDeg : Array Nat :=
  Array.ofFn fun idx : Fin (viewsArr.size * 10) =>
    viewsArr[idx.val / 10].shellDeg[idx.val % 10]

private def viewsMasks : Array Nat :=
  Array.ofFn fun idx : Fin (viewsArr.size * 20) =>
    match viewsArr[idx.val / 20].faces[idx.val % 20]? with
    | some ff => ffMask ff
    | none => 0

private def maxViewM : Nat := viewsArr.foldl (fun acc v => max acc v.m) 0

private theorem views_faces_size : ∀ v ∈ views, v.faces.size = 20 := by
  intro v hv
  unfold views at hv
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hv
  obtain ⟨⟨b, r, t⟩, _, rfl⟩ := Option.map_eq_some_iff.mp he
  simp [view]

private theorem viewsDeg_getD (vi : Nat) (hvi : vi < viewsArr.size) (i : Fin 10) :
    viewsDeg.getD (vi * 10 + i.val) 0 = viewsArr[vi].shellDeg[i.val] := by
  have hlt : vi * 10 + i.val < viewsArr.size * 10 :=
    calc vi * 10 + i.val < vi * 10 + 10 := Nat.add_lt_add_left i.isLt _
      _ = (vi + 1) * 10 := by ring
      _ ≤ viewsArr.size * 10 := Nat.mul_le_mul_right 10 hvi
  have hdiv : (vi * 10 + i.val) / 10 = vi := by
    rw [show vi * 10 + i.val = i.val + 10 * vi by ring,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (vi * 10 + i.val) % 10 = i.val := by
    rw [show vi * 10 + i.val = i.val + 10 * vi by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  rw [viewsDeg, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
  dsimp only
  simp_rw [hdiv, hmod]

private theorem viewsMasks_getD (vi : Nat) (hvi : vi < viewsArr.size) (n : Nat) (hn : n < 20) :
    viewsMasks.getD (vi * 20 + n) 0 =
      match viewsArr[vi].faces[n]? with | some ff => ffMask ff | none => 0 := by
  have hlt : vi * 20 + n < viewsArr.size * 20 :=
    calc vi * 20 + n < vi * 20 + 20 := Nat.add_lt_add_left hn _
      _ = (vi + 1) * 20 := by ring
      _ ≤ viewsArr.size * 20 := Nat.mul_le_mul_right 20 hvi
  have hdiv : (vi * 20 + n) / 20 = vi := by
    rw [show vi * 20 + n = n + 20 * vi by ring,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hn, Nat.zero_add]
  have hmod : (vi * 20 + n) % 20 = n := by
    rw [show vi * 20 + n = n + 20 * vi by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  rw [viewsMasks, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
  dsimp only
  simp_rw [hdiv, hmod]

private theorem le_maxViewM (vi : Fin viewsArr.size) : viewsArr[vi.val].m ≤ maxViewM := by
  have hfold : ∀ (l : List View) (acc : Nat),
      acc ≤ l.foldl (fun a v => max a v.m) acc ∧
      ∀ v ∈ l, v.m ≤ l.foldl (fun a v => max a v.m) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc x.m)
      constructor
      · exact Nat.le_trans (Nat.le_max_left _ _) h1
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 v hv'
  have hmem : viewsArr[vi.val] ∈ viewsArr.toList := Array.getElem_mem_toList vi.isLt
  have hres := (hfold viewsArr.toList 0).2 viewsArr[vi.val] hmem
  simpa only [maxViewM, Array.foldl_toList] using hres

private theorem anyLt_bucket_eq (b1 : List (Nat × Nat)) (cap mff : Nat) :
    Lower.NativeKernel.anyLt b1.toArray.size (fun si =>
      decide ((b1.toArray.map Prod.fst).getD si 0 ≤ cap) &&
        (((b1.toArray.map Prod.snd).getD si 0 &&& mff) ==
          (b1.toArray.map Prod.snd).getD si 0)) =
    b1.any (fun p => decide (p.1 ≤ cap) && ((p.2 &&& mff) == p.2)) := by
  have hsz : b1.toArray.size = b1.length := List.size_toArray
  rw [anyLt_eq, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  have helem (si : Fin b1.toArray.size) :
      (decide ((b1.toArray.map Prod.fst).getD si.val 0 ≤ cap) &&
        (((b1.toArray.map Prod.snd).getD si.val 0 &&& mff) ==
          (b1.toArray.map Prod.snd).getD si.val 0)) =
      (decide (b1[si.val].1 ≤ cap) && ((b1[si.val].2 &&& mff) == b1[si.val].2)) := by
    have hlt : si.val < b1.length := hsz ▸ si.isLt
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_map, Array.getElem?_eq_getElem si.isLt, Option.map_some, Option.map_some,
      Option.getD_some, Option.getD_some]
    rfl
  constructor
  · rintro ⟨si, _, hsi⟩
    rw [helem si] at hsi
    exact ⟨b1[si.val], List.getElem_mem (hsz ▸ si.isLt), hsi⟩
  · rintro ⟨p, hp, hpok⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    refine ⟨⟨i, hsz.symm ▸ hi⟩, List.mem_finRange _, ?_⟩
    rw [helem ⟨i, hsz.symm ▸ hi⟩]
    exact hpok

@[no_expose] def checkedCached (w : Nat) : Bool :=
  let bucket := wordBuckets.getD w ([], [])
  if bucket.2.isEmpty then
    let digitsArr : Array Nat := Array.ofFn fun i : Fin 10 => digits w i
    let symsArr : Array Nat := ((List.range 20).filter (fixedWord w)).toArray
    let degReject : Array Bool := Array.ofFn fun m : Fin (maxViewM + 1) =>
      Shell.TenShell.DegreeGate.rejected w m.val
    let srcArr := bucket.1.toArray
    let srcFees := srcArr.map Prod.fst
    let srcMasks := srcArr.map Prod.snd
    Lower.NativeKernel.checkK10CoverageWord viewsM viewsCap viewsDeg viewsMasks
      degReject digitsArr symsArr srcFees srcMasks
  else checked w

@[csimp] theorem checked_eq_cached : checked = checkedCached := by
  funext w
  unfold checkedCached
  dsimp only
  cases hfb : (wordBuckets.getD w ([], [])).2.isEmpty
  · rfl
  · rw [ite_eq_left (by simp)]
    have hfb_nil : (wordBuckets.getD w ([], [])).2 = [] := by
      simpa [List.isEmpty_iff] using hfb
    unfold checked Lower.NativeKernel.checkK10CoverageWord
    dsimp only
    rw [allLt_eq]
    have hviews_all : views.all (accepted w (Evidence.TenEvidence.Catalog.items.filter fun p => DiskCovering.N28.Lower.B17.K10.TenEvidence.word p.key == w)
          ((List.range 20).filter (fixedWord w))) =
        (List.finRange viewsArr.size).all fun vi : Fin viewsArr.size =>
          accepted w (Evidence.TenEvidence.Catalog.items.filter fun p => DiskCovering.N28.Lower.B17.K10.TenEvidence.word p.key == w)
            ((List.range 20).filter (fixedWord w)) viewsArr[vi.val] := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro h vi _
        exact h viewsArr[vi.val] (by simp [viewsArr])
      · intro h v hv
        have hv' : v ∈ viewsArr.toList := by simpa [viewsArr] using hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
        exact h ⟨i, hi⟩ (List.mem_finRange _)
    have hszM : viewsM.size = viewsArr.size := Array.size_map
    rw [hviews_all, hszM]
    apply all_congr
    intro vi _
    unfold accepted
    have hdeg_eq : (Lower.NativeKernel.anyLt 10 fun i =>
          decide (viewsDeg.getD (vi.val * 10 + i) 0 +
            (Array.ofFn fun i : Fin 10 => digits w i).getD i 0 + 1 < 4)) =
        (List.finRange 10).any (fun i => decide (viewsArr[vi.val].shellDeg[i.val] + digits w i + 1 < 4)) := by
      rw [anyLt_eq]
      apply any_congr
      intro i _
      rw [viewsDeg_getD vi.val vi.isLt i, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        dite_eq_left i.isLt, Option.getD_some]
    have hrej_eq : (Array.ofFn fun m : Fin (maxViewM + 1) => Shell.TenShell.DegreeGate.rejected w m.val).getD
          (viewsM.getD vi.val 0) false =
        Shell.TenShell.DegreeGate.rejected w viewsArr[vi.val].m := by
      have hm_lt : viewsArr[vi.val].m < maxViewM + 1 := Nat.lt_succ_of_le (le_maxViewM vi)
      have hvm : viewsM.getD vi.val 0 = viewsArr[vi.val].m := by
        simp only [viewsM, Array.getD_eq_getD_getElem?, Array.getElem?_map,
          Array.getElem?_eq_getElem vi.isLt, Option.map_some, Option.getD_some]
      rw [hvm, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hm_lt, Option.getD_some]
    have hsym_eq : (((List.range 20).filter (fixedWord w)).toArray.any fun n =>
          Lower.NativeKernel.anyLt ((wordBuckets.getD w ([], [])).1.toArray.map Prod.fst).size fun si =>
            decide (((wordBuckets.getD w ([], [])).1.toArray.map Prod.fst).getD si 0 ≤
                viewsCap.getD vi.val 0) &&
              ((((wordBuckets.getD w ([], [])).1.toArray.map Prod.snd).getD si 0 &&&
                  viewsMasks.getD (vi.val * 20 + n) 0) ==
                ((wordBuckets.getD w ([], [])).1.toArray.map Prod.snd).getD si 0)) =
        ((List.range 20).filter (fixedWord w)).any (fun n =>
          viewsArr[vi.val].faces[n]?.any fun ff =>
            (Evidence.TenEvidence.Catalog.items.filter (fun p => DiskCovering.N28.Lower.B17.K10.TenEvidence.word p.key == w)).any
              (affordable viewsArr[vi.val].m ff)) := by
      rw [List.any_toArray]
      apply any_congr
      intro n hn
      rw [Array.size_map]
      have hn_lt : n < 20 := List.mem_range.mp (List.mem_filter.mp hn).1
      have hfsz : viewsArr[vi.val].faces.size = 20 :=
        views_faces_size viewsArr[vi.val] (by simp [viewsArr])
      have hn_f : n < viewsArr[vi.val].faces.size := hfsz ▸ hn_lt
      have hget_f : viewsArr[vi.val].faces[n]? = some viewsArr[vi.val].faces[n] :=
        Array.getElem?_eq_getElem hn_f
      rw [hget_f, Option.any_some, viewsMasks_getD vi.val vi.isLt n hn_lt, hget_f]
      dsimp only
      set ff := viewsArr[vi.val].faces[n]
      have hcap : viewsCap.getD vi.val 0 = DiskCovering.N28.Lower.B17.StarLoss.units viewsArr[vi.val].m := by
        simp only [viewsCap, Array.getD_eq_getD_getElem?, Array.getElem?_map,
          Array.getElem?_eq_getElem vi.isLt, Option.map_some, Option.getD_some]
      rw [hcap, anyLt_bucket_eq, ← wordBuckets_spec w viewsArr[vi.val].m ff, hfb_nil,
        List.any_nil, Bool.or_false]
    rw [hdeg_eq, hrej_eq, hsym_eq]

private theorem member {X : Finset Tile} (validX : valid TenBodies.Original.bodies TenBodies.Original.moves X=true) :
    view X∈views := by
  have inMap : code X∈TenBodies.Original.moves := by
    apply Std.HashMap.mem_iff_isSome_getElem?.mpr
    cases get:TenBodies.Original.moves[code X]? with
    | none => simp [valid,lookup,lookupKey,get] at validX
    | some n => rfl
  obtain ⟨entry,hm,id⟩:=List.mem_map.mp
    (List.contains_iff_mem.mp (Std.HashMap.mem_ofList.mp inMap))
  apply List.mem_filterMap.mpr
  refine ⟨entry,hm,?_⟩
  rw [id]
  cases s:lookupKey TenBodies.Original.bodies TenBodies.Original.moves (code X) with
  | none => simp [valid,lookup,s] at validX
  | some a =>
    obtain ⟨b,r,t⟩:=a
    have eq : image b r t=X := by simpa [valid,lookup,s] using validX
    simp [eq]

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {rev : Bool} (S : Reading 10 A.rim.size rev) (D : deepSites d={A.root.val})

include D in
theorem excludes (hb : C.count=17) (hk : A.rim.size=10) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (span : ∀ i,A.advance i≤3) (w : Nat) (hw : w=appendDigits "" (Classification.AnnularReading.word A S))
    (hm : w∈Shell.TenShell.Census.residual) (ok : checked w=true)
    (deg : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8) : False := by
  let X := (Classification.OneDeepPatch.chart S D).patch
  have Q := DiskCovering.N28.Lower.B17.K10.TenChart.full S D hb
  have nodeDegree : Classification.OneDeepPatch.internal X 10=(neighbors d A.root.val).card := DiskCovering.N28.Lower.B17.K10.TenChart.degree S D
  have geom := DiskCovering.N28.Lower.B17.K10.TenBodies.actual TenBodies.Original.bodies TenBodies.Original.moves TenBodies.Original.exhaustive hb hk hu hn deg S D
  have h := List.all_eq_true.mp ok (view X) (member geom.1)
  have digit (i : Fin 10) : digits w i=A.advance (S.map i) := by
    rw [digits,hw]
    apply Classification.WordKey.of_digits (fun i:Fin 10=>A.advance (S.map i))
    intro j
    have bound := span (S.map j)
    omega
  rcases Bool.or_eq_true_iff.mp h with previous|localHit
  · rcases Bool.or_eq_true_iff.mp previous with low|fee
    · obtain ⟨i,_,bad⟩ := List.any_eq_true.mp low
      have bound := DiskCovering.N28.Lower.B17.K10.TenSymmetry.shell_degree S D Q hp i
      have cut : Classification.OneDeepPatch.internal X (DiskCovering.N28.Lower.B17.K10.TenChart.shell i)+digits w i+1<4 := by
        simpa only [view,Vector.getElem_ofFn] using of_decide_eq_true bad
      rw [digit] at cut
      change 4 ≤ Classification.OneDeepPatch.internal X (DiskCovering.N28.Lower.B17.K10.TenChart.shell i)+A.advance (S.map i)+1 at bound
      omega
    · have hz : A.root.val∈deepSites d := by simp [D]
      have no := Shell.TenShell.DegreeGate.physical A S hb Q ho hn hu.le span (hw ▸ hm) hz deg.1 deg.2
      change Shell.TenShell.DegreeGate.rejected w (Classification.OneDeepPatch.internal X 10)=true at fee
      rw [hw,nodeDegree,no] at fee
      contradiction
  obtain ⟨n,hnmem,ap⟩ := List.any_eq_true.mp localHit
  have nlt : n<20 := List.mem_range.mp (List.mem_filter.mp hnmem).1
  have sym : ∀ i:Fin 10,digits w (DiskCovering.N28.Lower.B17.K10.TenSymmetry.perm (isReflection n) (offset n) i)=digits w i :=
    of_decide_eq_true (List.mem_filter.mp hnmem).2
  have index : (view X).faces[n]?=some (visible (moved X n)) := by simp [view,nlt]
  rw [index,Option.any_some] at ap
  obtain ⟨s,hs,possible⟩ := List.any_eq_true.mp ap
  obtain ⟨hs',key⟩ := List.mem_filter.mp hs
  have sw : DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key=w := beq_iff_eq.mp key
  have cert := Evidence.TenEvidence.Catalog.paid hs'
  obtain ⟨r,positive,shape⟩ := cert
  obtain ⟨fee,nd,faces⟩ := of_decide_eq_true (p:=(s.source.fee≤DiskCovering.N28.Lower.B17.StarLoss.units (Classification.OneDeepPatch.internal X 10)) ∧
    (s.source.faces.map corners).Nodup ∧ ∀ f∈s.source.faces,f∈visible (moved X n)) possible
  let R := DiskCovering.N28.Lower.B17.K10.TenSymmetry.read S (isReflection n) (offset n)
  have rel : (Classification.OneDeepPatch.chart R D).patch=moved X n := DiskCovering.N28.Lower.B17.K10.TenSymmetry.patch S D _ _
  have uses : usable (Classification.OneDeepPatch.chart R D).patch (spec s.source) := by
    refine ⟨nd,fun f hf => ?_⟩
    have inFaces := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (faces f hf))).2
    rw [rel]
    exact inFaces
  have ds : digits (DiskCovering.N28.Lower.B17.K10.TenEvidence.word s.key)=fun i=>A.advance (R.map i) := by
    funext i
    rw [sw,←sym i,digit]
    rfl
  rw [ds] at shape
  have B := (DiskCovering.N28.Lower.B17.K10.TenBodies.actual TenBodies.Original.bodies TenBodies.Original.moves TenBodies.Original.exhaustive hb hk hu hn deg R D).2
  obtain ⟨O,H⟩ := actual_faces A R hb (by decide) Q ho
  rw [nodeDegree] at fee
  have price : (spec s.source).saving≤DiskCovering.N28.Lower.B17.K10.TenPortBudget.saved (neighbors d A.root.val).card := by
    change (s.source.fee:ℚ)/10000≤(DiskCovering.N28.Lower.B17.StarLoss.units (neighbors d A.root.val).card:ℚ)/10000
    exact div_le_div_of_nonneg_right (by exact_mod_cast fee) (by norm_num)
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes r positive (assignment R O D (spec s.source))
    (fun q hq=>paid R O D (spec s.source) hb hk hu hn hp H deg B uses price q (List.all_eq_true.mp shape q hq))

end
end DiskCovering.N28.Lower.B17.K10.TenCoverage
