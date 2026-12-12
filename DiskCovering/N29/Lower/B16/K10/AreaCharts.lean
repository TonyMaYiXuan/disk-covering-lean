module

public import DiskCovering.N29.Lower.B16.K10.RadialPrices
meta import DiskCovering.N29.Lower.B16.K10.RadialPrices

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes boundary rim cancel)
open Fin.NatCast

def wholeWord (g : Shell → Nat) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) : List Nat :=
  List.ofFn fun j => g (pose x f a j)

def boundaryChain (w : List Nat) :=
  (((outerTriangles w).flatMap boundary ++ (innerTriangles w).flatMap boundary) ++
    rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (k:=10)) false) ++ rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=10)) true

def areaStamp (g : Shell → Nat) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) (word : List Nat) : Prop :=
  let all := wholeWord g x f a
  let sh := pose x f a
  let b := flip x f
  let o := shift g (sh 0) b
  all.sum = 16 ∧ all.length = 10 ∧ word.sum ≤ 16 ∧ word.length ≤ 10 ∧
  (outerTriangles all).take word.sum = outerTriangles word ∧
  (innerTriangles all).take word.length = innerTriangles word ∧
  indexedApices g sh b o all ∧ cancel (boundaryChain all) [] = [] ∧
  ∀ t ∈ outerTriangles all ++ innerTriangles all, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns g ((nodes t).image (fromSite sh o b))

instance (g x f a word) : Decidable (areaStamp g x f a word) := by unfold areaStamp; infer_instance

def allFees (row : Row) : Bool := row.groups.tail.all fun g =>
  isRadial g.1 || isAffine row.word g.1 || isArea row.word g.1

def testArea (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => false
    | some row => if row.kind < 2 then allFees row && decide (∀ (f : Bool) (a : Shell),
        areaStamp (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a) x f a row.word)
      else true

private theorem raw_oldShell (g : Shell → Nat) (f : Bool) (a j : Shell) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a j) = g j := by
  cases f <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]

private theorem oldShell_false_zero (j : Shell) : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false 0 j = j := by
  simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]

private theorem pose_eq_oldShell (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a j : Shell) :
    pose x f a j = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a (pose x false 0 j) := by
  simp [pose, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]

private theorem wholeWord_raw (g : Shell → Nat) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) :
    wholeWord (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) x f a = wholeWord g x false 0 := by
  unfold wholeWord
  congr 1; funext j
  rw [pose_eq_oldShell, raw_oldShell, pose, oldShell_false_zero]

private theorem sum_raw (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16) (f : Bool) (a : Shell) :
    (∑ j : Shell, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a j) = 16 := by
  have h : (fun j : Shell => DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a j) = fun j => g (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a f j) := by
    funext j; cases f <;> rfl
  rw [h, Equiv.sum_comp (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a f) g, hsum]

private theorem startAt_cast_succ (h : Shell → Nat) (hsum : (∑ j : Shell, h j) = 16) (u : Shell) :
    ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt h (u + 1).val : Nat) : Hand) =
      ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt h u.val : Nat) : Hand) + (h u : Hand) := by
  have huCast : ((u.val : Nat) : Shell) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
  by_cases hlt : u.val + 1 < 10
  · have hv : (u + 1).val = u.val + 1 := by
      change (u.val + 1) % 10 = u.val + 1
      exact Nat.mod_eq_of_lt hlt
    rw [hv, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.sum_range_succ, huCast, Nat.cast_add]; rfl
  · have hu9 : u.val = 9 := by have := u.isLt; omega
    have hv : (u + 1).val = 0 := by
      change (u.val + 1) % 10 = 0; omega
    have h10 : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt h u.val + h u = 16 := by
      have htot : (∑ i ∈ Finset.range 10, h (i : Shell)) = ∑ j : Shell, h j := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => h (k : Shell))]
        apply Finset.sum_congr rfl
        intro j _; exact congrArg h (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      have hrange : Finset.range 10 = Finset.range (u.val + 1) := by rw [hu9]
      rw [hrange, Finset.sum_range_succ, huCast] at htot
      rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt, ← hsum, ← htot]
    rw [hv, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      ← Nat.cast_add, h10]; rfl

private theorem start_raw_false (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16) (a z : Shell) :
    ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g false a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a z).val : Nat) : Hand) =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g false a + ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g z.val : Nat) : Hand) := by
  rcases z with ⟨k, hk⟩
  induction k with
  | zero =>
    change ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g false a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a 0).val : Nat) : Hand) =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g false a + ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g 0 : Nat) : Hand)
    simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt]
  | succ k ih =>
    let u : Shell := ⟨k, by omega⟩
    have hu1 : (⟨k + 1, hk⟩ : Shell) = u + 1 := by
      apply Fin.ext; change k + 1 = (k + 1) % 10; exact (Nat.mod_eq_of_lt hk).symm
    have hsh : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a (u + 1) = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a u + 1 := by
      simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]; abel
    rw [hu1, hsh, startAt_cast_succ (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g false a) (sum_raw g hsum false a),
      startAt_cast_succ g hsum u, raw_oldShell, ih (by omega)]
    abel

private theorem start_raw_true (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16) (a z : Shell) :
    ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a z).val : Nat) : Hand) + (g z : Hand) =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g z.val : Nat) : Hand) := by
  rcases z with ⟨k, hk⟩
  induction k with
  | zero =>
    change ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a 0).val : Nat) : Hand) + (g 0 : Hand) =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g 0 : Nat) : Hand)
    simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt, raw_oldShell]
  | succ k ih =>
    let u : Shell := ⟨k, by omega⟩
    have hu1 : (⟨k + 1, hk⟩ : Shell) = u + 1 := by
      apply Fin.ext; change k + 1 = (k + 1) % 10; exact (Nat.mod_eq_of_lt hk).symm
    have hsh : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (u + 1) + 1 = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a u := by
      simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]; abel
    have hstep := startAt_cast_succ (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (sum_raw g hsum true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (u + 1))
    rw [hsh, raw_oldShell] at hstep
    have hprev := ih (by omega)
    rw [hu1, startAt_cast_succ g hsum u]
    rw [hstep] at hprev
    have hcancel :
        ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (u + 1)).val : Nat) : Hand) +
          (g (u + 1) : Hand) + (g u : Hand) =
        DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g u.val : Nat) : Hand) := hprev
    calc ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (u + 1)).val : Nat) : Hand) + (g (u + 1) : Hand)
      _ = (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (u + 1)).val : Nat) : Hand) +
            (g (u + 1) : Hand) + (g u : Hand)) - (g u : Hand) := by abel
      _ = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g u.val : Nat) : Hand) - (g u : Hand) := by rw [hcancel]
      _ = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g u.val : Nat) : Hand) + (g u : Hand)) := by abel

private theorem shift_raw (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16)
    (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) :
    shift (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (pose x f a 0) (flip x f) =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g f a) f (shift g (pose x false 0 0) x.flip) := by
  unfold shift flip
  rw [pose_eq_oldShell, raw_oldShell]
  cases f <;> cases hx : x.flip
  · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, start_raw_false g hsum]
  · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, start_raw_false g hsum, add_assoc]
  · simp only [Bool.xor_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, Nat.cast_add, add_zero]
    exact start_raw_true g hsum a (pose x false 0 0)
  · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      add_zero, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, Nat.cast_add]
    have h := start_raw_true g hsum a (pose x false 0 0)
    calc ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (pose x false 0 0)).val : Nat) : Hand)
      _ = (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (pose x false 0 0)).val : Nat) : Hand) +
            (g (pose x false 0 0) : Hand)) - (g (pose x false 0 0) : Hand) := by abel
      _ = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g (pose x false 0 0).val : Nat) : Hand) -
            (g (pose x false 0 0) : Hand) := by rw [h]
      _ = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g (pose x false 0 0).val : Nat) : Hand) +
            (g (pose x false 0 0) : Hand)) := by abel

private theorem oldOwner_comp (s o₀ : Hand) (f b₀ : Bool) (i : Hand) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s f o₀) (Bool.xor b₀ f) i =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s f (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner o₀ b₀ i) := by
  cases f <;> cases b₀ <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner] <;> abel

private theorem fromSite_raw (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16)
    (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) (v : Site) :
    fromSite (pose x f a) (shift (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (pose x f a 0) (flip x f)) (flip x f) v =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite g f a (fromSite (pose x false 0) (shift g (pose x false 0 0) x.flip) x.flip v) := by
  rw [shift_raw g hsum]
  by_cases hv : v.val < 10
  · simp only [fromSite, hv, ↓reduceDIte, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite, Fin.is_lt, Fin.eta]
    rw [pose_eq_oldShell]
  · simp only [fromSite, hv, ↓reduceDIte, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite,
      show ¬(10 + (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (shift g (pose x false 0 0) x.flip) x.flip ⟨v.val - 10, by omega⟩).val < 10) by omega,
      Nat.add_sub_cancel_left, Fin.eta]
    apply Fin.ext
    dsimp only
    congr 1
    exact congrArg Fin.val (oldOwner_comp _ _ f x.flip _)

private theorem oldSite_shell (g : Shell → Nat) (f : Bool) (a j : Shell) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite g f a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j) = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a j) := by
  simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite, j.isLt]

private theorem oldSite_owner (g : Shell → Nat) (f : Bool) (a : Shell) (i : Hand) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite g f a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite i) = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g f a) f i) := by
  simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite, show ¬10 + i.val < 10 by omega]

private theorem owns_oldSite (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16)
    (hcap : ∀ j, g j ≤ 4) (f : Bool) (a : Shell) (S : Finset Site) (hS : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns g S) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (S.image (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite g f a)) := by
  obtain ⟨j, rfl | ⟨t, ht, rfl⟩⟩ := hS
  · cases f with
    | false =>
      refine ⟨DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a j, Or.inl ?_⟩
      have hnext : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a (j + 1) = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a j + 1 := by
        simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]; abel
      have hst := start_raw_false g hsum a j
      simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellRow, Finset.image_insert, Finset.image_singleton, oldSite_shell, oldSite_owner,
        hnext, raw_oldShell, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, hst]
      congr 2; congr 2; abel
    | true =>
      let u := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a (j + 1)
      refine ⟨u, Or.inl ?_⟩
      have hu1 : u + 1 = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a j := by
        simp [u, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]; abel
      have hst : ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) u.val + DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a u : Nat) : Hand) =
          DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val + g j : Nat) : Hand) := by
        rw [Nat.cast_add, raw_oldShell, start_raw_true g hsum a (j + 1), startAt_cast_succ g hsum j, Nat.cast_add]
      simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellRow, Finset.image_insert, Finset.image_singleton, oldSite_shell, oldSite_owner,
        DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, ↓reduceIte, ← hu1, hst]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · cases f with
    | false =>
      refine ⟨DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a j, Or.inr ⟨t, by rw [raw_oldShell]; exact ht, ?_⟩⟩
      have hst := start_raw_false g hsum a j
      have h0 : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g false a) false ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val + t.val : Nat) : Hand) =
          ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g false a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a j).val + t.val : Nat) : Hand) := by
        simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, hst]; abel
      have h1 : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g false a) false (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val + t.val : Nat) : Hand) + 1) =
          ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g false a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false a j).val + t.val : Nat) : Hand) + 1 := by
        simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, hst]; abel
      simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerRow, Finset.image_insert, Finset.image_singleton, oldSite_shell, oldSite_owner, h0, h1]
    | true =>
      let t' : Fin 4 := ⟨g j - 1 - t.val, by have := hcap j; omega⟩
      refine ⟨DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a j, Or.inr ⟨t', by rw [raw_oldShell]; dsimp only [t']; have := hcap j; omega, ?_⟩⟩
      have hst := start_raw_true g hsum a j
      have hcast : (t'.val : Hand) + (t.val : Hand) + 1 = (g j : Hand) := by
        have hnat : t'.val + t.val + 1 = g j := by dsimp [t']; have := hcap j; omega
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : Nat => (n : Hand)) hnat
      have h0 : ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a j).val + t'.val : Nat) : Hand) =
          DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a) true (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val + t.val : Nat) : Hand) + 1) := by
        simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, ↓reduceIte, Nat.cast_add]
        calc ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a j).val : Nat) : Hand) + (t'.val : Hand)
          _ = (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a j).val : Nat) : Hand) + (g j : Hand)) -
                ((t.val : Hand) + 1) := by rw [← hcast]; abel
          _ = (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val : Nat) : Hand)) - ((t.val : Hand) + 1) := by rw [hst]
          _ = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val : Nat) : Hand) + (t.val : Hand) + 1) := by abel
      have h1 : ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a j).val + t'.val : Nat) : Hand) + 1 =
          DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a) true ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val + t.val : Nat) : Hand) := by
        rw [h0]; simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, ↓reduceIte]; abel
      simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerRow, Finset.image_insert, Finset.image_singleton, oldSite_shell, oldSite_owner, ← h0, ← h1]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem oldHand_comp (s o₀ : Hand) (f b₀ : Bool) (j : Hand) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s f o₀) (Bool.xor b₀ f) j =
      if f then s - DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o₀ b₀ j - 1 else s + DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o₀ b₀ j := by
  cases f <;> cases b₀ <;>
    simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner, Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand] <;> abel

private theorem indexedApices_raw (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16)
    (hcap : ∀ j, g j ≤ 4) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) (all : List Nat)
    (hbase : indexedApices g (pose x false 0) x.flip (shift g (pose x false 0 0) x.flip) all) :
    indexedApices (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (pose x f a) (flip x f)
      (shift (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (pose x f a 0) (flip x f)) all := by
  intro j hj
  dsimp only
  obtain ⟨t, ht, heq⟩ := hbase j hj
  rw [shift_raw g hsum, flip, oldHand_comp, pose_eq_oldShell, raw_oldShell]
  let u := pose x false 0 (sector all j)
  cases f with
  | false =>
    refine ⟨t, ht, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, start_raw_false g hsum, ← heq]
    abel
  | true =>
    have htu : t.val < g u := ht
    let t' : Fin 4 := ⟨g u - 1 - t.val, by have := hcap u; omega⟩
    have hlt' : t'.val < g u := by dsimp [t']; have := hcap u; omega
    refine ⟨t', hlt', ?_⟩
    have hcast : (t'.val : Hand) + (t.val : Hand) + 1 = (g u : Hand) := by
      have hnat : t'.val + t.val + 1 = g u := by dsimp [t']; have := hcap u; omega
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : Nat => (n : Hand)) hnat
    have hst := start_raw_true g hsum a u
    simp only [↓reduceIte, Nat.cast_add, ← heq]
    calc ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a u).val : Nat) : Hand) + (t'.val : Hand)
      _ = (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g true a) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell true a u).val : Nat) : Hand) + (g u : Hand)) -
            (t.val : Hand) - 1 := by rw [← hcast]; abel
      _ = (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g u.val : Nat) : Hand)) - (t.val : Hand) - 1 := by rw [hst]
      _ = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset g true a - (((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g u.val : Nat) : Hand) + (t.val : Hand)) - 1 := by abel

theorem areaCharts_flip_false (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) : flip x false = x.flip := by
  simp [flip]

theorem areaCharts_chartOK_raw (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16)
    (hcap : ∀ j, g j ≤ 4) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (word : List Nat)
    (hbase : chartOK g x false 0 word = true) (f : Bool) (a : Shell) :
    chartOK (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) x f a word = true := by
  unfold chartOK at hbase ⊢
  dsimp only at hbase ⊢
  rw [areaCharts_flip_false] at hbase
  obtain ⟨hst, hstep, hap⟩ := of_decide_eq_true hbase
  apply decide_eq_true
  refine ⟨?_, ?_, indexedApices_raw g hsum hcap x f a word hap⟩
  · intro j hj
    have hown := hst j hj
    have himg : (((faces word).getD j.val ∅).image fun t =>
        if h : t.val < 10 then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (pose x f a ⟨t.val, h⟩)
        else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (shift (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (pose x f a 0) (flip x f)) (flip x f) ⟨t.val - 10, by omega⟩)) =
      (((faces word).getD j.val ∅).image (fromSite (pose x false 0) (shift g (pose x false 0 0) x.flip) x.flip)).image (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite g f a) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro v _
      exact fromSite_raw g hsum x f a v
    rw [himg]
    exact owns_oldSite g hsum hcap f a _ hown
  · intro j
    have hs := hstep j
    rw [pose_eq_oldShell x f a (j + 1), pose_eq_oldShell x f a j, hs]
    cases f <;> cases hxf : x.flip <;> simp [flip, hxf, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell] <;> abel

theorem areaCharts_areaStamp_raw (g : Shell → Nat) (hsum : (∑ j : Shell, g j) = 16)
    (hcap : ∀ j, g j ≤ 4) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (word : List Nat)
    (hbase : areaStamp g x false 0 word) (f : Bool) (a : Shell) :
    areaStamp (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) x f a word := by
  unfold areaStamp at hbase ⊢
  rw [wholeWord_raw]
  rw [areaCharts_flip_false] at hbase
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    indexedApices_raw g hsum hcap x f a _ hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1, ?_⟩
  intro t ht
  have hown := hbase.2.2.2.2.2.2.2.2 t ht
  have himg : (nodes t).image (fromSite (pose x f a) (shift (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw g f a) (pose x f a 0) (flip x f)) (flip x f)) =
      ((nodes t).image (fromSite (pose x false 0) (shift g (pose x false 0 0) x.flip) x.flip)).image (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite g f a) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro v _
    exact fromSite_raw g hsum x f a v
  rw [himg]
  exact owns_oldSite g hsum hcap f a _ hown

theorem areaCharts_mem_ownedRows_imp_owns (g : Shell → Nat) (S : Finset Site)
    (h : S ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.ownedRows g) : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns g S := by
  simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.ownedRows, List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨j, rfl | ⟨t, ht, rfl⟩⟩ := h
  · exact ⟨j, Or.inl rfl⟩
  · exact ⟨j, Or.inr ⟨t, ht, rfl⟩⟩

private def testAreaFast (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => false
    | some row => if row.kind < 2 then
        let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i
        let all := wholeWord g x false 0
        let sh := pose x false 0
        let b := x.flip
        let o := shift g (sh 0) b
        let rows := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.ownedRows g
        let tris := outerTriangles all ++ innerTriangles all
        allFees row &&
        decide ((∑ j : Shell, g j) = 16 ∧ (∀ j, g j ≤ 4) ∧
          all.sum = 16 ∧ all.length = 10 ∧ row.word.sum ≤ 16 ∧ row.word.length ≤ 10 ∧
          (outerTriangles all).take row.word.sum = outerTriangles row.word ∧
          (innerTriangles all).take row.word.length = innerTriangles row.word ∧
          indexedApices g sh b o all ∧ cancel (boundaryChain all) [] = []) &&
        tris.all fun t => decide ((nodes t).image (fromSite sh o b) ∈ rows)
      else true

private theorem testArea_of_fast (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (h : testAreaFast i = true) :
    testArea i = true := by
  unfold testArea
  unfold testAreaFast at h
  cases he : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => rfl
  | some x =>
    rw [he] at h
    dsimp only at h ⊢
    cases hs : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => rw [hs] at h; exact h
    | some row =>
      rw [hs] at h
      dsimp only at h ⊢
      by_cases hk : row.kind < 2
      · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨hfees, hsum, hcap, h1, h2, h3, h4, h5, h6, h7, h8⟩, htris⟩ := h
        have hbase : areaStamp (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x false 0 row.word := by
          unfold areaStamp
          dsimp only
          rw [areaCharts_flip_false]
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
          intro t ht
          exact areaCharts_mem_ownedRows_imp_owns _ _ (of_decide_eq_true (List.all_eq_true.mp htris t ht))
        exact ⟨hfees, fun f a => areaCharts_areaStamp_raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) hsum hcap x row.word hbase f a⟩
      · simp [hk]

private theorem area_charts_fast : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testAreaFast i = true := by
  native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem area_charts : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testArea i = true :=
  fun i => testArea_of_fast i (area_charts_fast i)

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
