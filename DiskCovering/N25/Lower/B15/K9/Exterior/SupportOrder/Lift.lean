module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Separation

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Lift

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section
theorem position_linear {n : ℕ} (a b : Fin n) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b =
      if a.val ≤ b.val then b.val-a.val else n+b.val-a.val := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a.val ≤ b.val
  · rw [ite_eq_left hab]
    have he : b.val+n-a.val = n+(b.val-a.val) := by omega
    have hsmall : b.val-a.val < n := by omega
    simp only [DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position,he,Nat.add_mod,Nat.mod_self,zero_add,
      Nat.mod_eq_of_lt hsmall]
  · rw [ite_eq_right hab]
    have hsmall : b.val+n-a.val < n := by omega
    rw [DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position,Nat.mod_eq_of_lt hsmall]
    omega

@[simp] theorem position_self {n : ℕ} (a : Fin n) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a a = 0 := by
  simp only [position_linear,le_refl,ite_true,Nat.sub_self]

theorem position_lt {n : ℕ} (a b : Fin n) : DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b < n :=
  Nat.mod_lt _ (by have := a.isLt; omega)

theorem position_zero_iff {n : ℕ} (a b : Fin n) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b = 0 ↔ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro h
    rw [position_linear] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · rintro rfl
    exact position_self a

/-- Rotation of all owner coordinates is one common operation. -/
theorem position_relative {n : ℕ} (base a b : Fin n) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b =
      if DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a ≤ DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base b then
        DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base b-DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a
      else n+DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base b-DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a := by
  have hbase := base.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [position_linear]
  split_ifs <;> omega

theorem relative_outside {m : ℕ} (base a b v : Fin m)
    (_ha : 0 < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a)
    (hab : DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a ≤ DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base b)
    (hv : DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base v < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a ∨
      DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base b < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base v) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a v := by
  rw [position_relative base a b,ite_eq_left hab,position_relative base a v]
  have hb := position_lt base b
  rcases hv with hv | hv
  · rw [ite_eq_right (by omega)]
    omega
  · rw [ite_eq_left (by omega)]
    omega

theorem relative_base_outside {m : ℕ} (base a b : Fin m)
    (ha : 0 < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a)
    (hab : DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base a ≤ DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position base b) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a base :=
  relative_outside base a b base ha hab (Or.inl (by simpa only [position_self] using ha))

variable {n m : ℕ} [NeZero n]

def coordinate (s : Fin n → Fin m) (i : Fin n) : ℕ :=
  DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s 0) (s i)

@[simp] theorem coordinate_zero (s : Fin n → Fin m) : coordinate s 0 = 0 :=
  position_self (s 0)

theorem coordinate_lt (s : Fin n → Fin m) (i : Fin n) : coordinate s i < m :=
  position_lt (s 0) (s i)

theorem coordinate_eq_zero (s : Fin n → Fin m) (i : Fin n) :
    coordinate s i = 0 ↔ s i = s 0 := by
  rw [coordinate,position_zero_iff]
  exact eq_comm

theorem linear_shell_cut (a v b : Fin n)
    (ha : 0 < a.val) (hav : a.val < v.val) (hvb : v.val < b.val) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a v < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b ∧
      ¬DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a 0 < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b ∧
      DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b 0 < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b a ∧
      ¬DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b v < DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b a := by
  have haN := a.isLt
  have hvN := v.isLt
  have hbN := b.isLt
  have hzero (i : Fin n) (hi : 0 < i.val) :
      DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position i 0 = n-i.val := by
    rw [position_linear]
    change (if i.val ≤ 0 then 0-i.val else n+0-i.val)=_
    rw [ite_eq_right (by omega : ¬i.val ≤ 0)]
    omega
  rw [hzero a ha,hzero b (by omega)]
  simp only [position_linear,
    ite_eq_left (show a.val ≤ v.val by omega),
    ite_eq_left (show a.val ≤ b.val by omega),
    ite_eq_right (show ¬b.val ≤ a.val by omega),
    ite_eq_right (show ¬b.val ≤ v.val by omega)]
  omega

/-- On the indices between two non-base supports, the relative owner
coordinate lies between their two coordinates. This is a consequence of
the previously proved separation, not an extra betweenness condition. -/
theorem coordinate_between (s : Fin n → Fin m) (H : SupportSeparation s)
    (a v b : Fin n) (hav : a.val ≤ v.val) (hvb : v.val ≤ b.val)
    (ha : coordinate s a ≠ 0) (hb : coordinate s b ≠ 0) :
    (coordinate s a ≤ coordinate s v ∧ coordinate s v ≤ coordinate s b) ∨
      (coordinate s b ≤ coordinate s v ∧ coordinate s v ≤ coordinate s a) := by
  by_cases hva : v = a
  · subst v
    omega
  by_cases hvbEq : v = b
  · subst v
    omega
  have hav' : a.val < v.val := by
    have hne : v.val ≠ a.val := fun h => hva (Fin.ext h)
    omega
  have hvb' : v.val < b.val := by
    have hne : v.val ≠ b.val := fun h => hvbEq (Fin.ext h)
    omega
  have ha0 : 0 < a.val := by
    by_contra h
    have haEq : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact ha (by rw [haEq,coordinate_zero])
  have hcut := linear_shell_cut a v b ha0 hav' hvb'
  by_cases hab : coordinate s a ≤ coordinate s b
  · left
    by_contra hbad
    have hv : coordinate s v < coordinate s a ∨ coordinate s b < coordinate s v := by
      omega
    have hOutV := relative_outside (s 0) (s a) (s b) (s v) (by change 0 < coordinate s a; omega)
      hab hv
    have hOut0 := relative_base_outside (s 0) (s a) (s b)
      (by change 0 < coordinate s a; omega) hab
    exact hcut.2.1 ((H.outside_arc a b v 0 hOutV hOut0).mp hcut.1)
  · right
    by_contra hbad
    have hv : coordinate s v < coordinate s b ∨ coordinate s a < coordinate s v := by
      omega
    have hba : coordinate s b ≤ coordinate s a := by omega
    have hOutV := relative_outside (s 0) (s b) (s a) (s v) (by change 0 < coordinate s b; omega)
      hba hv
    have hOut0 := relative_base_outside (s 0) (s b) (s a)
      (by change 0 < coordinate s b; omega) hba
    exact hcut.2.2.2 ((H.outside_arc b a 0 v hOut0 hOutV).mp hcut.2.2.1)

/-- Non-base supports form one interval of the linearized shell indices.
Its coordinates are all monotone in ONE of the two directions. The base
support's prefix and suffix are the same cyclic run. -/
structure RunOrder (s : Fin n → Fin m) where
  first : Fin n
  last : Fin n
  first_le_last : first.val ≤ last.val
  active : ∀ i, coordinate s i ≠ 0 ↔ first.val ≤ i.val ∧ i.val ≤ last.val
  order :
    (∀ i j, first.val ≤ i.val → i.val ≤ j.val → j.val ≤ last.val →
      coordinate s i ≤ coordinate s j) ∨
    (∀ i j, first.val ≤ i.val → i.val ≤ j.val → j.val ≤ last.val →
      coordinate s j ≤ coordinate s i)

theorem exists_run_order (s : Fin n → Fin m) (H : SupportSeparation s)
    (hnonconstant : ∃ i, s i ≠ s 0) : Nonempty (RunOrder s) := by
  let T := Finset.univ.filter (fun i : Fin n => coordinate s i ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨i,hi⟩ := hnonconstant
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hi ((coordinate_eq_zero s i).mp h)⟩⟩
  let first := T.min' hT
  let last := T.max' hT
  have hfT : first ∈ T := T.min'_mem hT
  have hlT : last ∈ T := T.max'_mem hT
  have hf : coordinate s first ≠ 0 := (Finset.mem_filter.mp hfT).2
  have hl : coordinate s last ≠ 0 := (Finset.mem_filter.mp hlT).2
  have hfl : first.val ≤ last.val := Finset.min'_le T last hlT
  have active (i : Fin n) : coordinate s i ≠ 0 ↔
      first.val ≤ i.val ∧ i.val ≤ last.val := by
    constructor
    · intro hi
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      exact ⟨Finset.min'_le T i hiT,Finset.le_max' T i hiT⟩
    · rintro ⟨hfi,hil⟩ hiZero
      rcases coordinate_between s H first i last hfi hil hf hl with h | h <;> omega
  refine ⟨⟨first,last,hfl,active,?_⟩⟩
  by_cases horder : coordinate s first ≤ coordinate s last
  · left
    intro i j hfi hij hjl
    have hfj : first.val ≤ j.val := by omega
    have hj : coordinate s j ≠ 0 := (active j).mpr ⟨hfj,hjl⟩
    have hmid := coordinate_between s H first i j hfi hij hf hj
    have hglobal := coordinate_between s H first j last hfj hjl hf hl
    rcases hmid with hmid | hmid <;> rcases hglobal with hglobal | hglobal <;> omega
  · right
    intro i j hfi hij hjl
    have hfj : first.val ≤ j.val := by omega
    have hj : coordinate s j ≠ 0 := (active j).mpr ⟨hfj,hjl⟩
    have hmid := coordinate_between s H first i j hfi hij hf hj
    have hglobal := coordinate_between s H first j last hfj hjl hf hl
    rcases hmid with hmid | hmid <;> rcases hglobal with hglobal | hglobal <;> omega

def orientedCoordinate (s : Fin n → Fin m) (reverse : Bool) (i : Fin n) : ℕ :=
  if reverse then DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s 0) else coordinate s i

theorem oriented_lt (s : Fin n → Fin m) (reverse : Bool) (i : Fin n) :
    orientedCoordinate s reverse i < m := by
  cases reverse
  · exact coordinate_lt s i
  · exact position_lt (s i) (s 0)

theorem oriented_zero_of_coordinate_zero (s : Fin n → Fin m) (reverse : Bool)
    (i : Fin n) (hi : coordinate s i = 0) : orientedCoordinate s reverse i = 0 := by
  have hs := (coordinate_eq_zero s i).mp hi
  cases reverse <;> simp only [orientedCoordinate,Bool.false_eq_true,ite_false,
    ite_true,hi,hs,position_self]

theorem oriented_reverse_nonzero (s : Fin n → Fin m) (i : Fin n)
    (hi : coordinate s i ≠ 0) :
    orientedCoordinate s true i = m-coordinate s i := by
  change DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s 0) = _
  rw [position_relative (s 0) (s i) (s 0),position_self,ite_eq_right (by
    change ¬coordinate s i ≤ 0
    omega)]
  simp only [Nat.add_zero,coordinate]

def coreLift (s : Fin n → Fin m) (A : RunOrder s) (reverse : Bool) (i : Fin n) : ℕ :=
  if A.last.val < i.val then m else orientedCoordinate s reverse i

theorem coreLift_le (s : Fin n → Fin m) (A : RunOrder s) (reverse : Bool) (i : Fin n) :
    coreLift s A reverse i ≤ m := by
  dsimp only [coreLift]
  split_ifs
  · exact le_rfl
  · exact (oriented_lt s reverse i).le

theorem coreLift_monotone (s : Fin n → Fin m) (A : RunOrder s) (reverse : Bool)
    (horder : ∀ i j, A.first.val ≤ i.val → i.val ≤ j.val → j.val ≤ A.last.val →
      orientedCoordinate s reverse i ≤ orientedCoordinate s reverse j) :
    Monotone (coreLift s A reverse) := by
  intro i j hij
  by_cases hj : A.last.val < j.val
  · calc
      coreLift s A reverse i ≤ m := coreLift_le s A reverse i
      _ = coreLift s A reverse j := by simp only [coreLift,ite_eq_left hj]
  · have hi : ¬A.last.val < i.val := by change i.val ≤ j.val at hij; omega
    simp only [coreLift,ite_eq_right hi,ite_eq_right hj]
    by_cases hfirst : A.first.val ≤ i.val
    · exact horder i j hfirst hij (by omega)
    · have hz : coordinate s i = 0 := by
        by_contra hz
        have hh := (A.active i).mp hz
        omega
      rw [oriented_zero_of_coordinate_zero s reverse i hz]
      exact Nat.zero_le _

theorem coreLift_zero (s : Fin n → Fin m) (A : RunOrder s) (reverse : Bool) :
    coreLift s A reverse 0 = 0 := by
  have hnot : ¬A.last.val < (0 : Fin n).val := by simp only [Fin.val_zero]; omega
  rw [coreLift,ite_eq_right hnot]
  exact oriented_zero_of_coordinate_zero s reverse 0 (coordinate_zero s)

theorem coreLift_mod (s : Fin n → Fin m) (A : RunOrder s) (reverse : Bool) (i : Fin n) :
    coreLift s A reverse i % m = orientedCoordinate s reverse i := by
  by_cases hi : A.last.val < i.val
  · have hz : coordinate s i = 0 := by
      by_contra hz
      have hh := (A.active i).mp hz
      omega
    rw [coreLift,ite_eq_left hi,Nat.mod_self,oriented_zero_of_coordinate_zero s reverse i hz]
  · rw [coreLift,ite_eq_right hi,Nat.mod_eq_of_lt (oriented_lt s reverse i)]

/-- The exact finite lift consumed by a cyclic source frame. A single
reflection flag applies to every support. The terminal value is one whole
owner period; all equal values represent the same physical owner. -/
structure CyclicLift (s : Fin n → Fin m) where
  reverse : Bool
  value : Fin (n+1) → ℕ
  start : value 0 = 0
  finish : value (Fin.last n) = m
  monotone : Monotone value
  residue : ∀ i : Fin n, value i.castSucc % m = orientedCoordinate s reverse i

def liftOfRun (s : Fin n → Fin m) (A : RunOrder s) (reverse : Bool)
    (horder : ∀ i j, A.first.val ≤ i.val → i.val ≤ j.val → j.val ≤ A.last.val →
      orientedCoordinate s reverse i ≤ orientedCoordinate s reverse j) :
    CyclicLift s := by
  let value : Fin (n+1) → ℕ := fun i =>
    if hi : i.val < n then coreLift s A reverse ⟨i.val,hi⟩ else m
  have hmono := coreLift_monotone s A reverse horder
  refine ⟨reverse,value,?_,?_,?_,?_⟩
  · have hn : 0 < n := (0 : Fin n).isLt
    change (if hi : 0 < n then coreLift s A reverse ⟨0,hi⟩ else m) = 0
    rw [dite_eq_left hn]
    exact coreLift_zero s A reverse
  · simp only [value,Fin.val_last,dite_eq_right (Nat.lt_irrefl n)]
  · intro i j hij
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · simp only [value,dite_eq_left hi,dite_eq_left hj]
        exact hmono (show (⟨i.val,hi⟩ : Fin n) ≤ ⟨j.val,hj⟩ from hij)
      · simp only [value,dite_eq_left hi,dite_eq_right hj]
        exact coreLift_le s A reverse _
    · have hj : ¬j.val < n := by change i.val ≤ j.val at hij; omega
      simp only [value,dite_eq_right hi,dite_eq_right hj,le_refl]
  · intro i
    simp only [value,Fin.val_castSucc,dite_eq_left i.isLt]
    exact coreLift_mod s A reverse i

theorem exists_cyclic_lift (s : Fin n → Fin m) (H : SupportSeparation s)
    (hnonconstant : ∃ i, s i ≠ s 0) : Nonempty (CyclicLift s) := by
  obtain ⟨A⟩ := exists_run_order s H hnonconstant
  rcases A.order with hforward | hreverse
  · exact ⟨liftOfRun s A false hforward⟩
  · refine ⟨liftOfRun s A true ?_⟩
    intro i j hfi hij hjl
    have hjf : A.first.val ≤ j.val := by omega
    have hil : i.val ≤ A.last.val := by omega
    have hi := (A.active i).mpr ⟨hfi,hil⟩
    have hj := (A.active j).mpr ⟨hjf,hjl⟩
    rw [oriented_reverse_nonzero s i hi,oriented_reverse_nonzero s j hj]
    have h := hreverse i j hfi hij hjl
    omega

/-- Reflection is applied once to both endpoints of every directed gap. -/
def orientedPosition (s : Fin n → Fin m) (reverse : Bool) (i j : Fin n) : ℕ :=
  if reverse then DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s j) (s i) else DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s j)

theorem position_reflected {m : ℕ} (base a b : Fin m) :
    DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b a =
      if DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a base ≤ DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b base then
        DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b base-DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a base
      else m+DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position b base-DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a base := by
  have hbase := base.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [position_linear]
  split_ifs <;> omega

theorem oriented_pair_formula (s : Fin n → Fin m) (reverse : Bool) (i j : Fin n) :
    orientedPosition s reverse i j =
      if orientedCoordinate s reverse i ≤ orientedCoordinate s reverse j then
        orientedCoordinate s reverse j-orientedCoordinate s reverse i
      else m+orientedCoordinate s reverse j-orientedCoordinate s reverse i := by
  cases reverse
  · exact position_relative (s 0) (s i) (s j)
  · exact position_reflected (s 0) (s i) (s j)

theorem oriented_eq_zero (s : Fin n → Fin m) (reverse : Bool) (i : Fin n) :
    orientedCoordinate s reverse i = 0 ↔ s i = s 0 := by
  cases reverse
  · exact coordinate_eq_zero s i
  · exact position_zero_iff (s i) (s 0)

private theorem mod_of_le {m u : ℕ} (hu : u ≤ m) :
    u % m = if u = m then 0 else u := by
  by_cases he : u = m
  · simp only [he,Nat.mod_self,ite_true]
  · rw [ite_eq_right he,Nat.mod_eq_of_lt (by omega)]

private theorem modular_increment {m a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) (hgap : b-a < m) :
    (if a%m ≤ b%m then b%m-a%m else m+b%m-a%m) = b-a := by
  simp only [mod_of_le (show a ≤ m by omega),mod_of_le hb]
  split_ifs <;> omega

private theorem modular_complement {m a b v : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) (hv : v ≤ m) (hside : v ≤ a ∨ b ≤ v) :
    (if b%m ≤ v%m then v%m-b%m else m+v%m-b%m) ≤ m-(b-a) ∧
      (if v%m ≤ a%m then a%m-v%m else m+a%m-v%m) ≤ m-(b-a) := by
  simp only [mod_of_le (show a ≤ m by omega),mod_of_le hb,mod_of_le hv]
  split_ifs <;> omega

/-- A finite monotone natural-valued sequence telescopes without replacing
truncated subtraction by group subtraction. -/
theorem successive_sum (k : ℕ) (f : Fin (k+1) → ℕ) (hf : Monotone f) :
    (∑ i : Fin k, (f i.succ-f i.castSucc)) = f (Fin.last k)-f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    let g : Fin (k+1) → ℕ := fun i => f i.succ
    have hg : Monotone g := by
      intro i j hij
      exact hf (show i.succ ≤ j.succ by change i.val+1 ≤ j.val+1; exact Nat.add_le_add_right hij 1)
    have htail : (∑ i : Fin k, (f i.succ.succ-f i.succ.castSucc)) =
        f (Fin.last (k+1))-f (0 : Fin (k+1)).succ := by
      simpa only [g,Fin.succ_last,Fin.castSucc_succ] using ih g hg
    rw [htail]
    have hzero : (0 : Fin (k+1)).castSucc = (0 : Fin (k+2)) := Fin.ext rfl
    rw [hzero]
    have h01 := hf (show (0 : Fin (k+2)) ≤ (0 : Fin (k+1)).succ by
      change 0 ≤ 0+1; omega)
    have h1last := hf (show (0 : Fin (k+1)).succ ≤ Fin.last (k+1) by
      change 0+1 ≤ k+1; omega)
    omega

namespace CyclicLift
variable {s : Fin n → Fin m} (L : CyclicLift s)

def increment (i : Fin n) : ℕ := L.value i.succ-L.value i.castSucc

theorem value_le_period (i : Fin (n+1)) : L.value i ≤ m := by
  have h := L.monotone (show i ≤ Fin.last n by change i.val ≤ n; have := i.isLt; omega)
  rwa [L.finish] at h

theorem step_monotone (i : Fin n) : L.value i.castSucc ≤ L.value i.succ :=
  L.monotone (by change i.val ≤ i.val+1; omega)

theorem increment_nonnegative (i : Fin n) : 0 ≤ L.increment i := Nat.zero_le _

theorem increment_sum : (∑ i : Fin n, L.increment i) = m := by
  change (∑ i : Fin n, (L.value i.succ-L.value i.castSucc)) = m
  rw [successive_sum n L.value L.monotone,L.finish,L.start,Nat.sub_zero]

theorem increment_le_period (i : Fin n) : L.increment i ≤ m := by
  have h := L.value_le_period i.succ
  dsimp only [increment]
  omega

theorem increment_lt_period (hnonconstant : ∃ j, s j ≠ s 0) (i : Fin n) :
    L.increment i < m := by
  by_contra hgap
  have hle := L.increment_le_period i
  have hAB := L.step_monotone i
  have hB := L.value_le_period i.succ
  have hA : L.value i.castSucc = 0 := by dsimp only [increment] at hgap hle; omega
  have hB' : L.value i.succ = m := by dsimp only [increment] at hgap hle; omega
  obtain ⟨j,hj⟩ := hnonconstant
  have hv : L.value j.castSucc = 0 ∨ L.value j.castSucc = m := by
    by_cases hji : j.val ≤ i.val
    · have h := L.monotone (show j.castSucc ≤ i.castSucc from hji)
      left
      omega
    · have h := L.monotone (show i.succ ≤ j.castSucc by change i.val+1 ≤ j.val; omega)
      have hmax := L.value_le_period j.castSucc
      right
      omega
  have hz : orientedCoordinate s L.reverse j = 0 := by
    rw [←L.residue j]
    rcases hv with hv | hv <;> rw [hv] <;> simp
  exact hj ((oriented_eq_zero s L.reverse j).mp hz)

theorem successor_residue (i : Fin n) :
    L.value i.succ % m = orientedCoordinate s L.reverse (finRotate n i) := by
  have hn := i.isLt
  have hnxt := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i
  by_cases hi : i.val+1 < n
  · have he : i.succ = (finRotate n i).castSucc := by
      apply Fin.ext
      simp only [Fin.val_succ,Fin.val_castSucc,hnxt,Nat.mod_eq_of_lt hi]
    rw [he]
    exact L.residue _
  · have hilast : i.val+1 = n := by omega
    have he : i.succ = Fin.last n := Fin.ext hilast
    have hnext : finRotate n i = (0 : Fin n) := by
      apply Fin.ext
      simp only [hnxt,hilast,Nat.mod_self,Fin.val_zero]
    rw [he,L.finish,Nat.mod_self,hnext]
    exact (oriented_zero_of_coordinate_zero s L.reverse 0 (coordinate_zero s)).symm

/-- Exact increment identity, including the last-to-first shell edge. -/
theorem increment_position (hnonconstant : ∃ j, s j ≠ s 0) (i : Fin n) :
    (if L.reverse then DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s (finRotate n i)) (s i)
      else DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s (finRotate n i))) = L.increment i := by
  have h := oriented_pair_formula s L.reverse i (finRotate n i)
  rw [←L.residue i,←L.successor_residue i] at h
  exact h.trans (modular_increment (L.step_monotone i) (L.value_le_period i.succ)
    (L.increment_lt_period hnonconstant i))

theorem increment_eq_position (hnonconstant : ∃ j, s j ≠ s 0) (i : Fin n) :
    L.increment i = if L.reverse then DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s (finRotate n i)) (s i)
      else DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s (finRotate n i)) :=
  (L.increment_position hnonconstant i).symm

/-- Every original support lies on the complementary CLOSED arc of a
chosen gap. Two directed inequalities are retained so reflection can be
read as one forward owner arc without changing any physical label. -/
theorem oriented_complement_bounds (i j : Fin n) :
    orientedPosition s L.reverse (finRotate n i) j ≤ m-L.increment i ∧
      orientedPosition s L.reverse j i ≤ m-L.increment i := by
  have hside : L.value j.castSucc ≤ L.value i.castSucc ∨
      L.value i.succ ≤ L.value j.castSucc := by
    by_cases hji : j.val ≤ i.val
    · exact Or.inl (L.monotone (show j.castSucc ≤ i.castSucc from hji))
    · exact Or.inr (L.monotone (show i.succ ≤ j.castSucc by change i.val+1 ≤ j.val; omega))
  have hb := modular_complement (L.step_monotone i) (L.value_le_period i.succ)
    (L.value_le_period j.castSucc) hside
  have hleft := oriented_pair_formula s L.reverse (finRotate n i) j
  have hright := oriented_pair_formula s L.reverse j i
  rw [←L.successor_residue i,←L.residue j] at hleft
  rw [←L.residue j,←L.residue i] at hright
  exact ⟨hleft.le.trans hb.1,hright.le.trans hb.2⟩

theorem complement_arc_bound (i j : Fin n) :
    (if L.reverse then DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s j)
      else DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s (finRotate n i)) (s j)) ≤ m-L.increment i := by
  have h := L.oriented_complement_bounds i j
  cases hr : L.reverse
  · simpa only [orientedPosition,hr,Bool.false_eq_true,ite_false] using h.1
  · simpa only [orientedPosition,hr,ite_eq_left (rfl : (true : Bool)=true),ite_true] using h.2

end CyclicLift

variable {R : ℝ} (C : Prepared25 R) (D : Data C.center C.centralBlock)

theorem nonconstant [NeZero D.size] : ∃ i : Fin D.size, C.centralSupporter D i ≠ C.centralSupporter D 0 := by
  by_contra hc
  push Not at hc
  have hs (i : Fin D.size) : D.support i=D.support 0 := by
    rw [←C.centralSupporter_owner D i,←C.centralSupporter_owner D 0,hc i]
  have allAdj (v : Fin C.m) (hv : v∈C.centralShell) : VoronoiAdjacent C.center (D.support 0) v := by
    have hv' : v∈Finset.univ.image D.vertex := by rwa [D.vertex_image]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
    rw [←hs i]
    exact C.central_support_left_adj D i
  have he : C.centralShell.filter (VoronoiAdjacent C.center (D.support 0))=C.centralShell := by
    ext v
    exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h,allAdj v h⟩⟩
  have hq := C.block_outer_neighbor_quota C.centralCutData (D.support_outer 0)
  change (C.centralShell.filter (VoronoiAdjacent C.center (D.support 0))).card+5 ≤ C.centralShell.card at hq
  rw [he] at hq
  omega

theorem actual_lift [NeZero D.size] : Nonempty (CyclicLift (C.centralSupporter D)) :=
  exists_cyclic_lift _ (actual_support_separation C D) (nonconstant C D)

end
end DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Lift
