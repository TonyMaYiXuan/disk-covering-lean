module

public import DiskCovering.N30.Lower.B18.K10.Angular
public import DiskCovering.N30.Lower.B18.K10.Lens
public import DiskCovering.N30.Lower.B18.K10.Directed
public import DiskCovering.N30.Lower.B18.K10.Tension
meta import DiskCovering.N30.Lower.B18.K10.Angular
meta import DiskCovering.N30.Lower.B18.K10.Lens
meta import DiskCovering.N30.Lower.B18.K10.Directed
meta import DiskCovering.N30.Lower.B18.K10.Tension

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastAngular
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows
open DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanArc
open DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount
open DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanClosure
open DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows
open DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
open scoped BigOperators

/-! ### 1. 88-bit UInt64-pair adjacency bitmasks and frontier BFS reachability -/

structure Mask88 where
  lo : UInt64
  hi : UInt64
  deriving BEq, Inhabited

def m88Bit (v : Nat) : Mask88 :=
  if v < 64 then ⟨(1 : UInt64) <<< v.toUInt64, 0⟩
  else if v < 88 then ⟨0, (1 : UInt64) <<< (v - 64).toUInt64⟩
  else ⟨0, 0⟩

def m88Or (a b : Mask88) : Mask88 := ⟨a.lo ||| b.lo, a.hi ||| b.hi⟩

def m88Test (m : Mask88) (v : Nat) : Bool :=
  if v < 64 then (((m.lo >>> v.toUInt64) &&& 1) == 1)
  else if v < 88 then (((m.hi >>> (v - 64).toUInt64) &&& 1) == 1)
  else false

private theorem u64Bit_eq_testBit (a : UInt64) (v : Nat) (hv : v < 64) :
    (((a >>> v.toUInt64) &&& 1) == 1) = a.toNat.testBit v := by
  have h : ((a >>> v.toUInt64) &&& 1).toNat = (a.toNat >>> v) &&& 1 := by
    simp [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hv]
  have h1 : (((a >>> v.toUInt64) &&& 1) == 1) = (((a >>> v.toUInt64) &&& 1).toNat == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun he => congrArg UInt64.toNat he, fun he => UInt64.toNat_inj.mp (by simpa using he)⟩
  rw [h1, h, Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  cases hmod : (a.toNat >>> v) % 2 with
  | zero => rfl
  | succ k =>
    have : (a.toNat >>> v) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem u64_shiftLeft_bit (u v : Nat) (hu : u < 64) (hv : v < 64)
    (h : ((((1 : UInt64) <<< u.toUInt64) >>> v.toUInt64) &&& 1 == 1) = true) : v = u := by
  rw [u64Bit_eq_testBit _ v hv, UInt64.toNat_shiftLeft] at h
  have hu' : u.toUInt64.toNat % 64 = u := by
    have h1 : u.toUInt64.toNat = u := Nat.mod_eq_of_lt (by omega)
    rw [h1]; exact Nat.mod_eq_of_lt hu
  simp only [UInt64.toNat_one, hu'] at h
  have h2 : ((1 <<< u) % 2 ^ 64).testBit v = true := h
  rw [Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and, Nat.testBit_shiftLeft] at h2
  obtain ⟨hge, h1⟩ := Bool.and_eq_true_iff.mp h2
  have hle : u ≤ v := of_decide_eq_true hge
  have hsub : v - u = 0 := by
    cases hd : v - u with
    | zero => rfl
    | succ k => rw [hd, Nat.testBit_succ] at h1; simp at h1
  omega

private theorem m88Test_default (v : Nat) : m88Test default v = false := by
  unfold m88Test
  by_cases h1 : v < 64
  · simp only [h1, ↓reduceIte, u64Bit_eq_testBit _ v h1]
    change (0 : Nat).testBit v = false; simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v < 88
    · simp only [h2, ↓reduceIte, u64Bit_eq_testBit _ (v - 64) (by omega)]
      change (0 : Nat).testBit (v - 64) = false; simp
    · simp [h2]

private theorem m88Test_or (a b : Mask88) (v : Nat) :
    m88Test (m88Or a b) v = (m88Test a v || m88Test b v) := by
  unfold m88Test m88Or
  by_cases h1 : v < 64
  · simp only [h1, ↓reduceIte, u64Bit_eq_testBit _ v h1, UInt64.toNat_or, Nat.testBit_or]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v < 88
    · have hv : v - 64 < 64 := by omega
      simp only [h2, ↓reduceIte, u64Bit_eq_testBit _ (v - 64) hv, UInt64.toNat_or, Nat.testBit_or]
    · simp [h2]

private theorem m88Test_bit (u v : Nat) (h : m88Test (m88Bit u) v = true) : v = u := by
  unfold m88Bit at h
  by_cases hu1 : u < 64
  · simp only [hu1, ↓reduceIte] at h
    unfold m88Test at h
    by_cases hv1 : v < 64
    · simp only [hv1, ↓reduceIte] at h
      exact u64_shiftLeft_bit u v hu1 hv1 h
    · simp only [hv1, ↓reduceIte] at h
      split at h <;> simp at h
  · simp only [hu1, ↓reduceIte] at h
    by_cases hu2 : u < 88
    · simp only [hu2, ↓reduceIte] at h
      unfold m88Test at h
      by_cases hv1 : v < 64
      · simp [hv1] at h
      · simp only [hv1, ↓reduceIte] at h
        by_cases hv2 : v < 88
        · simp only [hv2, ↓reduceIte] at h
          have he := u64_shiftLeft_bit (u - 64) (v - 64) (by omega) (by omega) h
          omega
        · simp [hv2] at h
    · simp only [hu2, ↓reduceIte] at h
      unfold m88Test at h
      split at h
      · simp at h
      · split at h <;> simp at h

def addBit88 (adj : Array Mask88) (u v : Nat) : Array Mask88 :=
  if u < 88 && v < 88 then
    adj.set! u (m88Or (adj.getD u default) (m88Bit v))
  else adj

def buildDir88 (ws : List (Nat × Nat)) : Array Mask88 :=
  ws.foldl (fun acc e => addBit88 acc e.1 e.2) (Array.replicate 88 default)

def buildUndir88 (ws : List (Nat × Nat)) : Array Mask88 :=
  ws.foldl (fun acc e => addBit88 (addBit88 acc e.1 e.2) e.2 e.1) (Array.replicate 88 default)

private theorem getD_set!_m88 (a : Array Mask88) (i j : Nat) (v : Mask88) :
    (a.set! i v).getD j default = if j = i ∧ i < a.size then v else a.getD j default := by
  simp only [Array.set!, Array.getD, Array.setIfInBounds]
  by_cases hi : i < a.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · by_cases hj : j < a.size
      · simp [hj, hji, Ne.symm hji]
      · simp [hj, hji]
  · simp [hi]

private theorem addBit88_size (adj : Array Mask88) (u v : Nat) (hs : adj.size = 88) :
    (addBit88 adj u v).size = 88 := by
  unfold addBit88
  split
  · simp [Array.set!, hs]
  · exact hs

private theorem addBit88_sound (adj : Array Mask88) (u v a b : Nat)
    (h : m88Test ((addBit88 adj u v).getD a default) b = true) :
    m88Test (adj.getD a default) b = true ∨ (a = u ∧ b = v) := by
  unfold addBit88 at h
  split at h
  · rw [getD_set!_m88] at h
    split at h
    · rename_i hau
      rw [m88Test_or] at h
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · left; rwa [hau.1]
      · right; exact ⟨hau.1, m88Test_bit v b h2⟩
    · exact Or.inl h
  · exact Or.inl h

private theorem foldl_dir88 (ws : List (Nat × Nat)) (acc : Array Mask88) (hs : acc.size = 88)
    (P : Nat → Nat → Prop)
    (hacc : ∀ a b, m88Test (acc.getD a default) b = true → P a b) :
    (ws.foldl (fun a e => addBit88 a e.1 e.2) acc).size = 88 ∧
    ∀ a b, m88Test ((ws.foldl (fun a e => addBit88 a e.1 e.2) acc).getD a default) b = true →
      P a b ∨ (a, b) ∈ ws := by
  induction ws generalizing acc P with
  | nil => exact ⟨hs, fun a b h => Or.inl (hacc a b h)⟩
  | cons e rest ih =>
    have hs1 : (addBit88 acc e.1 e.2).size = 88 := addBit88_size acc e.1 e.2 hs
    have hstep := ih (addBit88 acc e.1 e.2) hs1 (fun a b => P a b ∨ (a = e.1 ∧ b = e.2))
      (fun a b h => by
        rcases addBit88_sound acc e.1 e.2 a b h with h1 | h2
        · exact Or.inl (hacc a b h1)
        · exact Or.inr h2)
    refine ⟨hstep.1, fun a b h => ?_⟩
    rcases hstep.2 a b h with (hp | ⟨rfl, rfl⟩) | hmem
    · exact Or.inl hp
    · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem foldl_undir88 (ws : List (Nat × Nat)) (acc : Array Mask88) (hs : acc.size = 88)
    (P : Nat → Nat → Prop)
    (hacc : ∀ a b, m88Test (acc.getD a default) b = true → P a b) :
    (ws.foldl (fun a e => addBit88 (addBit88 a e.1 e.2) e.2 e.1) acc).size = 88 ∧
    ∀ a b, m88Test ((ws.foldl (fun a e => addBit88 (addBit88 a e.1 e.2) e.2 e.1) acc).getD a default) b = true →
      P a b ∨ (a, b) ∈ ws ∨ (b, a) ∈ ws := by
  induction ws generalizing acc P with
  | nil => exact ⟨hs, fun a b h => Or.inl (hacc a b h)⟩
  | cons e rest ih =>
    have hs1 : (addBit88 acc e.1 e.2).size = 88 := addBit88_size acc e.1 e.2 hs
    have hs2 : (addBit88 (addBit88 acc e.1 e.2) e.2 e.1).size = 88 := addBit88_size _ e.2 e.1 hs1
    have hstep := ih (addBit88 (addBit88 acc e.1 e.2) e.2 e.1) hs2
      (fun a b => P a b ∨ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1))
      (fun a b h => by
        rcases addBit88_sound _ e.2 e.1 a b h with h1 | h2
        · rcases addBit88_sound acc e.1 e.2 a b h1 with h1a | h1b
          · exact Or.inl (hacc a b h1a)
          · exact Or.inr (Or.inl h1b)
        · exact Or.inr (Or.inr h2))
    refine ⟨hstep.1, fun a b h => ?_⟩
    rcases hstep.2 a b h with (hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hmem
    · exact Or.inl hp
    · exact Or.inr (Or.inl (List.mem_cons_self ..))
    · exact Or.inr (Or.inr (List.mem_cons_self ..))
    · rcases hmem with h1 | h2
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h2))

private theorem dir88_sound (ws : List (Nat × Nat)) (a b : Nat)
    (h : m88Test ((buildDir88 ws).getD a default) b = true) : (a, b) ∈ ws := by
  have hres := (foldl_dir88 ws (Array.replicate 88 default) (by simp) (fun _ _ => False)
    (fun a b h0 => by
      have hdef : (Array.replicate 88 (default : Mask88)).getD a default = default := by
        simp [Array.getD]
      rw [hdef, m88Test_default] at h0; exact Bool.noConfusion h0)).2 a b h
  exact hres.resolve_left id

private theorem undir88_sound (ws : List (Nat × Nat)) (a b : Nat)
    (h : m88Test ((buildUndir88 ws).getD a default) b = true) : (a, b) ∈ ws ∨ (b, a) ∈ ws := by
  have hres := (foldl_undir88 ws (Array.replicate 88 default) (by simp) (fun _ _ => False)
    (fun a b h0 => by
      have hdef : (Array.replicate 88 (default : Mask88)).getD a default = default := by
        simp [Array.getD]
      rw [hdef, m88Test_default] at h0; exact Bool.noConfusion h0)).2 a b h
  exact hres.resolve_left id

def growWordU (adj : Array Mask88) (base : Nat) : Nat → UInt64 → UInt64 → UInt64 → Mask88
  | 0, _, lo, hi => ⟨lo, hi⟩
  | fuel + 1, w, lo, hi =>
    if w == 0 then ⟨lo, hi⟩
    else if (w &&& 1) == 1 then
      let m := adj.getD base default
      growWordU adj (base + 1) fuel (w >>> 1) (lo ||| m.lo) (hi ||| m.hi)
    else
      growWordU adj (base + 1) fuel (w >>> 1) lo hi

def growWord (adj : Array Mask88) (base : Nat) : Nat → UInt64 → Mask88 → Mask88
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    if w == 0 then acc
    else
      let acc' := if (w &&& 1) == 1 then m88Or acc (adj.getD base default) else acc
      growWord adj (base + 1) fuel (w >>> 1) acc'

private theorem growWordU_eq (adj : Array Mask88) (base fuel : Nat) (w lo hi : UInt64) :
    growWordU adj base fuel w lo hi = growWord adj base fuel w ⟨lo, hi⟩ := by
  induction fuel generalizing base w lo hi with
  | zero => rfl
  | succ n ih =>
    unfold growWordU growWord
    by_cases hw : w == 0
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (w &&& 1) == 1
      · simp only [h1, ↓reduceIte, m88Or]
        exact ih _ _ _ _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ _ _

def grow88 (adj : Array Mask88) (seen frontier : Mask88) : Mask88 × Mask88 :=
  let acc1 := growWord adj 0 64 frontier.lo seen
  let acc2 := growWord adj 64 24 frontier.hi acc1
  let nextF : Mask88 := ⟨acc2.lo &&& (~~~seen.lo), acc2.hi &&& (~~~seen.hi)⟩
  (acc2, nextF)

def grow88U (adj : Array Mask88) (seen frontier : Mask88) : Mask88 × Mask88 :=
  let acc1 := growWordU adj 0 64 frontier.lo seen.lo seen.hi
  let acc2 := growWordU adj 64 24 frontier.hi acc1.lo acc1.hi
  let nextF : Mask88 := ⟨acc2.lo &&& (~~~seen.lo), acc2.hi &&& (~~~seen.hi)⟩
  (acc2, nextF)

private theorem grow88U_eq (adj : Array Mask88) (seen frontier : Mask88) :
    grow88U adj seen frontier = grow88 adj seen frontier := by
  unfold grow88U grow88
  simp only [growWordU_eq]

private theorem growWord_sound (adj : Array Mask88) (base fuel : Nat) (w : UInt64) (acc : Mask88) (k : Nat)
    (h : m88Test (growWord adj base fuel w acc) k = true) :
    m88Test acc k = true ∨
      ∃ j, base ≤ j ∧ j - base < 64 ∧ w.toNat.testBit (j - base) = true ∧ m88Test (adj.getD j default) k = true := by
  induction fuel generalizing base w acc with
  | zero => exact Or.inl h
  | succ n ih =>
    unfold growWord at h
    split at h
    · exact Or.inl h
    · rcases ih (base + 1) (w >>> 1) _ h with h1 | ⟨j, hjb, hjlt, hbit, hadj⟩
      · split at h1
        · rename_i hlsb
          rw [m88Test_or] at h1
          rcases Bool.or_eq_true_iff.mp h1 with ha | hb
          · exact Or.inl ha
          · right
            refine ⟨base, Nat.le_refl base, by omega, ?_, hb⟩
            rw [Nat.sub_self, Nat.testBit_zero]
            have h1' : (w &&& 1).toNat = 1 := congrArg UInt64.toNat (eq_of_beq hlsb)
            rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod] at h1'
            simp [h1']
        · exact Or.inl h1
      · right
        have hsr : (w >>> 1).toNat = w.toNat >>> 1 := by
          simp [UInt64.toNat_shiftRight]
        rw [hsr, Nat.testBit_shiftRight] at hbit
        have hsub : 1 + (j - (base + 1)) = j - base := by omega
        rw [hsub] at hbit
        by_cases hlt64 : j - base < 64
        · exact ⟨j, by omega, hlt64, hbit, hadj⟩
        · have hlt2 : w.toNat < 2 ^ 64 := w.toNat_lt
          have hge : 64 ≤ j - base := by omega
          have hzero : w.toNat.testBit (j - base) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) hge))
          rw [hzero] at hbit; exact Bool.noConfusion hbit

private theorem grow88_reaches (fs : List (List Nat)) (a d : Nat) (seen frontier : Mask88)
    (hseen : ∀ u, m88Test seen u = true → u ∈ K8.B18Actual.EightPath.reaches fs a d)
    (hfront : ∀ u, m88Test frontier u = true → u ∈ K8.B18Actual.EightPath.reaches fs a d) :
    let res := grow88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) seen frontier
    (∀ v, m88Test res.1 v = true → v ∈ K8.B18Actual.EightPath.reaches fs a (d + 1)) ∧
    (∀ v, m88Test res.2 v = true → v ∈ K8.B18Actual.EightPath.reaches fs a (d + 1)) := by
  dsimp only [grow88]
  have step_mem (j v : Nat) (hj : j ∈ K8.B18Actual.EightPath.reaches fs a d)
      (hadj : m88Test ((buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)).getD j default) v = true) :
      v ∈ K8.B18Actual.EightPath.reaches fs a (d + 1) := by
    have hlink : Caps.B18Actual.CapRodPrice.link fs j v := undir88_sound _ j v hadj
    have hmem : v ∈ (Caps.B18Actual.CapRodPrice.neighbors (K9.Shell.B18Actual.NineSource.wireRows fs) j).toFinset :=
      List.mem_toFinset.mpr ((Caps.B18Actual.CapRodPrice.neighbor_iff fs j v).mpr hlink)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩)
  have hacc1 : ∀ v, m88Test (growWord (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) 0 64 frontier.lo seen) v = true →
      v ∈ K8.B18Actual.EightPath.reaches fs a (d + 1) := by
    intro v hv
    rcases growWord_sound _ 0 64 frontier.lo seen v hv with h0 | ⟨j, _, hj64, hbit, hadj⟩
    · exact Finset.mem_union_left _ (hseen v h0)
    · simp only [Nat.sub_zero] at hj64 hbit
      have hjf : m88Test frontier j = true := by
        unfold m88Test; simp only [hj64, ↓reduceIte, u64Bit_eq_testBit _ j hj64, hbit]
      exact step_mem j v (hfront j hjf) hadj
  have hacc2 : ∀ v, m88Test (growWord (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) 64 24 frontier.hi
      (growWord (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) 0 64 frontier.lo seen)) v = true →
      v ∈ K8.B18Actual.EightPath.reaches fs a (d + 1) := by
    intro v hv
    rcases growWord_sound _ 64 24 frontier.hi _ v hv with h0 | ⟨j, hge64, hjlt, hbit, hadj⟩
    · exact hacc1 v h0
    · by_cases hj88 : j < 88
      · have hjf : m88Test frontier j = true := by
          unfold m88Test
          have hnot64 : ¬(j < 64) := by omega
          simp only [hnot64, hj88, ↓reduceIte, u64Bit_eq_testBit _ (j - 64) hjlt, hbit]
        exact step_mem j v (hfront j hjf) hadj
      · have hdef : (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)).getD j default = default := by
          have hsize := (foldl_undir88 (K9.Shell.B18Actual.NineSource.wireRows fs) (Array.replicate 88 default) (by simp)
            (fun _ _ => True) (fun _ _ _ => trivial)).1
          simp only [Array.getD, buildUndir88]
          have hnot : ¬(j < ((K9.Shell.B18Actual.NineSource.wireRows fs).foldl (fun a e => addBit88 (addBit88 a e.1 e.2) e.2 e.1) (Array.replicate 88 default)).size) := by omega
          simp [hnot]
        rw [hdef, m88Test_default] at hadj; exact Bool.noConfusion hadj
  refine ⟨hacc2, fun v hv => hacc2 v ?_⟩
  unfold m88Test at hv ⊢
  by_cases h1 : v < 64
  · simp only [h1, ↓reduceIte, u64Bit_eq_testBit _ v h1, UInt64.toNat_and, Nat.testBit_and] at hv ⊢
    exact (Bool.and_eq_true_iff.mp hv).1
  · simp only [h1, ↓reduceIte] at hv ⊢
    by_cases h2 : v < 88
    · have hv' : v - 64 < 64 := by omega
      simp only [h2, ↓reduceIte, u64Bit_eq_testBit _ (v - 64) hv', UInt64.toNat_and, Nat.testBit_and] at hv ⊢
      exact (Bool.and_eq_true_iff.mp hv).1
    · simp [h2] at hv

structure ReachMasks88 where
  m4 : Mask88
  m6 : Mask88
  m8 : Mask88
  deriving Inhabited

def reachFor88 (adj : Array Mask88) (a : Nat) : ReachMasks88 :=
  let m0 := m88Bit a
  let (m1, f1) := grow88U adj m0 m0
  let (m2, f2) := grow88U adj m1 f1
  let (m3, f3) := grow88U adj m2 f2
  let (m4, f4) := grow88U adj m3 f3
  let (m5, f5) := grow88U adj m4 f4
  let (m6, f6) := grow88U adj m5 f5
  let (m7, f7) := grow88U adj m6 f6
  let (m8, _) := grow88U adj m7 f7
  ⟨m4, m6, m8⟩

private theorem reachFor88_sound (fs : List (List Nat)) (a : Nat) :
    let rm := reachFor88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) a
    (∀ b, m88Test rm.m4 b = true → b ∈ K8.B18Actual.EightPath.reaches fs a 4) ∧
    (∀ b, m88Test rm.m6 b = true → b ∈ K8.B18Actual.EightPath.reaches fs a 6) ∧
    (∀ b, m88Test rm.m8 b = true → b ∈ K8.B18Actual.EightPath.reaches fs a 8) := by
  dsimp only
  unfold reachFor88
  simp only [grow88U_eq]
  have h0 : ∀ u, m88Test (m88Bit a) u = true → u ∈ K8.B18Actual.EightPath.reaches fs a 0 := by
    intro u hu; rw [m88Test_bit a u hu]; exact Finset.mem_singleton_self _
  have h1 := grow88_reaches fs a 0 _ _ h0 h0
  have h2 := grow88_reaches fs a 1 _ _ h1.1 h1.2
  have h3 := grow88_reaches fs a 2 _ _ h2.1 h2.2
  have h4 := grow88_reaches fs a 3 _ _ h3.1 h3.2
  have h5 := grow88_reaches fs a 4 _ _ h4.1 h4.2
  have h6 := grow88_reaches fs a 5 _ _ h5.1 h5.2
  have h7 := grow88_reaches fs a 6 _ _ h6.1 h6.2
  have h8 := grow88_reaches fs a 7 _ _ h7.1 h7.2
  exact ⟨h4.1, h6.1, h8.1⟩

def fastBalls88 (adj : Array Mask88) (u : Nat) : Array Mask88 :=
  let m0 := m88Bit u
  let (m1, f1) := grow88 adj m0 m0
  let (m2, f2) := grow88 adj m1 f1
  let (m3, f3) := grow88 adj m2 f2
  let (m4, _) := grow88 adj m3 f3
  #[m0, m1, m2, m3, m4]

private theorem getD_five {α : Type} (a0 a1 a2 a3 a4 d : α) (k : Nat) :
    (#[a0, a1, a2, a3, a4] : Array α).getD (k + 5) d = d := by
  simp [Array.getD]

private theorem fastBalls88_sound (fs : List (List Nat)) (u k v : Nat)
    (h : m88Test ((fastBalls88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) u).getD k default) v = true) :
    v ∈ K8.B18Actual.EightPath.reaches fs u k := by
  have h0 : ∀ w, m88Test (m88Bit u) w = true → w ∈ K8.B18Actual.EightPath.reaches fs u 0 := by
    intro w hw; rw [m88Test_bit u w hw]; exact Finset.mem_singleton_self _
  have h1 := grow88_reaches fs u 0 _ _ h0 h0
  have h2 := grow88_reaches fs u 1 _ _ h1.1 h1.2
  have h3 := grow88_reaches fs u 2 _ _ h2.1 h2.2
  have h4 := grow88_reaches fs u 3 _ _ h3.1 h3.2
  match k with
  | 0 => exact h0 v h
  | 1 => exact h1.1 v h
  | 2 => exact h2.1 v h
  | 3 => exact h3.1 v h
  | 4 => exact h4.1 v h
  | k + 5 =>
    rw [fastBalls88, getD_five, m88Test_default] at h
    exact Bool.noConfusion h

/-! ### 2. Flat 18×18 integer difference matrix with fast Floyd & O(18²) edge relaxation -/

def get18 (M : Array Int) (i j : Fin 18) : Int :=
  M.getD (i.val * 18 + j.val) unit

def Valid18 (x : Fin 18 → ℝ) (M : Array Int) : Prop :=
  ∀ i j : Fin 18, (x j - x i) * 1000000000 ≤ (get18 M i j : ℝ)

private theorem getD_set!_int (a : Array Int) (idx q : Nat) (v : Int) :
    (a.set! idx v).getD q unit = if q = idx ∧ idx < a.size then v else a.getD q unit := by
  simp only [Array.set!, Array.getD, Array.setIfInBounds]
  by_cases hi : idx < a.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hqi : q = idx
    · subst hqi; simp [hi]
    · by_cases hq : q < a.size
      · simp [hq, hqi, Ne.symm hqi]
      · simp [hq, hqi]
  · simp [hi]

structure InitPair where
  coarse : Int
  seamAB : Int
  seamBA : Int
  use4 : Bool
  use6 : Bool
  use8 : Bool
  isSucc : Bool
  wrapUnit : Int
  deriving Inhabited

def mkInitPair (a b : Fin 18) : InitPair :=
  let c := coarse a b
  ⟨c, seam a b * scale, seam b a * scale,
    decide (c + ticks .four < scale), decide (c + ticks .six < scale), decide (c + ticks .eight < scale),
    decide (b = a + 1), if b < a then unit else 0⟩

def initBaseArr : Array InitPair :=
  Array.ofFn fun p : Fin 324 =>
    mkInitPair ⟨p.val / 18, by omega⟩ ⟨p.val % 18, Nat.mod_lt _ (by decide)⟩

def initEntryFast (ip : InitPair) (rm : ReachMasks88) (b : Nat) : Int :=
  let lim4 := if ip.use4 && m88Test rm.m4 b then ticks .four else ip.coarse
  let lim6 := if ip.use6 && m88Test rm.m6 b then ticks .six else ip.coarse
  let lim8 := if ip.use8 && m88Test rm.m8 b then ticks .eight else ip.coarse
  let raw := min (min ip.coarse (min lim4 (min lim6 lim8)) - ip.seamAB) ip.seamBA
  let d := 1000 * raw
  if ip.isSucc then min d (69966142 - ip.wrapUnit) else d

private theorem ofFn_getD {m : Nat} {α : Type} (f : Fin m → α) (idx : Nat) (hi : idx < m) (d : α) :
    (Array.ofFn f).getD idx d = f ⟨idx, hi⟩ := by
  simp [Array.getD, hi]

private theorem initBaseArr_getD (a b : Fin 18) :
    initBaseArr.getD (a.val * 18 + b.val) default = mkInitPair a b := by
  have hidx : a.val * 18 + b.val < 324 := by omega
  have ha : (⟨(a.val * 18 + b.val) / 18, by omega⟩ : Fin 18) = a := Fin.ext (by
    change (a.val * 18 + b.val) / 18 = a.val; omega)
  have hb : (⟨(a.val * 18 + b.val) % 18, Nat.mod_lt _ (by decide)⟩ : Fin 18) = b := Fin.ext (by
    change (a.val * 18 + b.val) % 18 = b.val; omega)
  unfold initBaseArr
  rw [ofFn_getD _ (a.val * 18 + b.val) hidx default]
  dsimp only
  rw [ha, hb]

def initMatrix88 (adj : Array Mask88) : Array Int :=
  let rms : Array ReachMasks88 := Array.ofFn fun a : Fin 18 => reachFor88 adj a.val
  Array.ofFn fun p : Fin 324 =>
    let a := p.val / 18
    let b := p.val % 18
    initEntryFast (initBaseArr.getD p.val default) (rms.getD a default) b

def floydInner (k18 i18 : Nat) (mik : Int) : Nat → Array Int → Array Int
  | 0, M => M
  | j + 1, M =>
    let idx := i18 + j
    let cand := mik + M.getD (k18 + j) unit
    let cur := M.getD idx unit
    let M' := if cand < cur then M.set! idx cand else M
    floydInner k18 i18 mik j M'

def floydRow (k k18 : Nat) : Nat → Array Int → Option (Array Int)
  | 0, M => some M
  | i + 1, M =>
    if i == k then floydRow k k18 i M
    else
      let i18 := i * 18
      let mik := M.getD (i18 + k) unit
      if mik + M.getD (k18 + i) unit < 0 then none
      else floydRow k k18 i (floydInner k18 i18 mik 18 M)

def floydLoop : Nat → Array Int → Option (Array Int)
  | 0, M => some M
  | k + 1, M =>
    match floydRow k (k * 18) 18 M with
    | none => none
    | some M' => floydLoop k M'

def relaxJ (u v18 : Nat) (w miu : Int) (i18 : Nat) : Nat → Array Int → Array Int
  | 0, M => M
  | j + 1, M =>
    let idx := i18 + j
    let cand := miu + w + M.getD (v18 + j) unit
    let cur := M.getD idx unit
    let M' := if cand < cur then M.set! idx cand else M
    relaxJ u v18 w miu i18 j M'

def relaxI (u v18 : Nat) (w : Int) : Nat → Array Int → Array Int
  | 0, M => M
  | i + 1, M =>
    let i18 := i * 18
    let miu := M.getD (i18 + u) unit
    relaxI u v18 w i (relaxJ u v18 w miu i18 18 M)

def relaxEdge18 (M : Array Int) (u v : Fin 18) (w : Int) : Option (Array Int) :=
  if get18 M v u + w < 0 then none
  else if get18 M u v ≤ w then some M
  else some (relaxI u.val (v.val * 18) w 18 M)

private theorem floydInner_valid {x : Fin 18 → ℝ} {k i : Nat} (hk : k < 18) (hi : i < 18)
    {mik : Int} (hmik : (x ⟨k, hk⟩ - x ⟨i, hi⟩) * 1000000000 ≤ (mik : ℝ))
    (n : Nat) (hn : n ≤ 18) {M : Array Int} (hM : Valid18 x M) :
    Valid18 x (floydInner (k * 18) (i * 18) mik n M) := by
  induction n generalizing M with
  | zero => exact hM
  | succ j ih =>
    unfold floydInner
    dsimp only
    apply ih (by omega)
    split
    · intro a b
      unfold get18
      rw [getD_set!_int]
      split
      · rename_i heq
        have hab : a.val = i ∧ b.val = j := by omega
        have ha : a = ⟨i, hi⟩ := Fin.ext hab.1
        have hb : b = ⟨j, by omega⟩ := Fin.ext hab.2
        have hkj := hM ⟨k, hk⟩ ⟨j, by omega⟩
        unfold get18 at hkj
        rw [ha, hb, Int.cast_add]
        linarith only [hmik, hkj]
      · exact hM a b
    · exact hM

private theorem floydRow_valid {x : Fin 18 → ℝ} {k : Nat} (hk : k < 18)
    (n : Nat) (hn : n ≤ 18) {M : Array Int} (hM : Valid18 x M) :
    match floydRow k (k * 18) n M with
    | none => False
    | some M' => Valid18 x M' := by
  induction n generalizing M with
  | zero => exact hM
  | succ i ih =>
    unfold floydRow
    dsimp only
    by_cases hik : (i == k) = true
    · simp only [hik, ↓reduceIte]
      exact ih (by omega) hM
    · have hikF : (i == k) = false := Bool.eq_false_iff.mpr hik
      simp only [hikF, Bool.false_eq_true, ↓reduceIte]
      by_cases hneg : M.getD (i * 18 + k) unit + M.getD (k * 18 + i) unit < 0
      · simp only [hneg, ↓reduceIte]
        have h1 := hM ⟨i, by omega⟩ ⟨k, hk⟩
        have h2 := hM ⟨k, hk⟩ ⟨i, by omega⟩
        unfold get18 at h1 h2
        have hnegR : ((M.getD (i * 18 + k) unit + M.getD (k * 18 + i) unit : Int) : ℝ) < 0 := by
          exact_mod_cast hneg
        rw [Int.cast_add] at hnegR
        linarith only [h1, h2, hnegR]
      · simp only [hneg, ↓reduceIte]
        have hmik := hM ⟨i, by omega⟩ ⟨k, hk⟩
        unfold get18 at hmik
        exact ih (by omega) (floydInner_valid hk (by omega) hmik 18 (le_refl 18) hM)

private theorem floydLoop_valid {x : Fin 18 → ℝ} (n : Nat) (hn : n ≤ 18) {M : Array Int} (hM : Valid18 x M) :
    match floydLoop n M with
    | none => False
    | some M' => Valid18 x M' := by
  induction n generalizing M with
  | zero => exact hM
  | succ k ih =>
    unfold floydLoop
    have hr := floydRow_valid (k := k) (by omega) 18 (le_refl 18) hM
    cases h : floydRow k (k * 18) 18 M with
    | none => rw [h] at hr; exact hr
    | some M' => rw [h] at hr; exact ih (by omega) hr

private theorem relaxJ_valid {x : Fin 18 → ℝ} {u v : Fin 18} {w : Int}
    (hw : (x v - x u) * 1000000000 ≤ (w : ℝ))
    {i : Nat} (hi : i < 18) {miu : Int} (hmiu : (x u - x ⟨i, hi⟩) * 1000000000 ≤ (miu : ℝ))
    (n : Nat) (hn : n ≤ 18) {M : Array Int} (hM : Valid18 x M) :
    Valid18 x (relaxJ u.val (v.val * 18) w miu (i * 18) n M) := by
  induction n generalizing M with
  | zero => exact hM
  | succ j ih =>
    unfold relaxJ
    dsimp only
    apply ih (by omega)
    split
    · intro a b
      unfold get18
      rw [getD_set!_int]
      split
      · rename_i heq
        have hab : a.val = i ∧ b.val = j := by omega
        have ha : a = ⟨i, hi⟩ := Fin.ext hab.1
        have hb : b = ⟨j, by omega⟩ := Fin.ext hab.2
        have hvj := hM v ⟨j, by omega⟩
        unfold get18 at hvj
        rw [ha, hb, Int.cast_add, Int.cast_add]
        linarith only [hmiu, hw, hvj]
      · exact hM a b
    · exact hM

private theorem relaxI_valid {x : Fin 18 → ℝ} {u v : Fin 18} {w : Int}
    (hw : (x v - x u) * 1000000000 ≤ (w : ℝ))
    (n : Nat) (hn : n ≤ 18) {M : Array Int} (hM : Valid18 x M) :
    Valid18 x (relaxI u.val (v.val * 18) w n M) := by
  induction n generalizing M with
  | zero => exact hM
  | succ i ih =>
    unfold relaxI
    dsimp only
    have hmiu := hM ⟨i, by omega⟩ u
    unfold get18 at hmiu
    exact ih (by omega) (relaxJ_valid hw (by omega) hmiu 18 (le_refl 18) hM)

private theorem relaxEdge18_valid {x : Fin 18 → ℝ} {M : Array Int} (hM : Valid18 x M)
    {u v : Fin 18} {w : Int} (hw : (x v - x u) * 1000000000 ≤ (w : ℝ)) :
    match relaxEdge18 M u v w with
    | none => False
    | some M' => Valid18 x M' := by
  unfold relaxEdge18
  by_cases hneg : get18 M v u + w < 0
  · simp only [hneg, ↓reduceIte]
    have hvu := hM v u
    have hnegR : ((get18 M v u + w : Int) : ℝ) < 0 := by exact_mod_cast hneg
    rw [Int.cast_add] at hnegR
    linarith only [hvu, hw, hnegR]
  · simp only [hneg, ↓reduceIte]
    by_cases hle : get18 M u v ≤ w
    · simp only [hle, ↓reduceIte]; exact hM
    · simp only [hle, ↓reduceIte]; exact relaxI_valid hw 18 (le_refl 18) hM

def ceilDiv1000 (v : Int) : Int :=
  let q := v / 1000
  if q * 1000 < v then q + 1 else q

def outFast (M : Array Int) : Planar.Phases.B18Actual.PhaseBounds.Matrix :=
  Exact.Root.IntegerDifferenceClosure.matrixOfFn fun i j : Fin 18 =>
    ceilDiv1000 (get18 M i j)

/-! ### 3. Pre-indexed hint books with pure-Int bounds and O(1) face lookup -/

def triKey (a b c : Nat) : Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (y', z) := if y ≤ c then (y, c) else (c, y)
  let (x', y'') := if x ≤ y' then (x, y') else (y', x)
  x' + 128 * (y'' + 128 * z)

def buildFaceMap (fs : List (List Nat)) : Std.HashMap Nat Nat :=
  fs.zipIdx.foldl (fun acc (f, idx) =>
    match f with
    | [a, b, c] => acc.insert (triKey a b c) (48 + idx)
    | _ => acc) {}

def faceFast (fm : Std.HashMap Nat Nat) (fallback : Nat) (a b c : Nat) : Nat :=
  fm.getD (triKey a b c) fallback

structure FanEntry where
  index : Nat
  word : List Nat
  wordArr : Array Nat
  span : Nat
  loI : Int
  hiI : Int
  deriving Inhabited

def fanBookArr : Array Row := Fans.Window.B18Actual.FanArc.book.toArray

def fanEntries : List FanEntry :=
  let cells := Fans.Window.B18Actual.FanArc.book.zipIdx.mergeSort (fun a b => decide (a.1.word.length ≤ b.1.word.length))
  cells.map fun (r, k) => ⟨k, r.word, r.word.toArray, r.span, ⌈r.lo * 1000000000⌉, ⌊r.hi * 1000000000⌋⟩

def fanBuckets : Array (List FanEntry) := Id.run do
  let mut bs : Array (List FanEntry) := Array.replicate 26 []
  for e in fanEntries.reverse do
    let key := match e.word with
      | w0 :: w1 :: _ => if w0 < 5 && w1 < 5 then w0 * 5 + w1 else 25
      | _ => 25
    bs := bs.set! key (e :: bs.getD key [])
  return bs

def fanEntryOk (e : FanEntry) : Bool :=
  match fanBookArr[e.index]? with
  | none => false
  | some r => r.span == e.span && decide (⌈r.lo * 1000000000⌉ = e.loI ∧ ⌊r.hi * 1000000000⌋ = e.hiI)

private theorem fanBuckets_ok :
    fanBuckets.toList.all (fun bs => bs.all fanEntryOk) = true := by
  native_decide

structure CapEntry where
  index : Nat
  word : List Nat
  wordArr : Array Nat
  h : Nat
  ear : Int
  loI : Int
  hiI : Int
  deriving Inhabited

def capBookArr : Array Caps.B18Actual.CapForce.Price := Caps.Force.B18Actual.CapForce.book.toArray

def capEntries : List CapEntry :=
  Caps.Force.B18Actual.CapForce.book.zipIdx.map fun (p, k) =>
    let iv := Price.interval p
    ⟨k, p.word, p.word.toArray, p.h, p.ear, ⌈iv.lo * 1000000000⌉, ⌊iv.hi * 1000000000⌋⟩

def capBuckets : Array (List CapEntry) := Id.run do
  let mut bs : Array (List CapEntry) := Array.replicate 26 []
  for e in capEntries.reverse do
    let key := match e.word with
      | w0 :: w1 :: _ => if w0 < 5 && w1 < 5 then w0 * 5 + w1 else 25
      | _ => 25
    bs := bs.set! key (e :: bs.getD key [])
  return bs

def capEntryOk (e : CapEntry) : Bool :=
  match capBookArr[e.index]? with
  | none => false
  | some p =>
    let iv := Price.interval p
    p.h == e.h && decide (⌈iv.lo * 1000000000⌉ = e.loI ∧ ⌊iv.hi * 1000000000⌋ = e.hiI)

private theorem capBuckets_ok :
    capBuckets.toList.all (fun bs => bs.all capEntryOk) = true := by
  native_decide

def representsFast88 (dirAdj undirAdj : Array Mask88) (m : Mount) (r : Row) (c : Charge) : Bool :=
  match c with
  | .rod i j _ => m88Test (undirAdj.getD (m.image i) default) (m.image j)
  | .tie i j k _ =>
    m88Test (dirAdj.getD (m.image i) default) (m.image j) &&
    m88Test (dirAdj.getD (m.image i) default) (m.image k)
  | .unit i _ => m.pin 18 i
  | .sector i j s _ => m.pin 18 i && m.pin 18 j && Fans.Window.B18Actual.FanMount.range r i j s

def attachedFast88 (dirAdj undirAdj : Array Mask88) (m : Mount) (r : Row) : Bool :=
  m.pin 18 0 && m.pin 18 r.span && r.charges.all (representsFast88 dirAdj undirAdj m r)

private theorem attachedFast88_sound (ws : List (Nat × Nat)) (m : Mount) (r : Row)
    (h : attachedFast88 (buildDir88 ws) (buildUndir88 ws) m r = true) :
    attached 18 ws m r = true := by
  unfold attachedFast88 at h
  unfold attached
  obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.mp h
  rw [hp, Bool.true_and]
  apply List.all_eq_true.mpr
  intro c hcm
  have hcf := List.all_eq_true.mp hc c hcm
  cases c with
  | rod i j _ =>
    exact decide_eq_true (undir88_sound ws _ _ hcf)
  | tie i j k _ =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcf
    exact decide_eq_true ⟨dir88_sound ws _ _ h1, dir88_sound ws _ _ h2⟩
  | unit i _ => exact hcf
  | sector i j s _ => exact hcf

def boundFast88 (undirAdj : Array Mask88) (m : Mount) (p : Caps.B18Actual.CapForce.Price) : Bool :=
  (List.finRange 40).all (fun i => if i.val ≤ p.h then m.pin 18 i.val else true) &&
    p.edges.all (fun e => m88Test (undirAdj.getD (m.image e.a.val) default) (m.image e.b.val))

private theorem boundFast88_sound (ws : List (Nat × Nat)) (m : Mount) (p : Caps.B18Actual.CapForce.Price)
    (h : boundFast88 (buildUndir88 ws) m p = true) :
    Caps.Force.B18Actual.CapForce.bound 18 ws m p = true := by
  unfold boundFast88 at h
  unfold Caps.Force.B18Actual.CapForce.bound
  obtain ⟨hp, he⟩ := Bool.and_eq_true_iff.mp h
  rw [hp, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e hem
  exact decide_eq_true (undir88_sound ws _ _ (List.all_eq_true.mp he e hem))

def mountFanFast (fm : Std.HashMap Nat Nat) (fallback : Nat)
    (word : List Nat) (span : Nat) (start : Fin 10) (back : Bool) (base : Int) : Mount :=
  let sign : ℤ := if back then -1 else 1
  let pin := fun j : Nat => ((base + sign * j) % 18).toNat
  let own := fun j : Nat => 18 + (pin j + (if back then 0 else 1)) % 18
  let shell := fun k : Nat => 36 + (((start.val : ℤ) + sign * k) % 10).toNat
  let pref := fun i : Nat => (word.take i).sum
  let fringe := (List.range word.length).flatMap fun k => (List.range (word.getD k 0)).map fun l =>
    let i := pref k + l
    faceFast fm fallback (own i) (own (i + 1)) (shell k)
  let rim := (List.range (word.length - 1)).map fun k =>
    faceFast fm fallback (shell k) (shell (k + 1)) (own (pref (k + 1)))
  ⟨((List.range (span + 1)).map pin ++ (List.range span).map own ++
    (List.range word.length).map shell ++ fringe ++ rim).toArray, base, back⟩

def mountCapFast (fm : Std.HashMap Nat Nat) (fallback : Nat) (e : CapEntry)
    (start : Fin 10) (back : Bool) (base : Int) : Mount :=
  let dir : ℤ := if back then -1 else 1
  let pin := fun j : Nat => ((base + dir * j) % 18).toNat
  let own := fun j : Nat => 18 + (pin j + (if back then 0 else 1)) % 18
  let shell := fun j : Nat => 36 + (((start.val : ℤ) + dir * j) % 10).toNat
  let geom := (List.range e.word.length).flatMap fun k =>
    let a := (e.word.take k).sum
    let count := e.word.getD k 0
    let fringe := (List.range count).map fun d =>
      let j := a + d
      if e.ear = (j : ℤ) then faceFast fm fallback (own j) (own (j + 1)) (own (j + 2))
      else if 0 ≤ e.ear ∧ e.ear + 1 = (j : ℤ) then faceFast fm fallback (shell k) (own (j - 1)) (own (j + 1))
      else faceFast fm fallback (shell k) (own j) (own (j + 1))
    fringe ++ (if k + 1 < e.word.length then [faceFast fm fallback (shell k) (shell (k + 1)) (own (a + count))] else [])
  ⟨((List.range (e.h + 1)).map pin ++ (List.range e.h).map own ++ (List.range e.word.length).map shell ++
      geom ++ [faceFast fm fallback (shell 0) (shell 1) (shell 2)]).toArray, base, back⟩

def matchFanWord (steps wordArr : Array Nat) (earSite : Option Nat) (s : Nat) (back : Bool) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let j := if back then (s + 10 - i % 10) % 10 else (s + i) % 10
    if earSite != some j && steps.getD j 0 == wordArr.getD i 0 then
      matchFanWord steps wordArr earSite s back i
    else false

def matchCapWord (steps wordArr : Array Nat) (s : Nat) (back : Bool) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let j := if back then (s + 10 - i % 10) % 10 else (s + i) % 10
    if steps.getD j 0 == wordArr.getD i 0 then
      matchCapWord steps wordArr s back i
    else false

def applyFanEntry (dirAdj undirAdj : Array Mask88) (fm : Std.HashMap Nat Nat) (fallback : Nat)
    (steps prefs : Array Nat) (earSite : Option Nat) (origin : Int)
    (s : Fin 10) (back : Bool) (M : Array Int) (e : FanEntry) : Option (Array Int) :=
  if !matchFanWord steps e.wordArr earSite s.val back e.wordArr.size then some M
  else
    let base : ℤ := (if back then (prefs.getD (s.val + 1) 0 : ℤ) else (prefs.getD s.val 0 : ℤ) - 1) - origin
    let fst : ℤ := if back then base - e.span else base
    let lst : ℤ := if back then base else base + e.span
    let turns : ℤ := lst / 18 - fst / 18
    let a : Fin 18 := residue fst
    let b : Fin 18 := residue lst
    let cur := get18 M a b + turns * unit
    if ¬(e.loI < cur ∧ cur ≤ e.hiI) then some M
    else
      match fanBookArr[e.index]? with
      | none => some M
      | some r =>
        let m := mountFanFast fm fallback e.word e.span s back base
        if attachedFast88 dirAdj undirAdj m r then
          relaxEdge18 M a b (e.loI - turns * unit)
        else some M

def applyCapEntry (undirAdj : Array Mask88) (fm : Std.HashMap Nat Nat) (fallback : Nat)
    (steps prefs : Array Nat) (origin : Int)
    (s : Fin 10) (back : Bool) (M : Array Int) (e : CapEntry) : Option (Array Int) :=
  if !matchCapWord steps e.wordArr s.val back e.wordArr.size then some M
  else
    let base : ℤ := (if back then (prefs.getD (s.val + 1) 0 : ℤ) else (prefs.getD s.val 0 : ℤ) - 1) - origin
    let fst : ℤ := if back then base - e.h else base
    let lst : ℤ := if back then base else base + e.h
    let turns : ℤ := lst / 18 - fst / 18
    let a : Fin 18 := residue fst
    let b : Fin 18 := residue lst
    let cur := get18 M a b + turns * unit
    if ¬(e.loI < cur ∧ cur ≤ e.hiI) then some M
    else
      match capBookArr[e.index]? with
      | none => some M
      | some p =>
        let m := mountCapFast fm fallback e s back base
        if boundFast88 undirAdj m p then
          relaxEdge18 M a b (e.loI - turns * unit)
        else some M

def foldOpt {α : Type*} (f : Array Int → α → Option (Array Int)) : List α → Array Int → Option (Array Int)
  | [], M => some M
  | x :: xs, M =>
    match f M x with
    | none => none
    | some M' => foldOpt f xs M'

def stepPosOne {α : Type*} (step : Fin 10 → Bool → Array Int → α → Option (Array Int))
    (buckets : Array (List α)) (steps : Array Nat) (M : Array Int) (s : Fin 10) (back : Bool) : Option (Array Int) :=
  let s0 := steps.getD s.val 0
  let s1 := steps.getD (if back then (s.val + 9) % 10 else (s.val + 1) % 10) 0
  let bkey := if s0 < 5 && s1 < 5 then s0 * 5 + s1 else 25
  match foldOpt (step s back) (buckets.getD bkey []) M with
  | none => none
  | some M' =>
    if bkey == 25 then some M'
    else foldOpt (step s back) (buckets.getD 25 []) M'

def stepPositions {α : Type*} (step : Fin 10 → Bool → Array Int → α → Option (Array Int))
    (buckets : Array (List α)) (steps : Array Nat) (M : Array Int) : Option (Array Int) :=
  foldOpt (fun M s =>
    foldOpt (fun M back => stepPosOne step buckets steps M s back) [false, true] M) (List.finRange 10) M

def fixLoop (fanStep : Fin 10 → Bool → Array Int → FanEntry → Option (Array Int))
    (capStep : Fin 10 → Bool → Array Int → CapEntry → Option (Array Int))
    (fb : Array (List FanEntry)) (cb : Array (List CapEntry)) (steps : Array Nat) :
    Nat → Array Int → Option (Array Int)
  | 0, M => some M
  | fuel + 1, M =>
    match stepPositions fanStep fb steps M with
    | none => none
    | some M1 =>
      match stepPositions capStep cb steps M1 with
      | none => none
      | some M2 => if M2 == M then some M2 else fixLoop fanStep capStep fb cb steps fuel M2

def runFastWithBucketsN (floydN fuel : Nat) (origin : Nat) (fb : Array (List FanEntry)) (cb : Array (List CapEntry))
    (undirAdj dirAdj : Array Mask88) (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : Option (Array Int) :=
  match floydLoop floydN (initMatrix88 undirAdj) with
  | none => none
  | some M0 =>
    let fm := buildFaceMap fs
    let fallback := 48 + fs.length
    let steps := r.steps.toArray
    let prefs : Array Nat := Array.ofFn fun i : Fin 11 => (r.steps.take i.val).sum
    let earSite := r.ear.map Prod.fst
    let oI : Int := (origin : Int)
    fixLoop
      (applyFanEntry dirAdj undirAdj fm fallback steps prefs earSite oI)
      (applyCapEntry undirAdj fm fallback steps prefs oI)
      fb cb steps fuel M0

def runFastWithAdj (origin : Nat) (undirAdj dirAdj : Array Mask88)
    (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : Option (Array Int) :=
  runFastWithBucketsN 18 6 origin fanBuckets capBuckets undirAdj dirAdj fs r

def runFastAt (origin : Nat) (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : Option (Array Int) :=
  let ws := K9.Shell.B18Actual.NineSource.wireRows fs
  runFastWithAdj origin (buildUndir88 ws) (buildDir88 ws) fs r

def fails (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  (runFastAt 0 fs r).isNone

/-! ### 4. Fast Lens check reusing UInt64 BFS and closed difference matrix -/

def fastLensAt (undir88 : Array Mask88) (M : Planar.Phases.B18Actual.PhaseBounds.Matrix)
    (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let balls : Array (Array Mask88) := Array.ofFn fun u : Fin 88 =>
    if u.val < 36 then #[] else fastBalls88 undir88 u.val
  let hasP (l : Lenses.B18Actual.LensCells.Lens) : Bool :=
    let bm := (balls.getD l.site #[]).getD l.legs default
    m88Test bm l.first.pin.val && m88Test bm l.last.pin.val
  (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.motifs fs r).any fun w =>
    hasP w.left && hasP w.right &&
    m88Test ((balls.getD w.right.site #[]).getD w.cost default) w.left.site &&
    (Lenses.B18Actual.LensSearch.search M w 4 (Lenses.B18Actual.LensCells.root M w)).any
      (fun t => t.check M w (Lenses.B18Actual.LensCells.root M w))

/-! ### 5. Fast Schur accumulation, pure-Int price verifier, and fast Directed gate -/

def accumChords : List Classification.UnifiedKernels.SparseStars.Edge → Array Nat → Array Nat
  | [], acc => acc
  | (i, j, w) :: es, acc =>
    if h : i < 18 ∧ j < 18 ∧ i ≠ j then
      let a := (Planar.Phases.B18Actual.PhaseRods.arcOf ⟨i, h.1⟩ ⟨j, h.2.1⟩).val
      accumChords es (acc.set! a (acc.getD a 0 + w))
    else accumChords es acc

def fastConductTable (es : List Classification.UnifiedKernels.SparseStars.Edge) : Array Nat :=
  accumChords (Classification.UnifiedKernels.SparseStars.run K9.Shell.Unequal.B18Actual.NineUnequal.pivots es)
    (Array.replicate 153 0)

def srcArr : Array Nat := Array.ofFn fun a : Fin 153 => (Four.B18Actual.FourCircle.src a.val).val
def dstArr : Array Nat := Array.ofFn fun a : Fin 153 => (Four.B18Actual.FourCircle.dst a.val).val

private theorem useGap_prefix : ∀ (a : Fin 153) (j : Fin 18),
    Four.B18Actual.FourAngle.useGap a.val j =
    (((if (Four.B18Actual.FourCircle.dst a.val).val < (Four.B18Actual.FourCircle.src a.val).val then 1 else 0) +
      (if (Four.B18Actual.FourCircle.src a.val).val ≤ j.val then 1 else 0) -
      (if (Four.B18Actual.FourCircle.dst a.val).val ≤ j.val then 1 else 0) : Int) : ℚ) := by
  native_decide

def priceLoop (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (o : Array Chords.B18Actual.TenChordSupport.Offer) (moves : Array Int) :
    Nat → Array Int → Int → Int → Int → Array Int × Int × Int × Int
  | 0, diff, wrap, ic, cc => (diff, wrap, ic, cc)
  | a + 1, diff, wrap, ic, cc =>
    let ga := gArr.getD a 0
    let mv := moves.getD a 0
    let (w0, ic') :=
      if ga == 0 then (mv, ic)
      else
        let ln := Chords.B18Actual.TenChordSupport.line (o.getD a default)
        (mv + (ga : Int) * ln.slope, ic + (ga : Int) * ln.intercept)
    let cc' :=
      if mv == 0 then cc
      else
        let af : Planar.Phases.B18Actual.PhaseBounds.Chord := Fin.ofNat 153 a
        let bd := if 0 ≤ mv then Planar.Phases.B18Actual.PhaseBounds.upper M af else Planar.Phases.B18Actual.PhaseBounds.lower M af
        cc + mv * bd
    let (diff', wrap') :=
      if w0 == 0 then (diff, wrap)
      else
        let s := srcArr.getD a 0
        let d := dstArr.getD a 0
        let d1 := diff.set! s (diff.getD s 0 + w0)
        let d2 := d1.set! d (d1.getD d 0 - w0)
        (d2, if d < s then wrap + w0 else wrap)
    priceLoop M gArr o moves a diff' wrap' ic' cc'

def prefixLoop (diff : Array Int) : Nat → Int → Array Int → Array Int
  | 0, _, c => c
  | k + 1, cur, c =>
    let j := 17 - k
    let cur' := cur + diff.getD j 0
    prefixLoop diff k cur' (c.set! j cur')

def negSumLoop (c : Array Int) (lvl : Int) : Nat → Int → Int
  | 0, acc => acc
  | j + 1, acc =>
    let v := c.getD j 0 - lvl
    negSumLoop c lvl j (if v < 0 then acc + v else acc)

def fastPriceLevel (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (o : Array Chords.B18Actual.TenChordSupport.Offer) (moves : Array Int) : Int × Int × Int × Int :=
  let (diff, wrap, ic, cc) := priceLoop M gArr o moves 153 (Array.replicate 18 0) 0 0 0
  let c := prefixLoop diff 18 wrap (Array.replicate 18 0)
  let lvl := (c.toList.mergeSort (fun x y => decide (x ≤ y))).getD 14 0
  let neg := negSumLoop c lvl 18 0
  (ic, cc, lvl, neg)

def fastPriceCheck (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (o : Array Chords.B18Actual.TenChordSupport.Offer) (moves : Array Int) : Bool :=
  let (ic, cc, lvl, neg) := fastPriceLevel M gArr o moves
  let fl : ℚ := ((ic - cc : Int) : ℚ) / (10^18 : ℚ) +
    (lvl : ℚ) / (10^12 : ℚ) + Four.B18Actual.FourAngle.gapCap * (neg : ℚ) / (10^12 : ℚ)
  decide ((Planar.Phases.B18Actual.PhaseRods.unit : ℚ) * upperRadiusQ ^ 2 < fl)

def fastPaid (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (o : Array Chords.B18Actual.TenChordSupport.Offer) (moves : Array Int) : Bool :=
  fastPriceCheck M gArr o moves &&
    (List.finRange 153).all fun a =>
      gArr.getD a.val 0 == 0 ||
        (Chords.B18Actual.TenChordSupport.valid (o.getD a.val default) &&
          decide ((TenDirected.asLine o a).lo ≤ Planar.Phases.B18Actual.PhaseBounds.lower M a ∧
            Planar.Phases.B18Actual.PhaseBounds.upper M a ≤ (TenDirected.asLine o a).hi))

def fastCenter (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) : Array Int := Id.run do
  let mut c := Array.replicate 18 (0 : Int)
  for j in [:18] do
    let jf : Fin 18 := Fin.ofNat 18 j
    let mut s : Int := 0
    for i in [:18] do
      let if' : Fin 18 := Fin.ofNat 18 i
      s := s + (Planar.Phases.B18Actual.PhaseBounds.val M if' jf - Planar.Phases.B18Actual.PhaseBounds.val M jf if')
    c := c.set! j (s / 36)
  let c0 := c.getD 0 0
  return c.map (fun v => v - c0)

def fastGuesses (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat) (x : Array Int) :
    Array Chords.B18Actual.TenChordSupport.Offer :=
  Array.ofFn fun a : Planar.Phases.B18Actual.PhaseBounds.Chord =>
    if gArr.getD a.val 0 == 0 then default
    else
      Chords.B18Actual.TenChordSupport.propose
        ((Planar.Phases.B18Actual.PhaseBounds.lower M a / 1000).toNat)
        ((-(-(Planar.Phases.B18Actual.PhaseBounds.upper M a) / 1000)).toNat)
        (x.getD (dstArr.getD a.val 0) 0 - x.getD (srcArr.getD a.val 0) 0 + Planar.Phases.B18Actual.PhaseBounds.wrapTick a)

def fastImbalance (gArr : Array Nat) (o : Array Chords.B18Actual.TenChordSupport.Offer) : Array Int := Id.run do
  let mut bal := Array.replicate 18 (0 : Int)
  for a in [:153] do
    let ga := gArr.getD a 0
    if ga != 0 then
      let p : Int := (ga : Int) * (Chords.B18Actual.TenChordSupport.line (o.getD a default)).slope
      let s := srcArr.getD a 0
      let d := dstArr.getD a 0
      bal := bal.set! d (bal.getD d 0 + p)
      bal := bal.set! s (bal.getD s 0 - p)
  return bal

def fastTransport (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (x bal : Array Int) : Array Int := Id.run do
  let mut pos : List (Fin 18) := []
  let mut neg : List (Fin 18) := []
  for i in List.finRange 18 do
    let b := bal.getD i.val 0
    if 0 < b then pos := i :: pos
    else if b < 0 then neg := i :: neg
  let pairs := (pos.flatMap fun i => neg.map fun j => (i, j)).mergeSort fun (i, j) (k, l) =>
    decide (Planar.Phases.B18Actual.PhaseBounds.val M i j + x.getD i.val 0 - x.getD j.val 0 ≤
      Planar.Phases.B18Actual.PhaseBounds.val M k l + x.getD k.val 0 - x.getD l.val 0)
  return (pairs.foldl TenDirected.send (bal, Array.replicate 153 0)).2

def fastAttempt (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat) : Bool :=
  let x := fastCenter M
  let o := fastGuesses M gArr x
  let bal := fastImbalance gArr o
  fastPaid M gArr o (fastTransport M x bal)

def fastSupply (f : TenTension.Flow) (gArr : Array Nat) (pool : Array (List TenTension.Piece)) : Array Int :=
  let start := (List.finRange 153).foldl (fun x a =>
    let ga := gArr.getD a.val 0
    if ga == 0 then x
    else
      let v : Int := (ga : Int) * TenTension.derivative (((pool.getD a.val []).headD default).offer)
      TenTension.add (TenTension.add x (srcArr.getD a.val 0) (-v)) (dstArr.getD a.val 0) v) (Array.replicate 18 0)
  f.foldl (fun x r => TenTension.add (TenTension.add x r.first (-r.used)) r.last r.used) start

def fastArcs (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (pool : Array (List TenTension.Piece)) (p : Array Int) : TenTension.Flow :=
  let f := ((List.finRange 153).flatMap fun a =>
    let ga := gArr.getD a.val 0
    if ga == 0 then [] else TenTension.hinges p a ga (pool.getD a.val [])).toArray
  let cap := (fastSupply f gArr pool).foldl (fun v d => v + |d|) 1
  let ds := (List.finRange 18).flatMap fun i => (List.finRange 18).filterMap fun j =>
    if i = j then none else some (⟨i.val, j.val, cap, Planar.Phases.B18Actual.PhaseBounds.val M i j, 0, 153⟩ : TenTension.Arc)
  f ++ ds.toArray

def fastTension (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat) : Bool :=
  let H : Array (List TenTension.Piece) := Array.ofFn fun a : Planar.Phases.B18Actual.PhaseBounds.Chord =>
    if gArr.getD a.val 0 == 0 then [] else TenTension.hull M a
  let x := fastCenter M
  let F := fastArcs M gArr H x
  let s := TenTension.iterate (min 400 (12 * F.size + 1)) ⟨fastSupply F gArr H, x, F⟩
  let force := Array.ofFn fun a : Planar.Phases.B18Actual.PhaseBounds.Chord =>
    let ga := gArr.getD a.val 0
    if ga == 0 then 0 else (ga : Int) * TenTension.derivative (((H.getD a.val []).headD default).offer)
  let (coeff, route) := s.flows.foldl (fun (state : Array Int × Array Int) e =>
    if e.group < 153 then (TenTension.add state.1 e.group e.used, state.2)
    else (state.1, TenTension.add state.2 (18 * e.first + e.last) e.used)) (force, Array.replicate 324 0)
  let blend : Array TenConvexSupport.Blend := Array.ofFn fun a : Planar.Phases.B18Actual.PhaseBounds.Chord =>
    let ga := gArr.getD a.val 0
    if ga == 0 then
      let o : Chords.B18Actual.TenChordSupport.Offer :=
        ⟨(Planar.Phases.B18Actual.PhaseBounds.lower M a / 1000).toNat,
         (-(-(Planar.Phases.B18Actual.PhaseBounds.upper M a) / 1000)).toNat, 0⟩
      if TenConvexSupport.applies M a o then ⟨o, o, 0⟩
      else TenTension.mix 0 0 (TenTension.hull M a)
    else TenTension.mix ga (coeff.getD a.val 0) (H.getD a.val [])
  let dual := Array.ofFn fun a : Planar.Phases.B18Actual.PhaseBounds.Chord =>
    let i := srcArr.getD a.val 0
    let j := dstArr.getD a.val 0
    route.getD (18 * i + j) 0 - route.getD (18 * j + i) 0
  TenConvexSupport.paid M (fun a => gArr.getD a.val 0) blend dual

def fastIncidence (C : Finset Stars.B18Actual.TenStarGeometry.Tile) : Array Nat :=
  Array.ofFn fun i : Fin 10 => Directed.B18Actual.TenDirectedRoles.incidence C i.val

def fastTyp (incC : Array Nat) (r : Fans.B18Actual.FanChart.Ring) (v : Nat) : Int × Int :=
  if v ≥ 46 then (-1, ((v - 46 : Nat) : Int))
  else if v ≥ 36 then ((r.steps.getD (v - 36) 0 : Int), (incC.getD ((v - 36) % 10) 0 : Int))
  else (-2, 0)

def fastPins (incC : Array Nat) (p : Directed.B18Actual.TenDirectedRoles.Port) : List Directed.B18Actual.TenDirectedRoles.Role :=
  let n : Int := p.width
  let d : Int := incC.getD (p.shell % 10) 0
  [[0, n, d, p.slot], [0, n, d, p.width - 1 - p.slot]]

def fastOutgoing (incC : Array Nat) (ear : Bool) (p : Directed.B18Actual.TenDirectedRoles.Port) (e : Nat) :
    List Directed.B18Actual.TenDirectedRoles.Role :=
  let n : Int := p.width
  let d : Int := incC.getD (p.shell % 10) 0
  let j : Int := p.slot
  let k : Int := p.width - 1 - p.slot
  if ear ∧ e < 2 then (List.range 3).map fun s => [1, e, s, n, j, d]
  else [[2, n, d, min j k], [3, n, d, j], [3, n, d, k]]

def fastCollar (incC : Array Nat) (r : Fans.B18Actual.FanChart.Ring) (f : List Nat) :
    List Directed.B18Actual.TenDirectedRoles.Role :=
  let a := fastTyp incC r (f.getD 0 0)
  let b := fastTyp incC r (f.getD 2 0)
  [[4, a.1, a.2, b.1, b.2], 5 :: Directed.B18Actual.TenDirectedRoles.ordered a b, [4, b.1, b.2, a.1, a.2]]

def fastCentral (incC : Array Nat) (r : Fans.B18Actual.FanChart.Ring) (f : List Nat) :
    List Directed.B18Actual.TenDirectedRoles.Role :=
  (List.range 3).map fun j =>
    let v := fastTyp incC r (f.getD j 0)
    6 :: v.1 :: v.2 :: Directed.B18Actual.TenDirectedRoles.ordered
      (fastTyp incC r (f.getD ((j + 1) % 3) 0)) (fastTyp incC r (f.getD ((j + 2) % 3) 0))

def fastKeys (incC : Array Nat) (rowsC : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :
    List Directed.B18Actual.TenDirectedRoles.Role :=
  let p := Directed.B18Actual.TenDirectedRoles.portList r
  p.flatMap (fastPins incC) ++ p.zipIdx.flatMap (fun (s, i) => fastOutgoing incC r.ear.isSome s i) ++
    ((Fans.B18Actual.FanChart.outer r).drop 18).flatMap (fastCollar incC r) ++ rowsC.flatMap (fastCentral incC r)

def fastWeights (book : Directed.B18Actual.TenDirectedRoles.Bank) (incC : Array Nat)
    (rowsC : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : List Nat :=
  (fastKeys incC rowsC r).map (fun k => book.getD k 1000)

def fastDirectedBank0 : Directed.B18Actual.TenDirectedRoles.Bank := TenOrderedPrices.bank 0

def fastDirectedWith (C : Finset Stars.B18Actual.TenStarGeometry.Tile) (incC : Array Nat) (rowsC : List (List Nat))
    (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let fs := Fans.B18Actual.FanChart.outer r ++ rowsC
  if !TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame r) fs
      (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word r)) then
    false
  else
    match runFastAt (Fans.B18Actual.FanChart.origin r) fs r with
    | none => true
    | some Mraw =>
      let M := outFast Mraw
      let ws := fastWeights fastDirectedBank0 incC rowsC r
      let es := Planar.Phases.B18Actual.PhaseRods.original fs ws
      if decide (ws.length = 156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff es ≤ Planar.Phases.B18Actual.PhaseRods.unit) then
        let tbl := fastConductTable es
        fastAttempt M tbl || fastTension M tbl
      else false

def fastDirected (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  fastDirectedWith C (fastIncidence C) (Planar.Mesh.B18Actual.RawMesh.rows C) r

/-! ### 6. Kernel-verified soundness proofs -/

def fastDirectedRestWith (C : Finset Stars.B18Actual.TenStarGeometry.Tile) (incC : Array Nat)
    (rowsC : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let fs := Fans.B18Actual.FanChart.outer r ++ rowsC
  if !TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame r) fs
      (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word r)) then
    false
  else
    match runFastAt (Fans.B18Actual.FanChart.origin r) fs r with
    | none => true
    | some Mraw =>
      let M := outFast Mraw
      [1, 2, 3].any fun idx =>
        let bk := TenOrderedPrices.bank (Fin.ofNat 4 idx)
        let ws := fastWeights bk incC rowsC r
        let es := Planar.Phases.B18Actual.PhaseRods.original fs ws
        if decide (ws.length = 156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff es ≤ Planar.Phases.B18Actual.PhaseRods.unit) then
          let tbl := fastConductTable es
          fastAttempt M tbl || fastTension M tbl
        else false

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B = 18} {fs : List (List Nat)}

private theorem part_hspec (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (a b : Fin 18) :
    (F.phase b - F.phase a) * 1000000 ≤ (Lenses.B18Actual.LensWindows.raw fs a b : ℝ) := by
  have hclose_le : ∀ (ks : List (Fin 18)) (M : Array (Array ℤ)) (i j : Fin 18),
      Exact.Root.IntegerDifferenceClosure.matrixGet scale
        (ks.foldl (Exact.Root.IntegerDifferenceClosure.relax scale) M) i j ≤
      Exact.Root.IntegerDifferenceClosure.matrixGet scale M i j := by
    intro ks; induction ks with
    | nil => intro M i j; exact le_refl _
    | cons k rest ih =>
      intro M i j; simp only [List.foldl_cons]
      exact (ih _ i j).trans (by
        rw [Exact.Root.IntegerDifferenceClosure.relax, Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
        exact min_le_left _ _)
  have hclosed_le_raw : Exact.Root.IntegerDifferenceClosure.matrixGet scale (Lenses.B18Actual.LensWindows.closed fs) a b ≤ Lenses.B18Actual.LensWindows.raw fs a b := by
    rw [← Lenses.B18Actual.LensWindows.matrix_eq fs a b]
    exact hclose_le (List.finRange 18) (Lenses.B18Actual.LensWindows.matrix fs) a b
  have hfb := Lenses.B18Actual.LensWindows.frame_bounds (V := V) F a b
  have hcr : (Exact.Root.IntegerDifferenceClosure.matrixGet scale (Lenses.B18Actual.LensWindows.closed fs) a b : ℝ) ≤ (Lenses.B18Actual.LensWindows.raw fs a b : ℝ) := by
    exact_mod_cast hclosed_le_raw
  linarith only [hfb, hcr]

private theorem part_hraw_le (a b : Fin 18) (rm : ReachMasks88)
    (h4 : m88Test rm.m4 b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val 4)
    (h6 : m88Test rm.m6 b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val 6)
    (h8 : m88Test rm.m8 b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val 8) :
    (Lenses.B18Actual.LensWindows.raw fs a b : Int) ≤
      min (min (coarse a b) (min
        (if decide (coarse a b + ticks .four < scale) && m88Test rm.m4 b.val then ticks .four else coarse a b)
        (min (if decide (coarse a b + ticks .six < scale) && m88Test rm.m6 b.val then ticks .six else coarse a b)
             (if decide (coarse a b + ticks .eight < scale) && m88Test rm.m8 b.val then ticks .eight else coarse a b))) -
        seam a b * scale) (seam b a * scale) := by
  have hmin (k : LengthBand) (m : Mask88)
      (hm : m88Test m b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val k.steps) :
      min (coarse a b) (Lenses.B18Actual.LensWindows.limit fs a b k) ≤
        min (coarse a b) (if decide (coarse a b + ticks k < scale) && m88Test m b.val then ticks k else coarse a b) := by
    unfold Lenses.B18Actual.LensWindows.limit Lenses.B18Actual.LensWindows.enabled
    by_cases hc : coarse a b + ticks k < scale ∧ m88Test m b.val = true
    · have h1 : decide (coarse a b + ticks k < scale ∧ b.val ∈ K8.B18Actual.EightPath.reaches fs a.val k.steps) = true :=
        decide_eq_true ⟨hc.1, hm hc.2⟩
      have h2 : (decide (coarse a b + ticks k < scale) && m88Test m b.val) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc.1, hc.2⟩
      rw [h1, h2]
    · have h2 : (decide (coarse a b + ticks k < scale) && m88Test m b.val) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hc1 : coarse a b + ticks k < scale
        · right; exact Bool.eq_false_iff.mpr fun hm2 => hc ⟨hc1, hm2⟩
        · left; exact decide_eq_false hc1
      rw [h2]; simp
  have hmono : ∀ {c l4 l6 l8 r4 r6 r8 s1 s2 : Int},
      min c l4 ≤ min c r4 → min c l6 ≤ min c r6 → min c l8 ≤ min c r8 →
      min (min c (min l4 (min l6 l8)) - s1) s2 ≤ min (min c (min r4 (min r6 r8)) - s1) s2 := by
    intros; omega
  exact hmono (hmin .four _ h4) (hmin .six _ h6) (hmin .eight _ h8)

private theorem part_wrap_adj (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (a : Fin 18) :
    (F.phase (a + 1) - F.phase a) * 1000000000 ≤
      ((69966142 - if a + 1 < a then unit else 0 : Int) : ℝ) := by
  have hmax := F.maximum a
  unfold Four.B18Actual.FourCircle.gaps Four.B18Actual.FourCircle.wrap at hmax
  by_cases hwrap : a + 1 < a <;> simp [hwrap, maxTurn, unit] at hmax ⊢ <;> linarith only [hmax]

private theorem part_wrap_ite (a b : Fin 18) (d : Int) (phaseDiff : ℝ)
    (hd : phaseDiff * 1000000000 ≤ (d : ℝ))
    (hadj : b = a + 1 → phaseDiff * 1000000000 ≤ ((69966142 - if b < a then unit else 0 : Int) : ℝ)) :
    phaseDiff * 1000000000 ≤
      ((if decide (b = a + 1) then min d (69966142 - if b < a then unit else 0) else d : Int) : ℝ) := by
  by_cases h : b = a + 1
  · rw [ite_eq_left_iff.mpr (fun hk => (hk (decide_eq_true h)).elim), Int.cast_min]
    exact le_min hd (hadj h)
  · rw [ite_eq_right_iff.mpr (fun hk => (h (of_decide_eq_true hk)).elim)]
    exact hd

private theorem initEntryFast_mk (c s1 s2 : Int) (u4 u6 u8 isS : Bool) (wu : Int)
    (rm : ReachMasks88) (b : Nat) :
    initEntryFast ⟨c, s1, s2, u4, u6, u8, isS, wu⟩ rm b =
      if isS then min (1000 * min (min c (min
        (if u4 && m88Test rm.m4 b then ticks .four else c)
        (min (if u6 && m88Test rm.m6 b then ticks .six else c)
             (if u8 && m88Test rm.m8 b then ticks .eight else c))) - s1) s2) (69966142 - wu)
      else 1000 * min (min c (min
        (if u4 && m88Test rm.m4 b then ticks .four else c)
        (min (if u6 && m88Test rm.m6 b then ticks .six else c)
             (if u8 && m88Test rm.m8 b then ticks .eight else c))) - s1) s2 := rfl

private theorem pure_real_step (diff : ℝ) (r : Int) (hr : diff * 1000000 ≤ (r : ℝ)) :
    diff * 1000000000 ≤ ((1000 * r : Int) : ℝ) := by
  rw [Int.cast_mul, Int.cast_ofNat]
  linarith only [hr]

private theorem initEntryFast_bound (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (a b : Fin 18)
    (rm : ReachMasks88)
    (h4 : m88Test rm.m4 b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val 4)
    (h6 : m88Test rm.m6 b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val 6)
    (h8 : m88Test rm.m8 b.val = true → b.val ∈ K8.B18Actual.EightPath.reaches fs a.val 8) :
    (F.phase b - F.phase a) * 1000000000 ≤ (initEntryFast (mkInitPair a b) rm b.val : ℝ) := by
  rw [mkInitPair.eq_1, initEntryFast_mk]
  have hraw_le := part_hraw_le (fs := fs) a b rm h4 h6 h8
  have hrawR : (F.phase b - F.phase a) * 1000000 ≤ _ :=
    (part_hspec (V := V) F a b).trans (Int.cast_le.mpr hraw_le)
  have hprior := pure_real_step (F.phase b - F.phase a) _ hrawR
  exact part_wrap_ite a b _ (F.phase b - F.phase a) hprior
    (fun h => by subst b; exact part_wrap_adj (V := V) F a)

private theorem initMatrix88_valid (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) :
    Valid18 F.phase (initMatrix88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs))) := by
  intro a b
  dsimp only [get18, initMatrix88]
  have hidx : a.val * 18 + b.val < 324 := by omega
  rw [ofFn_getD _ (a.val * 18 + b.val) hidx unit]
  have hdiv : (a.val * 18 + b.val) / 18 = a.val := by omega
  have hmod : (a.val * 18 + b.val) % 18 = b.val := by omega
  dsimp only
  rw [hdiv, hmod, ofFn_getD _ a.val a.isLt default, initBaseArr_getD]
  have hreach := reachFor88_sound fs a.val
  exact initEntryFast_bound (V := V) F a b _ (hreach.1 b.val) (hreach.2.1 b.val) (hreach.2.2 b.val)

private theorem foldOpt_valid {α : Type*} {x : Fin 18 → ℝ}
    {f : Array Int → α → Option (Array Int)}
    {P : α → Prop}
    (hf : ∀ M, Valid18 x M → ∀ a, P a → match f M a with | none => False | some M' => Valid18 x M')
    (xs : List α) (hxs : ∀ a ∈ xs, P a) {M : Array Int} (hM : Valid18 x M) :
    match foldOpt f xs M with
    | none => False
    | some M' => Valid18 x M' := by
  induction xs generalizing M with
  | nil => exact hM
  | cons a rest ih =>
    unfold foldOpt
    have h1 := hf M hM a (hxs a (List.mem_cons_self ..))
    cases h : f M a with
    | none => rw [h] at h1; exact h1
    | some M' => rw [h] at h1; exact ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) h1

private theorem applyFanEntry_valid
    (F : Lenses.B18Actual.LensWindows.Frame V.rho fs)
    (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (same : ∀ i, N.phase i = lifted F.phase i)
    (fm : Std.HashMap Nat Nat) (fallback : Nat) (steps prefs : Array Nat) (earSite : Option Nat) (origin : Int)
    (s : Fin 10) (back : Bool) (M : Array Int) (hM : Valid18 F.phase M)
    (e : FanEntry) (hok : fanEntryOk e = true) :
    match applyFanEntry (buildDir88 (K9.Shell.B18Actual.NineSource.wireRows fs))
        (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) fm fallback steps prefs earSite origin s back M e with
    | none => False
    | some M' => Valid18 F.phase M' := by
  unfold applyFanEntry
  dsimp only
  by_cases hmw : matchFanWord steps e.wordArr earSite s.val back e.wordArr.size = false
  · simp only [hmw, Bool.not_false, ↓reduceIte]; exact hM
  · have hmwT : matchFanWord steps e.wordArr earSite s.val back e.wordArr.size = true :=
      Bool.eq_true_of_not_eq_false hmw
    simp only [hmwT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let base : ℤ := (if back then (prefs.getD (s.val + 1) 0 : ℤ) else (prefs.getD s.val 0 : ℤ) - 1) - origin
    let fst : ℤ := if back then base - e.span else base
    let lst : ℤ := if back then base else base + e.span
    let turns : ℤ := lst / 18 - fst / 18
    let a : Fin 18 := residue fst
    let b : Fin 18 := residue lst
    let cur := get18 M a b + turns * unit
    by_cases hcur' : ¬(e.loI < cur ∧ cur ≤ e.hiI)
    · have hcur'' := hcur'; dsimp only [cur, turns, a, b, fst, lst, base] at hcur''
      simp only [hcur'']; exact hM
    · have hcur'' := hcur'; dsimp only [cur, turns, a, b, fst, lst, base] at hcur''
      simp only [hcur'', ↓reduceIte]
      have hcur : e.loI < cur ∧ cur ≤ e.hiI := not_not.mp hcur'
      cases hlook : fanBookArr[e.index]? with
      | none => exact hM
      | some r =>
        dsimp only
        unfold fanEntryOk at hok
        rw [hlook] at hok
        obtain ⟨hsp, hlohi⟩ := Bool.and_eq_true_iff.mp hok
        have hspan : r.span = e.span := eq_of_beq hsp
        obtain ⟨hlo_eq, hhi_eq⟩ := of_decide_eq_true hlohi
        let m := mountFanFast fm fallback e.word e.span s back base
        by_cases hatt : attachedFast88 (buildDir88 (K9.Shell.B18Actual.NineSource.wireRows fs))
            (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) m r = true
        · have hatt' := hatt; dsimp only [m, base] at hatt'
          simp only [hatt', ↓reduceIte]
          have hmem : r ∈ Fans.Window.B18Actual.FanArc.book := by
            have hget : Fans.Window.B18Actual.FanArc.book[e.index]? = some r := by
              simpa only [fanBookArr, List.getElem?_toArray] using hlook
            exact List.mem_of_getElem? hget
          have hattach : attached 18 (K9.Shell.B18Actual.NineSource.wireRows fs) m r = true :=
            attachedFast88_sound _ m r hatt
          have hfst : Fans.Window.B18Actual.FanClosure.first m r = fst := by
            cases back <;> simp [Fans.Window.B18Actual.FanClosure.first, fst, m, mountFanFast, Mount.index, hspan]
          have hlst : Fans.Window.B18Actual.FanClosure.last m r = lst := by
            cases back <;> simp [Fans.Window.B18Actual.FanClosure.last, lst, m, mountFanFast, Mount.index, hspan]
          have hturns : Fans.Window.B18Actual.FanClosure.turns m r = turns := by
            rw [Fans.Window.B18Actual.FanClosure.turns, hfst, hlst]
          have hsigned : angle N m r.span - angle N m 0 =
              F.phase (residue (Fans.Window.B18Actual.FanClosure.last m r)) -
              F.phase (residue (Fans.Window.B18Actual.FanClosure.first m r)) +
              (Fans.Window.B18Actual.FanClosure.turns m r : ℝ) := by
            cases hback : m.back <;>
              simp only [angle, Fans.Window.B18Actual.FanClosure.first, Fans.Window.B18Actual.FanClosure.last,
                Fans.Window.B18Actual.FanClosure.turns, hback, Bool.false_eq_true, ite_true, ite_false, same,
                Fans.Window.B18Actual.FanMount.lifted, Int.cast_sub] <;> ring
          have hub : angle N m r.span - angle N m 0 ≤ (r.hi : ℝ) := by
            rw [hsigned, hfst, hlst, hturns]
            have hle_hi : get18 M a b + turns * unit ≤ ⌊r.hi * 1000000000⌋ := by
              rw [hhi_eq]; exact hcur.2
            have hle_hiR : ((get18 M a b : Int) : ℝ) + (turns : ℝ) * 1000000000 ≤ (r.hi : ℝ) * 1000000000 := by
              have h1 : ((get18 M a b + turns * unit : Int) : ℝ) ≤ ((⌊r.hi * 1000000000⌋ : Int) : ℝ) := by
                exact_mod_cast hle_hi
              have h2 : ((⌊r.hi * 1000000000⌋ : Int) : ℝ) ≤ (r.hi : ℝ) * 1000000000 := by
                have hq : ((⌊r.hi * 1000000000⌋ : Int) : ℚ) ≤ r.hi * 1000000000 := Int.floor_le _
                exact_mod_cast hq
              simp only [Int.cast_add, Int.cast_mul, unit, Int.cast_ofNat] at h1
              linarith only [h1, h2]
            have hMab := hM a b
            linarith only [hMab, hle_hiR]
          have hpaid := Fans.Window.B18Actual.FanMount.upper N m r hmem hattach hub
          rw [hsigned, hfst, hlst, hturns] at hpaid
          have hw : (F.phase b - F.phase a) * 1000000000 ≤ ((e.loI - turns * unit : Int) : ℝ) := by
            have hceil : (r.lo : ℝ) * 1000000000 ≤ (e.loI : ℝ) := by
              rw [← hlo_eq]
              have hq : r.lo * 1000000000 ≤ ((⌈r.lo * 1000000000⌉ : Int) : ℚ) := Int.le_ceil _
              exact_mod_cast hq
            push_cast [unit]
            linarith only [hpaid, hceil]
          exact relaxEdge18_valid hM hw
        · have hatt' := hatt; dsimp only [m, base] at hatt'
          simp only [hatt']; exact hM

private theorem applyCapEntry_valid
    (F : Lenses.B18Actual.LensWindows.Frame V.rho fs)
    (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (same : ∀ i, N.phase i = lifted F.phase i)
    (fm : Std.HashMap Nat Nat) (fallback : Nat) (steps prefs : Array Nat) (origin : Int)
    (s : Fin 10) (back : Bool) (M : Array Int) (hM : Valid18 F.phase M)
    (e : CapEntry) (hok : capEntryOk e = true) :
    match applyCapEntry (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs))
        fm fallback steps prefs origin s back M e with
    | none => False
    | some M' => Valid18 F.phase M' := by
  unfold applyCapEntry
  dsimp only
  by_cases hmw : matchCapWord steps e.wordArr s.val back e.wordArr.size = false
  · simp only [hmw, Bool.not_false, ↓reduceIte]; exact hM
  · have hmwT : matchCapWord steps e.wordArr s.val back e.wordArr.size = true :=
      Bool.eq_true_of_not_eq_false hmw
    simp only [hmwT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let base : ℤ := (if back then (prefs.getD (s.val + 1) 0 : ℤ) else (prefs.getD s.val 0 : ℤ) - 1) - origin
    let fst : ℤ := if back then base - e.h else base
    let lst : ℤ := if back then base else base + e.h
    let turns : ℤ := lst / 18 - fst / 18
    let a : Fin 18 := residue fst
    let b : Fin 18 := residue lst
    let cur := get18 M a b + turns * unit
    by_cases hcur' : ¬(e.loI < cur ∧ cur ≤ e.hiI)
    · have hcur'' := hcur'; dsimp only [cur, turns, a, b, fst, lst, base] at hcur''
      simp only [hcur'']; exact hM
    · have hcur'' := hcur'; dsimp only [cur, turns, a, b, fst, lst, base] at hcur''
      simp only [hcur'', ↓reduceIte]
      have hcur : e.loI < cur ∧ cur ≤ e.hiI := not_not.mp hcur'
      cases hlook : capBookArr[e.index]? with
      | none => exact hM
      | some p =>
        dsimp only
        unfold capEntryOk at hok
        rw [hlook] at hok
        obtain ⟨hh, hlohi⟩ := Bool.and_eq_true_iff.mp hok
        have hheq : p.h = e.h := eq_of_beq hh
        obtain ⟨hlo_eq, hhi_eq⟩ := of_decide_eq_true hlohi
        let m := mountCapFast fm fallback e s back base
        let iv := Price.interval p
        by_cases hbd : boundFast88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) m p = true
        · have hbd' := hbd; dsimp only [m, base] at hbd'
          simp only [hbd', ↓reduceIte]
          have hmem : p ∈ Caps.Force.B18Actual.CapForce.book := by
            have hget : Caps.Force.B18Actual.CapForce.book[e.index]? = some p := by
              simpa only [capBookArr, List.getElem?_toArray] using hlook
            exact List.mem_of_getElem? hget
          have hbound : Caps.Force.B18Actual.CapForce.bound 18 (K9.Shell.B18Actual.NineSource.wireRows fs) m p = true :=
            boundFast88_sound _ m p hbd
          have hfst : Fans.Window.B18Actual.FanClosure.first m iv = fst := by
            cases back <;> simp [Fans.Window.B18Actual.FanClosure.first, fst, iv, Price.interval, m, mountCapFast, Mount.index, hheq]
          have hlst : Fans.Window.B18Actual.FanClosure.last m iv = lst := by
            cases back <;> simp [Fans.Window.B18Actual.FanClosure.last, lst, iv, Price.interval, m, mountCapFast, Mount.index, hheq]
          have hturns : Fans.Window.B18Actual.FanClosure.turns m iv = turns := by
            rw [Fans.Window.B18Actual.FanClosure.turns, hfst, hlst]
          have hsigned : angle N m p.h - angle N m 0 =
              F.phase (residue (Fans.Window.B18Actual.FanClosure.last m iv)) -
              F.phase (residue (Fans.Window.B18Actual.FanClosure.first m iv)) +
              (Fans.Window.B18Actual.FanClosure.turns m iv : ℝ) := by
            have hsp : iv.span = p.h := rfl
            rw [← hsp]
            cases hback : m.back <;>
              simp only [angle, Fans.Window.B18Actual.FanClosure.first, Fans.Window.B18Actual.FanClosure.last,
                Fans.Window.B18Actual.FanClosure.turns, hback, Bool.false_eq_true, ite_true, ite_false, same,
                Fans.Window.B18Actual.FanMount.lifted, Int.cast_sub] <;> ring
          have hub : angle N m p.h - angle N m 0 ≤ (Caps.B18Actual.CapForce.micro p.hi : ℝ) := by
            rw [hsigned, hfst, hlst, hturns]
            have hle_hi : get18 M a b + turns * unit ≤ ⌊iv.hi * 1000000000⌋ := by
              rw [hhi_eq]; exact hcur.2
            have hle_hiR : ((get18 M a b : Int) : ℝ) + (turns : ℝ) * 1000000000 ≤ (iv.hi : ℝ) * 1000000000 := by
              have h1 : ((get18 M a b + turns * unit : Int) : ℝ) ≤ ((⌊iv.hi * 1000000000⌋ : Int) : ℝ) := by
                exact_mod_cast hle_hi
              have h2 : ((⌊iv.hi * 1000000000⌋ : Int) : ℝ) ≤ (iv.hi : ℝ) * 1000000000 := by
                have hq : ((⌊iv.hi * 1000000000⌋ : Int) : ℚ) ≤ iv.hi * 1000000000 := Int.floor_le _
                exact_mod_cast hq
              simp only [Int.cast_add, Int.cast_mul, unit, Int.cast_ofNat] at h1
              linarith only [h1, h2]
            have hMab := hM a b
            change _ ≤ (iv.hi : ℝ)
            linarith only [hMab, hle_hiR]
          have hpaid := Caps.Force.B18Actual.CapForce.mounted N m p hmem hbound hub
          rw [hsigned, hfst, hlst, hturns] at hpaid
          have hw : (F.phase b - F.phase a) * 1000000000 ≤ ((e.loI - turns * unit : Int) : ℝ) := by
            have hceil : (iv.lo : ℝ) * 1000000000 ≤ (e.loI : ℝ) := by
              rw [← hlo_eq]
              have hq : iv.lo * 1000000000 ≤ ((⌈iv.lo * 1000000000⌉ : Int) : ℚ) := Int.le_ceil _
              exact_mod_cast hq
            change _ ≤ (iv.lo : ℝ) at hpaid
            push_cast [unit]
            linarith only [hpaid, hceil]
          exact relaxEdge18_valid hM hw
        · have hbd' := hbd; dsimp only [m, base] at hbd'
          simp only [hbd']; exact hM

private theorem buckets_mem_ok {α : Type*} (bs : Array (List α)) (ok : α → Bool)
    (hall : bs.toList.all (fun l => l.all ok) = true) (k : Nat) (e : α) (he : e ∈ bs.getD k []) :
    ok e = true := by
  simp only [Array.getD] at he
  split at he
  · rename_i hk
    have hmem : bs[k] ∈ bs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hk)
    exact List.all_eq_true.mp (List.all_eq_true.mp hall _ hmem) e he
  · cases he

private theorem stepPosOne_valid {α : Type*} {x : Fin 18 → ℝ}
    {step : Fin 10 → Bool → Array Int → α → Option (Array Int)}
    {ok : α → Bool}
    (hstep : ∀ s back M, Valid18 x M → ∀ e, ok e = true → match step s back M e with | none => False | some M' => Valid18 x M')
    (buckets : Array (List α)) (hall : buckets.toList.all (fun l => l.all ok) = true)
    (steps : Array Nat) (s : Fin 10) (back : Bool) {M : Array Int} (hM : Valid18 x M) :
    match stepPosOne step buckets steps M s back with
    | none => False
    | some M' => Valid18 x M' := by
  unfold stepPosOne
  dsimp only
  set s0 := steps.getD s.val 0
  set s1 := steps.getD (if back then (s.val + 9) % 10 else (s.val + 1) % 10) 0
  set bkey := if s0 < 5 && s1 < 5 then s0 * 5 + s1 else 25
  have hb1 := foldOpt_valid (P := fun e => ok e = true) (fun M3 hM3 e he => hstep s back M3 hM3 e he)
    (buckets.getD bkey []) (fun e he => buckets_mem_ok buckets ok hall bkey e he) hM
  cases heq : foldOpt (step s back) (buckets.getD bkey []) M with
  | none => rw [heq] at hb1; exact hb1
  | some M3 =>
    rw [heq] at hb1
    dsimp only at hb1 ⊢
    by_cases h25 : (bkey == 25) = true
    · simp only [h25, ↓reduceIte]; exact hb1
    · have h25F : (bkey == 25) = false := Bool.eq_false_iff.mpr h25
      simp only [h25F, Bool.false_eq_true, ↓reduceIte]
      exact foldOpt_valid (P := fun e => ok e = true) (fun M4 hM4 e he => hstep s back M4 hM4 e he)
        (buckets.getD 25 []) (fun e he => buckets_mem_ok buckets ok hall 25 e he) hb1

private theorem stepPositions_valid {α : Type*} {x : Fin 18 → ℝ}
    {step : Fin 10 → Bool → Array Int → α → Option (Array Int)}
    {ok : α → Bool}
    (hstep : ∀ s back M, Valid18 x M → ∀ e, ok e = true → match step s back M e with | none => False | some M' => Valid18 x M')
    (buckets : Array (List α)) (hall : buckets.toList.all (fun l => l.all ok) = true)
    (steps : Array Nat) {M : Array Int} (hM : Valid18 x M) :
    match stepPositions step buckets steps M with
    | none => False
    | some M' => Valid18 x M' :=
  foldOpt_valid (P := fun _ => True) (fun _ hM1 s _ =>
    foldOpt_valid (P := fun _ => True) (fun _ hM2 back _ =>
      stepPosOne_valid hstep buckets hall steps s back hM2)
      [false, true] (fun _ _ => trivial) hM1) (List.finRange 10) (fun _ _ => trivial) hM

private theorem fixLoop_valid {x : Fin 18 → ℝ}
    {fanStep : Fin 10 → Bool → Array Int → FanEntry → Option (Array Int)}
    {capStep : Fin 10 → Bool → Array Int → CapEntry → Option (Array Int)}
    (hf : ∀ s back M, Valid18 x M → ∀ e, fanEntryOk e = true → match fanStep s back M e with | none => False | some M' => Valid18 x M')
    (hc : ∀ s back M, Valid18 x M → ∀ e, capEntryOk e = true → match capStep s back M e with | none => False | some M' => Valid18 x M')
    (fb : Array (List FanEntry)) (hfb : fb.toList.all (fun l => l.all fanEntryOk) = true)
    (cb : Array (List CapEntry)) (hcb : cb.toList.all (fun l => l.all capEntryOk) = true)
    (steps : Array Nat) (fuel : Nat) {M : Array Int} (hM : Valid18 x M) :
    match fixLoop fanStep capStep fb cb steps fuel M with
    | none => False
    | some M' => Valid18 x M' := by
  induction fuel generalizing M with
  | zero => exact hM
  | succ k ih =>
    unfold fixLoop
    have h1 := stepPositions_valid hf fb hfb steps hM
    cases h1e : stepPositions fanStep fb steps M with
    | none => rw [h1e] at h1; exact h1
    | some M1 =>
      rw [h1e] at h1
      dsimp only at h1 ⊢
      have h2 := stepPositions_valid hc cb hcb steps h1
      cases h2e : stepPositions capStep cb steps M1 with
      | none => rw [h2e] at h2; exact h2
      | some M2 =>
        rw [h2e] at h2
        dsimp only at h2 ⊢
        by_cases heq : (M2 == M) = true
        · simp only [heq, ↓reduceIte]; exact h2
        · have heqF : (M2 == M) = false := Bool.eq_false_iff.mpr heq
          simp only [heqF, Bool.false_eq_true, ↓reduceIte]; exact ih h2

private theorem runFastWithBucketsN_valid (floydN : Nat) (hfn : floydN ≤ 18) (fuel origin : Nat)
    (fb : Array (List FanEntry)) (hfb : fb.toList.all (fun l => l.all fanEntryOk) = true)
    (cb : Array (List CapEntry)) (hcb : cb.toList.all (fun l => l.all capEntryOk) = true)
    (F : Lenses.B18Actual.LensWindows.Frame V.rho fs)
    (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (same : ∀ i, N.phase i = lifted F.phase i)
    (r : Fans.B18Actual.FanChart.Ring) :
    ∃ M, runFastWithBucketsN floydN fuel origin fb cb (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs))
        (buildDir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) fs r = some M ∧ Valid18 F.phase M := by
  unfold runFastWithBucketsN
  have h0 := floydLoop_valid floydN hfn (initMatrix88_valid (V := V) F)
  cases h0e : floydLoop floydN (initMatrix88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs))) with
  | none => rw [h0e] at h0; exact h0.elim
  | some M0 =>
    rw [h0e] at h0
    dsimp only at h0 ⊢
    let fm := buildFaceMap fs
    let fallback := 48 + fs.length
    let steps := r.steps.toArray
    let prefs : Array Nat := Array.ofFn fun i : Fin 11 => (r.steps.take i.val).sum
    let earSite := r.ear.map Prod.fst
    let oI : Int := (origin : Int)
    have h1 := fixLoop_valid
      (fun s back M hM e hok => applyFanEntry_valid (V := V) F N same fm fallback steps prefs earSite oI s back M hM e hok)
      (fun s back M hM e hok => applyCapEntry_valid (V := V) F N same fm fallback steps prefs oI s back M hM e hok)
      fb hfb cb hcb steps fuel h0
    generalize hres : fixLoop
      (applyFanEntry (buildDir88 (K9.Shell.B18Actual.NineSource.wireRows fs))
        (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) fm fallback steps prefs earSite oI)
      (applyCapEntry (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) fm fallback steps prefs oI)
      fb cb steps fuel M0 = opt at h1 ⊢
    cases opt with
    | none => exact h1.elim
    | some M => exact ⟨M, rfl, h1⟩

theorem runFastWithAdj_valid (origin : Nat)
    (F : Lenses.B18Actual.LensWindows.Frame V.rho fs)
    (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (same : ∀ i, N.phase i = lifted F.phase i)
    (r : Fans.B18Actual.FanChart.Ring) :
    ∃ M, runFastWithAdj origin (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs))
        (buildDir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) fs r = some M ∧ Valid18 F.phase M :=
  runFastWithBucketsN_valid (V := V) 18 (le_refl 18) 6 origin fanBuckets fanBuckets_ok capBuckets capBuckets_ok F N same r

theorem runFastAt_eq_some (origin : Nat)
    (F : Lenses.B18Actual.LensWindows.Frame V.rho fs)
    (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (same : ∀ i, N.phase i = lifted F.phase i)
    (r : Fans.B18Actual.FanChart.Ring) :
    ∃ Mraw, runFastAt origin fs r = some Mraw ∧ Valid18 F.phase Mraw :=
  runFastWithAdj_valid (V := V) origin F N same r

theorem fails_false (T : K9.Shell.B18Actual.NineSource.Table V hb fs) (r : Fans.B18Actual.FanChart.Ring) :
    fails fs r = false := by
  obtain ⟨F, N, _, same⟩ := Fans.Window.B18Actual.FanMount.network T
  obtain ⟨_, hrun, _⟩ := runFastAt_eq_some (V := V) 0 F N same r
  unfold fails
  rw [hrun]
  rfl

theorem outFast_valid {x : Fin 18 → ℝ} {M : Array Int} (hM : Valid18 x M) :
    Planar.Phases.B18Actual.PhaseBounds.valid x (outFast M) := by
  intro i j
  rw [Planar.Phases.B18Actual.PhaseBounds.val, outFast, Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  have hceil : get18 M i j ≤ 1000 * ceilDiv1000 (get18 M i j) := by
    unfold ceilDiv1000
    dsimp only
    split
    · omega
    · omega
  have hceilR : (get18 M i j : ℝ) ≤ 1000 * (ceilDiv1000 (get18 M i j) : ℝ) := by exact_mod_cast hceil
  have hv := hM i j
  linarith only [hv, hceilR]

theorem fastLensAt_false (F : Lenses.B18Actual.LensWindows.Frame V.rho fs)
    (M : Planar.Phases.B18Actual.PhaseBounds.Matrix)
    (good : Planar.Phases.B18Actual.PhaseBounds.valid F.phase M)
    (r : Fans.B18Actual.FanChart.Ring) :
    fastLensAt (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) M fs r = false := by
  apply Bool.eq_false_iff.mpr
  intro hhit
  unfold fastLensAt at hhit
  dsimp only at hhit
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hhit
  obtain ⟨h123, htree⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨h12, hrod⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp h12
  have hball_mem (u k v : Nat)
      (hm : m88Test (((Array.ofFn fun u : Fin 88 => if u.val < 36 then #[] else fastBalls88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) u.val).getD u #[]).getD k default) v = true) :
      v ∈ K8.B18Actual.EightPath.reaches fs u k := by
    by_cases hu : u < 88
    · rw [ofFn_getD _ u hu #[]] at hm
      by_cases hu36 : u < 36
      · simp only [hu36, ↓reduceIte] at hm
        have hdef : (#[] : Array Mask88).getD k default = default := by simp [Array.getD]
        rw [hdef, m88Test_default] at hm; exact Bool.noConfusion hm
      · simp only [hu36, ↓reduceIte] at hm
        exact fastBalls88_sound fs u k v hm
    · simp only [Array.getD, Array.size_ofFn, hu, ↓reduceDIte, Array.size_empty, Nat.not_lt_zero, m88Test_default] at hm
      exact Bool.noConfusion hm
  let clock := Lenses.B18Actual.LensCells.time F.phase
  have bounds : Lenses.B18Actual.LensCells.Bounds M clock := by
    intro a b
    have h := good a.pin b.pin
    dsimp only [Planar.Phases.B18Actual.PhaseBounds.val, Planar.Phases.B18Actual.PhaseBounds.unit,
      Lenses.B18Actual.LensWindows.scale, Lenses.B18Actual.LensCells.upper,
      Lenses.B18Actual.LensCells.time, clock] at h ⊢
    push_cast; linarith only [h]
  have charge (k : Nat) : (k : ℝ) * V.rho ≤ (k : ℝ) * upperRadius :=
    mul_le_mul_of_nonneg_left (V.rho_lt.trans radius_lt_upperRadius).le (by positivity)
  have getPin (e : Lenses.B18Actual.LensCells.End) :
      F.measure.point e.pin.val = boundaryPoint (F.phase e.pin + (e.turns : ℝ)) := by
    rw [boundaryPoint_int_shift, F.pins]
  have actual (l : Lenses.B18Actual.LensCells.Lens)
      (ok : (m88Test (((Array.ofFn fun u : Fin 88 => if u.val < 36 then #[] else fastBalls88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) u.val).getD l.site #[]).getD l.legs default) l.first.pin.val &&
             m88Test (((Array.ofFn fun u : Fin 88 => if u.val < 36 then #[] else fastBalls88 (buildUndir88 (K9.Shell.B18Actual.NineSource.wireRows fs)) u.val).getD l.site #[]).getD l.legs default) l.last.pin.val) = true) :
      Lenses.B18Actual.PairLens.At (F.measure.point l.site) (Lenses.B18Actual.LensCells.mid clock l)
        (Lenses.B18Actual.LensCells.half clock l) ((l.legs : ℝ) * upperRadius) := by
    obtain ⟨ha, hb'⟩ := Bool.and_eq_true_iff.mp ok
    have plus : Lenses.B18Actual.LensCells.mid clock l + Lenses.B18Actual.LensCells.half clock l =
        F.phase l.last.pin + (l.last.turns : ℝ) := by
      dsimp [Lenses.B18Actual.LensCells.mid, Lenses.B18Actual.LensCells.half,
        Lenses.B18Actual.LensCells.width, Lenses.B18Actual.LensCells.time, clock]; ring
    have minus : Lenses.B18Actual.LensCells.mid clock l - Lenses.B18Actual.LensCells.half clock l =
        F.phase l.first.pin + (l.first.turns : ℝ) := by
      dsimp [Lenses.B18Actual.LensCells.mid, Lenses.B18Actual.LensCells.half,
        Lenses.B18Actual.LensCells.width, Lenses.B18Actual.LensCells.time, clock]; ring
    exact Lenses.Pair.B18Actual.PairLens.lens_on F.measure V.radius_nonneg (hball_mem _ _ _ hb') (hball_mem _ _ _ ha)
      (charge l.legs) (plus.symm ▸ getPin l.last) (minus.symm ▸ getPin l.first)
  have walk := K8.B18Actual.EightPath.distance F.measure V.radius_nonneg w.right.site w.cost w.left.site (hball_mem _ _ _ hrod)
  let real : Lenses.B18Actual.LensCells.Realized clock w :=
    ⟨F.measure.point w.left.site, F.measure.point w.right.site, actual w.left hleft, actual w.right hright, walk.trans (charge w.cost)⟩
  cases h : Lenses.B18Actual.LensSearch.search M w 4 (Lenses.B18Actual.LensCells.root M w) with
  | none => simp [h] at htree
  | some t =>
    exact Lenses.B18Actual.LensCells.tree_sound bounds w real t _ (Lenses.B18Actual.LensCells.root_fits bounds w)
      (by simpa only [h, Option.any_some] using htree)

private theorem getD_set!_nat (a : Array Nat) (i j : Nat) (v : Nat) :
    (a.set! i v).getD j 0 = if j = i ∧ i < a.size then v else a.getD j 0 := by
  simp only [Array.set!, Array.getD, Array.setIfInBounds]
  by_cases hi : i < a.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · by_cases hj : j < a.size
      · simp [hj, hji, Ne.symm hji]
      · simp [hj, hji]
  · simp [hi]

private theorem accumChords_getD (es : List Classification.UnifiedKernels.SparseStars.Edge)
    (acc : Array Nat) (hs : acc.size = 153) (a : Planar.Phases.B18Actual.PhaseBounds.Chord) :
    (accumChords es acc).getD a.val 0 = acc.getD a.val 0 + Planar.Phases.B18Actual.PhaseRods.count (Planar.Phases.B18Actual.PhaseRods.chordCosts es) a := by
  induction es generalizing acc with
  | nil => simp [accumChords, Planar.Phases.B18Actual.PhaseRods.chordCosts, Planar.Phases.B18Actual.PhaseRods.count]
  | cons e rest ih =>
    rcases e with ⟨i, j, w⟩
    unfold accumChords Planar.Phases.B18Actual.PhaseRods.chordCosts
    by_cases h : i < 18 ∧ j < 18 ∧ i ≠ j
    · rw [dite_eq_left h, dite_eq_left h]
      simp only [Planar.Phases.B18Actual.PhaseRods.count]
      have hs' : (acc.set! (Planar.Phases.B18Actual.PhaseRods.arcOf ⟨i, h.1⟩ ⟨j, h.2.1⟩).val
          (acc.getD (Planar.Phases.B18Actual.PhaseRods.arcOf ⟨i, h.1⟩ ⟨j, h.2.1⟩).val 0 + w)).size = 153 := by
        simp [Array.set!, hs]
      rw [ih _ hs', getD_set!_nat]
      have hlt := (Planar.Phases.B18Actual.PhaseRods.arcOf ⟨i, h.1⟩ ⟨j, h.2.1⟩).isLt
      by_cases heq : a = Planar.Phases.B18Actual.PhaseRods.arcOf ⟨i, h.1⟩ ⟨j, h.2.1⟩
      · subst heq; simp [hs, hlt]; omega
      · have hne : a.val ≠ (Planar.Phases.B18Actual.PhaseRods.arcOf ⟨i, h.1⟩ ⟨j, h.2.1⟩).val :=
          fun hv => heq (Fin.ext hv)
        simp [heq, hne]
    · rw [dite_eq_right h, dite_eq_right h]
      exact ih acc hs

theorem fastConductTable_eq (es : List Classification.UnifiedKernels.SparseStars.Edge)
    (a : Planar.Phases.B18Actual.PhaseBounds.Chord) :
    (fastConductTable es).getD a.val 0 = Planar.Phases.B18Actual.PhaseRods.conduct es a := by
  unfold fastConductTable Planar.Phases.B18Actual.PhaseRods.conduct Planar.Phases.B18Actual.PhaseRods.conductTable
  rw [accumChords_getD _ (Array.replicate 153 0) (by simp) a]
  have h0 : (Array.replicate 153 0).getD a.val 0 = 0 := by simp [Array.getD]
  rw [h0, Nat.zero_add, ofFn_getD _ a.val a.isLt 0]

private theorem getD_set!_int0 (a : Array Int) (i j : Nat) (v : Int) :
    (a.set! i v).getD j 0 = if j = i ∧ i < a.size then v else a.getD j 0 := by
  simp only [Array.set!, Array.getD, Array.setIfInBounds]
  by_cases hi : i < a.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · by_cases hj : j < a.size
      · simp [hj, hji, Ne.symm hji]
      · simp [hj, hji]
  · simp [hi]

private theorem priceLoop_spec (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (o : Array Chords.B18Actual.TenChordSupport.Offer) (moves : Array Int)
    (n : Nat) (hn : n ≤ 153) (diff : Array Int) (hsz : diff.size = 18) (wrap ic cc : Int) :
    let res := priceLoop M gArr o moves n diff wrap ic cc
    let w : Planar.Phases.B18Actual.PhaseBounds.Chord → Int := fun a =>
      moves.getD a.val 0 + (gArr.getD a.val 0 : Int) * (TenDirected.asLine o a).slope
    res.1.size = 18 ∧
    (∀ j : Fin 18, res.1.getD j.val 0 = diff.getD j.val 0 +
      ∑ a ∈ Finset.univ.filter (fun a : Planar.Phases.B18Actual.PhaseBounds.Chord => a.val < n),
        w a * ((if (Four.B18Actual.FourCircle.src a.val).val = j.val then 1 else 0) -
               (if (Four.B18Actual.FourCircle.dst a.val).val = j.val then 1 else 0))) ∧
    res.2.1 = wrap +
      ∑ a ∈ Finset.univ.filter (fun a : Planar.Phases.B18Actual.PhaseBounds.Chord => a.val < n),
        w a * (if (Four.B18Actual.FourCircle.dst a.val).val < (Four.B18Actual.FourCircle.src a.val).val then 1 else 0) ∧
    res.2.2.1 = ic +
      ∑ a ∈ Finset.univ.filter (fun a : Planar.Phases.B18Actual.PhaseBounds.Chord => a.val < n),
        (gArr.getD a.val 0 : Int) * (TenDirected.asLine o a).intercept ∧
    res.2.2.2 = cc +
      ∑ a ∈ Finset.univ.filter (fun a : Planar.Phases.B18Actual.PhaseBounds.Chord => a.val < n),
        moves.getD a.val 0 * (if 0 ≤ moves.getD a.val 0 then Planar.Phases.B18Actual.PhaseBounds.upper M a
          else Planar.Phases.B18Actual.PhaseBounds.lower M a) := by
  induction n generalizing diff wrap ic cc with
  | zero =>
    simp [priceLoop, hsz]
  | succ a ih =>
    have ha : a < 153 := by omega
    let af : Planar.Phases.B18Actual.PhaseBounds.Chord := ⟨a, ha⟩
    have hsplit : Finset.univ.filter (fun x : Planar.Phases.B18Actual.PhaseBounds.Chord => x.val < a + 1) =
        insert af (Finset.univ.filter (fun x : Planar.Phases.B18Actual.PhaseBounds.Chord => x.val < a)) := by
      ext x; simp [af, Fin.ext_iff]; omega
    have hnotmem : af ∉ Finset.univ.filter (fun x : Planar.Phases.B18Actual.PhaseBounds.Chord => x.val < a) := by
      simp [af]
    have hfin : (Fin.ofNat 153 a : Planar.Phases.B18Actual.PhaseBounds.Chord) = af := Fin.ext (Nat.mod_eq_of_lt ha)
    have hsrc : srcArr.getD a 0 = (Four.B18Actual.FourCircle.src a).val := ofFn_getD _ a ha 0
    have hdst : dstArr.getD a 0 = (Four.B18Actual.FourCircle.dst a).val := ofFn_getD _ a ha 0
    unfold priceLoop
    dsimp only
    set ga := gArr.getD a 0
    set mv := moves.getD a 0
    set w0 := (if ga == 0 then (mv, ic) else
      let ln := Chords.B18Actual.TenChordSupport.line (o.getD a default)
      (mv + (ga : Int) * ln.slope, ic + (ga : Int) * ln.intercept)).1
    set ic' := (if ga == 0 then (mv, ic) else
      let ln := Chords.B18Actual.TenChordSupport.line (o.getD a default)
      (mv + (ga : Int) * ln.slope, ic + (ga : Int) * ln.intercept)).2
    have hw0 : w0 = mv + (ga : Int) * (TenDirected.asLine o af).slope := by
      dsimp only [w0, TenDirected.asLine, af]
      by_cases hga : ga = 0
      · simp [hga]
      · simp [hga]
    have hic' : ic' = ic + (ga : Int) * (TenDirected.asLine o af).intercept := by
      dsimp only [ic', TenDirected.asLine, af]
      by_cases hga : ga = 0
      · simp [hga]
      · simp [hga]
    set cc' := if mv == 0 then cc else
      let bd := if 0 ≤ mv then Planar.Phases.B18Actual.PhaseBounds.upper M (Fin.ofNat 153 a)
        else Planar.Phases.B18Actual.PhaseBounds.lower M (Fin.ofNat 153 a)
      cc + mv * bd
    have hcc' : cc' = cc + mv * (if 0 ≤ mv then Planar.Phases.B18Actual.PhaseBounds.upper M af
        else Planar.Phases.B18Actual.PhaseBounds.lower M af) := by
      dsimp only [cc']; rw [hfin]
      by_cases hmv : mv = 0
      · simp [hmv]
      · simp [hmv]
    set diff' := (if w0 == 0 then (diff, wrap) else
      let s := srcArr.getD a 0
      let d := dstArr.getD a 0
      let d1 := diff.set! s (diff.getD s 0 + w0)
      let d2 := d1.set! d (d1.getD d 0 - w0)
      (d2, if d < s then wrap + w0 else wrap)).1
    set wrap' := (if w0 == 0 then (diff, wrap) else
      let s := srcArr.getD a 0
      let d := dstArr.getD a 0
      let d1 := diff.set! s (diff.getD s 0 + w0)
      let d2 := d1.set! d (d1.getD d 0 - w0)
      (d2, if d < s then wrap + w0 else wrap)).2
    have hsz' : diff'.size = 18 := by
      dsimp only [diff']
      by_cases hwz : w0 = 0 <;> simp [hwz, Array.set!, hsz]
    have hdiff' (j : Fin 18) : diff'.getD j.val 0 = diff.getD j.val 0 +
        w0 * ((if (Four.B18Actual.FourCircle.src a).val = j.val then 1 else 0) -
              (if (Four.B18Actual.FourCircle.dst a).val = j.val then 1 else 0)) := by
      dsimp only [diff']
      by_cases hwz : w0 = 0
      · rw [hwz]; simp
      · have hwz' : (w0 == 0) = false := beq_false_of_ne hwz
        simp only [hwz', Bool.false_eq_true, ↓reduceIte, hsrc, hdst]
        have hs18 : (Four.B18Actual.FourCircle.src a).val < 18 := (Four.B18Actual.FourCircle.src a).isLt
        have hd18 : (Four.B18Actual.FourCircle.dst a).val < 18 := (Four.B18Actual.FourCircle.dst a).isLt
        have hsz1 : (diff.set! (Four.B18Actual.FourCircle.src a).val (diff.getD (Four.B18Actual.FourCircle.src a).val 0 + w0)).size = 18 := by
          simp [Array.set!, hsz]
        rw [getD_set!_int0, getD_set!_int0, getD_set!_int0]
        simp only [hsz, hsz1, hs18, hd18, and_true]
        by_cases hsd : (Four.B18Actual.FourCircle.src a).val = (Four.B18Actual.FourCircle.dst a).val
        · rw [hsd]
          by_cases hj : j.val = (Four.B18Actual.FourCircle.dst a).val
          · rw [hj]; simp
          · have hj' : (Four.B18Actual.FourCircle.dst a).val ≠ j.val := Ne.symm hj
            simp [hj, hj']
        · by_cases hjd : j.val = (Four.B18Actual.FourCircle.dst a).val
          · have hjs : j.val ≠ (Four.B18Actual.FourCircle.src a).val := fun h => hsd (h.symm.trans hjd)
            have hds : (Four.B18Actual.FourCircle.dst a).val ≠ (Four.B18Actual.FourCircle.src a).val := Ne.symm hsd
            rw [hjd]; simp [hds, hsd]; ring
          · by_cases hjs : j.val = (Four.B18Actual.FourCircle.src a).val
            · have hds : (Four.B18Actual.FourCircle.dst a).val ≠ (Four.B18Actual.FourCircle.src a).val := Ne.symm hsd
              rw [hjs]; simp [hsd, hds]
            · have hjd' : (Four.B18Actual.FourCircle.dst a).val ≠ j.val := Ne.symm hjd
              have hjs' : (Four.B18Actual.FourCircle.src a).val ≠ j.val := Ne.symm hjs
              simp [hjd, hjs, hjd', hjs']
    have hwrap' : wrap' = wrap + w0 * (if (Four.B18Actual.FourCircle.dst a).val < (Four.B18Actual.FourCircle.src a).val then 1 else 0) := by
      dsimp only [wrap']
      by_cases hwz : w0 = 0
      · rw [hwz]; simp
      · have hwz' : (w0 == 0) = false := beq_false_of_ne hwz
        simp only [hwz', Bool.false_eq_true, ↓reduceIte, hsrc, hdst]
        split <;> ring
    have hrec := ih (by omega) diff' hsz' wrap' ic' cc'
    refine ⟨hrec.1, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [hrec.2.1 j, hdiff' j, hsplit, Finset.sum_insert hnotmem, hw0]
      dsimp only [af, ga, mv]; ring
    · rw [hrec.2.2.1, hwrap', hsplit, Finset.sum_insert hnotmem, hw0]
      dsimp only [af, ga, mv]; ring
    · rw [hrec.2.2.2.1, hic', hsplit, Finset.sum_insert hnotmem]
      dsimp only [af, ga]; ring
    · rw [hrec.2.2.2.2, hcc', hsplit, Finset.sum_insert hnotmem]
      dsimp only [af, mv]; ring

private theorem prefixLoop_spec (diff : Array Int) (k : Nat) (hk : k ≤ 18) (cur : Int) (c : Array Int) (hsz : c.size = 18) :
    (prefixLoop diff k cur c).size = 18 ∧
    (∀ j : Fin 18, j.val < 18 - k → (prefixLoop diff k cur c).getD j.val 0 = c.getD j.val 0) ∧
    (∀ j : Fin 18, 18 - k ≤ j.val → (prefixLoop diff k cur c).getD j.val 0 =
      cur + ∑ m ∈ Finset.univ.filter (fun m : Fin 18 => 18 - k ≤ m.val ∧ m.val ≤ j.val), diff.getD m.val 0) := by
  induction k generalizing cur c with
  | zero =>
    refine ⟨hsz, fun _ _ => rfl, fun j hj => by omega⟩
  | succ k ih =>
    unfold prefixLoop
    dsimp only
    let idx : Fin 18 := ⟨17 - k, by omega⟩
    have hidx : 17 - k = 18 - (k + 1) := by omega
    have hsz' : (c.set! (17 - k) (cur + diff.getD (17 - k) 0)).size = 18 := by simp [Array.set!, hsz]
    have hrec := ih (by omega) (cur + diff.getD (17 - k) 0) _ hsz'
    refine ⟨hrec.1, ?_, ?_⟩
    · intro j hj
      rw [hrec.2.1 j (by omega), getD_set!_int0]
      have hne : j.val ≠ 17 - k := by omega
      simp [hne]
    · intro j hj
      by_cases hjeq : j.val = 17 - k
      · rw [hrec.2.1 j (by omega), getD_set!_int0]
        have hlt : 17 - k < c.size := by omega
        simp only [hjeq, hlt, and_self, ↓reduceIte]
        have hf : Finset.univ.filter (fun m : Fin 18 => 18 - (k + 1) ≤ m.val ∧ m.val ≤ 17 - k) = {idx} := by
          ext m; simp [idx, Fin.ext_iff]; omega
        rw [hf, Finset.sum_singleton]
      · rw [hrec.2.2 j (by omega)]
        have hsplit : Finset.univ.filter (fun m : Fin 18 => 18 - (k + 1) ≤ m.val ∧ m.val ≤ j.val) =
            insert idx (Finset.univ.filter (fun m : Fin 18 => 18 - k ≤ m.val ∧ m.val ≤ j.val)) := by
          ext m; simp [idx, Fin.ext_iff]; omega
        have hnm : idx ∉ Finset.univ.filter (fun m : Fin 18 => 18 - k ≤ m.val ∧ m.val ≤ j.val) := by
          simp [idx]; omega
        rw [hsplit, Finset.sum_insert hnm]
        dsimp only [idx]; ring

private theorem negSumLoop_spec (c : Array Int) (lvl : Int) (n : Nat) (hn : n ≤ 18) (acc : Int) :
    negSumLoop c lvl n acc = acc + ∑ j ∈ Finset.univ.filter (fun j : Fin 18 => j.val < n), min 0 (c.getD j.val 0 - lvl) := by
  induction n generalizing acc with
  | zero => simp [negSumLoop]
  | succ n ih =>
    unfold negSumLoop
    dsimp only
    let jf : Fin 18 := ⟨n, by omega⟩
    have hsplit : Finset.univ.filter (fun j : Fin 18 => j.val < n + 1) =
        insert jf (Finset.univ.filter (fun j : Fin 18 => j.val < n)) := by
      ext x; simp [jf, Fin.ext_iff]; omega
    have hnm : jf ∉ Finset.univ.filter (fun j : Fin 18 => j.val < n) := by simp [jf]
    rw [ih (by omega), hsplit, Finset.sum_insert hnm]
    dsimp only [jf]
    by_cases hneg : c.getD n 0 - lvl < 0
    · rw [ite_eq_left_iff.mpr (fun h => (h hneg).elim), min_eq_right (le_of_lt hneg)]; ring
    · rw [ite_eq_right_iff.mpr (fun h => (hneg h).elim), min_eq_left (le_of_not_gt hneg)]; ring

theorem fastPaid_sound (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (o : Array Chords.B18Actual.TenChordSupport.Offer) (moves : Array Int)
    (ok : fastPaid M gArr o moves = true)
    (x : Fin 18 → ℝ) (boxes : Planar.Phases.B18Actual.PhaseBounds.valid x M)
    (nonneg : ∀ i, 0 ≤ Four.B18Actual.FourCircle.gaps x i)
    (cap : ∀ i, Four.B18Actual.FourCircle.gaps x i ≤ (Four.B18Actual.FourAngle.gapCap : ℝ)) :
    (Planar.Phases.B18Actual.PhaseRods.unit : ℝ) * upperRadius ^ 2 <
      ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        (gArr.getD a.val 0 : ℝ) * Energy.Graph.RoundedSchurAngles.energy 1 (Planar.Phases.B18Actual.PhaseBounds.time x a) := by
  obtain ⟨hprice, hactive⟩ := Bool.and_eq_true_iff.mp ok
  let g : Planar.Phases.B18Actual.PhaseBounds.Chord → Nat := fun a => gArr.getD a.val 0
  let q := TenDirected.asLine o
  let win := TenDirected.windowAt M
  let mult := TenDirected.multiplier moves
  have hpl := priceLoop_spec M gArr o moves 153 (le_refl 153) (Array.replicate 18 0) (by simp) 0 0 0
  have hall153 : Finset.univ.filter (fun a : Planar.Phases.B18Actual.PhaseBounds.Chord => a.val < 153) = Finset.univ := by
    ext a; simp
  have hall18 : Finset.univ.filter (fun j : Fin 18 => j.val < 18) = Finset.univ := by
    ext j; simp
  set res := priceLoop M gArr o moves 153 (Array.replicate 18 0) 0 0 0
  set cArr := prefixLoop res.1 18 res.2.1 (Array.replicate 18 0)
  set lvl := (cArr.toList.mergeSort (fun x y => decide (x ≤ y))).getD 14 0
  set neg := negSumLoop cArr lvl 18 0
  have hpref := prefixLoop_spec res.1 18 (le_refl 18) res.2.1 (Array.replicate 18 0) (by simp)
  have hneg := negSumLoop_spec cArr lvl 18 (le_refl 18) 0
  have hdiff0 (j : Fin 18) : (Array.replicate 18 (0 : Int)).getD j.val 0 = 0 := by simp [Array.getD]
  have hcoeff (j : Fin 18) :
      ((cArr.getD j.val 0 : Int) : ℚ) / (10^12 : ℚ) =
        Planar.Phases.B18Actual.PhaseLines.coefficients g q win mult j := by
    have hc_eq := hpref.2.2 j (by omega)
    have hfilt : Finset.univ.filter (fun m : Fin 18 => 18 - 18 ≤ m.val ∧ m.val ≤ j.val) =
        Finset.univ.filter (fun m : Fin 18 => m.val ≤ j.val) := by
      ext m; simp
    rw [hfilt] at hc_eq
    have hsum_diff : ∑ m ∈ Finset.univ.filter (fun m : Fin 18 => m.val ≤ j.val), res.1.getD m.val 0 =
        ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
          (moves.getD a.val 0 + (g a : Int) * (q a).slope) *
            ((if (Four.B18Actual.FourCircle.src a.val).val ≤ j.val then 1 else 0) -
             (if (Four.B18Actual.FourCircle.dst a.val).val ≤ j.val then 1 else 0)) := by
      have hsub (m : Fin 18) : res.1.getD m.val 0 =
          ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
            (moves.getD a.val 0 + (g a : Int) * (q a).slope) *
              ((if (Four.B18Actual.FourCircle.src a.val).val = m.val then 1 else 0) -
               (if (Four.B18Actual.FourCircle.dst a.val).val = m.val then 1 else 0)) := by
        simpa [hall153, hdiff0, g, q] using hpl.2.1 m
      simp_rw [hsub]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
      apply congrArg ((moves.getD a.val 0 + (g a : Int) * (q a).slope) * ·)
      rw [Finset.sum_sub_distrib]
      have hInd (v : Fin 18) :
          (∑ m ∈ Finset.univ.filter (fun m : Fin 18 => m.val ≤ j.val), if v.val = m.val then (1 : Int) else 0) =
          if v.val ≤ j.val then 1 else 0 := by
        by_cases hv : v.val ≤ j.val
        · rw [Finset.sum_eq_single v]
          · simp [hv]
          · intro m _ hmv; simp [show v.val ≠ m.val from fun h => hmv (Fin.ext h.symm)]
          · intro hnm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hnm
        · rw [Finset.sum_eq_zero]
          · simp [hv]
          · intro m hm
            have hm' := (Finset.mem_filter.mp hm).2
            simp [show v.val ≠ m.val by omega]
      rw [hInd (Four.B18Actual.FourCircle.src a.val), hInd (Four.B18Actual.FourCircle.dst a.val)]
    have hwrap_eq : res.2.1 = ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        (moves.getD a.val 0 + (g a : Int) * (q a).slope) *
          (if (Four.B18Actual.FourCircle.dst a.val).val < (Four.B18Actual.FourCircle.src a.val).val then 1 else 0) := by
      simpa [hall153, g, q] using hpl.2.2.1
    have hcj : cArr.getD j.val 0 = ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        (moves.getD a.val 0 + (g a : Int) * (q a).slope) *
          ((if (Four.B18Actual.FourCircle.dst a.val).val < (Four.B18Actual.FourCircle.src a.val).val then 1 else 0) +
           (if (Four.B18Actual.FourCircle.src a.val).val ≤ j.val then 1 else 0) -
           (if (Four.B18Actual.FourCircle.dst a.val).val ≤ j.val then 1 else 0)) := by
      rw [hc_eq, hwrap_eq, hsum_diff, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hcj]
    unfold Planar.Phases.B18Actual.PhaseLines.coefficients Planar.Phases.B18Actual.PhaseLines.slopeSum
      Planar.Phases.B18Actual.PhaseLines.kPrice Planar.Phases.B18Actual.PhaseLines.m
    simp only [id_eq, win, TenDirected.windowAt, mult, TenDirected.multiplier, Int.cast_sum, Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [useGap_prefix a j]
    push_cast
    ring
  have hic_eq : ((res.2.2.1 : Int) : ℚ) / (10^18 : ℚ) = Planar.Phases.B18Actual.PhaseLines.interceptSum g q := by
    have h1 : res.2.2.1 = ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord, (g a : Int) * (q a).intercept := by
      simpa [hall153, g, q] using hpl.2.2.2.1
    rw [h1]
    unfold Planar.Phases.B18Actual.PhaseLines.interceptSum Planar.Phases.B18Actual.PhaseLines.b
    simp only [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro a _; push_cast; ring
  have hcc_eq : ((res.2.2.2 : Int) : ℚ) / (10^18 : ℚ) = Planar.Phases.B18Actual.PhaseLines.correction win mult := by
    have h1 : res.2.2.2 = ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        moves.getD a.val 0 * (if 0 ≤ moves.getD a.val 0 then Planar.Phases.B18Actual.PhaseBounds.upper M a
          else Planar.Phases.B18Actual.PhaseBounds.lower M a) := by
      simpa [hall153] using hpl.2.2.2.2
    rw [h1]
    unfold Planar.Phases.B18Actual.PhaseLines.correction Planar.Phases.B18Actual.PhaseLines.side
      Planar.Phases.B18Actual.PhaseLines.tick
    simp only [win, TenDirected.windowAt, mult, TenDirected.multiplier, Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hmv : 0 ≤ moves.getD a.val 0
    · have hmvQ : (0 : ℚ) ≤ (moves.getD a.val 0 : ℚ) / 10^12 := by
        apply div_nonneg (by exact_mod_cast hmv) (by norm_num)
      simp only [hmv, hmvQ, ↓reduceIte]; push_cast; ring
    · have hmvQ : ¬((0 : ℚ) ≤ (moves.getD a.val 0 : ℚ) / 10^12) := by
        intro hq
        have h1 : (0 : ℚ) ≤ (moves.getD a.val 0 : ℚ) := by linarith
        exact hmv (by exact_mod_cast h1)
      simp only [hmv, hmvQ, ↓reduceIte]; push_cast; ring
  have hneg_eq : ((neg : Int) : ℚ) / (10^12 : ℚ) =
      ∑ j : Fin 18, min 0 (Planar.Phases.B18Actual.PhaseLines.coefficients g q win mult j - (lvl : ℚ) / (10^12 : ℚ)) := by
    have h1 : neg = ∑ j : Fin 18, min 0 (cArr.getD j.val 0 - lvl) := by
      simpa [hall18] using hneg
    rw [h1]
    simp only [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hcoeff j]
    have hdiv_min (u : ℚ) : min 0 u / (10^12 : ℚ) = min 0 (u / (10^12 : ℚ)) := by
      by_cases hu : 0 ≤ u
      · have hu' : 0 ≤ u / (10^12 : ℚ) := div_nonneg hu (by norm_num)
        simp [min_eq_left hu, min_eq_left hu']
      · have hu' : u / (10^12 : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) (by norm_num)
        simp [min_eq_right (le_of_not_ge hu), min_eq_right hu']
    push_cast
    rw [hdiv_min, sub_div]
  have hfloor : ((res.2.2.1 - res.2.2.2 : Int) : ℚ) / (10^18 : ℚ) + (lvl : ℚ) / (10^12 : ℚ) +
      Four.B18Actual.FourAngle.gapCap * (neg : ℚ) / (10^12 : ℚ) =
      Planar.Phases.B18Actual.PhaseLines.floor g q win mult ((lvl : ℚ) / (10^12 : ℚ)) := by
    unfold Planar.Phases.B18Actual.PhaseLines.floor
    rw [← hic_eq, ← hcc_eq, ← hneg_eq]
    push_cast; ring
  have aff (a : Planar.Phases.B18Actual.PhaseBounds.Chord) (pos : 0 < g a) :
      (Planar.Phases.B18Actual.PhaseLines.m (q a) : ℝ) * Planar.Phases.B18Actual.PhaseBounds.time x a +
      (Planar.Phases.B18Actual.PhaseLines.b (q a) : ℝ) ≤
      Energy.Graph.RoundedSchurAngles.energy 1 (Planar.Phases.B18Actual.PhaseBounds.time x a) := by
    have h := List.all_eq_true.mp hactive a (List.mem_finRange a)
    have hne : gArr.getD a.val 0 ≠ 0 := Nat.ne_of_gt pos
    have hbf : (gArr.getD a.val 0 == 0) = false := beq_false_of_ne hne
    rw [hbf, Bool.false_or] at h
    obtain ⟨verified, bounds⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨low, high⟩ := of_decide_eq_true bounds
    obtain ⟨l, u⟩ := Planar.Phases.B18Actual.PhaseBounds.window x M boxes a
    have lR : ((q a).lo : ℝ) ≤ (Planar.Phases.B18Actual.PhaseBounds.lower M a : ℝ) := by exact_mod_cast low
    have hR : (Planar.Phases.B18Actual.PhaseBounds.upper M a : ℝ) ≤ ((q a).hi : ℝ) := by exact_mod_cast high
    apply Chords.B18Actual.TenChordSupport.supported _ verified
    · dsimp only [Planar.Phases.B18Actual.PhaseLines.tick, q, TenDirected.asLine] at l lR ⊢
      push_cast; linarith only [l, lR]
    · dsimp only [Planar.Phases.B18Actual.PhaseLines.tick, q, TenDirected.asLine] at u hR ⊢
      push_cast; linarith only [u, hR]
  have hbound := Planar.Phases.B18Actual.PhaseLines.lower g q win mult ((lvl : ℚ) / (10^12 : ℚ)) x
    (fun i => Planar.Phases.B18Actual.PhaseBounds.window x M boxes i) nonneg cap aff
  have hltQ : (Planar.Phases.B18Actual.PhaseRods.unit : ℚ) * upperRadiusQ ^ 2 <
      Planar.Phases.B18Actual.PhaseLines.floor g q win mult ((lvl : ℚ) / (10^12 : ℚ)) := by
    rw [← hfloor]
    exact of_decide_eq_true hprice
  have hltR : (Planar.Phases.B18Actual.PhaseRods.unit : ℝ) * upperRadius ^ 2 <
      (Planar.Phases.B18Actual.PhaseLines.floor g q win mult ((lvl : ℚ) / (10^12 : ℚ)) : ℝ) := by
    unfold upperRadius; exact_mod_cast hltQ
  exact hltR.trans_le hbound

theorem fastAttempt_sound (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (ok : fastAttempt M gArr = true)
    (x : Fin 18 → ℝ) (boxes : Planar.Phases.B18Actual.PhaseBounds.valid x M)
    (nonneg : ∀ i, 0 ≤ Four.B18Actual.FourCircle.gaps x i)
    (cap : ∀ i, Four.B18Actual.FourCircle.gaps x i ≤ (Four.B18Actual.FourAngle.gapCap : ℝ)) :
    (Planar.Phases.B18Actual.PhaseRods.unit : ℝ) * upperRadius ^ 2 <
      ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        (gArr.getD a.val 0 : ℝ) * Energy.Graph.RoundedSchurAngles.energy 1 (Planar.Phases.B18Actual.PhaseBounds.time x a) := by
  unfold fastAttempt at ok
  dsimp only at ok
  exact fastPaid_sound M gArr _ _ ok x boxes nonneg cap

theorem fastTension_sound (M : Planar.Phases.B18Actual.PhaseBounds.Matrix) (gArr : Array Nat)
    (ok : fastTension M gArr = true)
    (x : Fin 18 → ℝ) (boxes : Planar.Phases.B18Actual.PhaseBounds.valid x M)
    (nonneg : ∀ i, 0 ≤ Four.B18Actual.FourCircle.gaps x i)
    (cap : ∀ i, Four.B18Actual.FourCircle.gaps x i ≤ (Four.B18Actual.FourAngle.gapCap : ℝ)) :
    (Planar.Phases.B18Actual.PhaseRods.unit : ℝ) * upperRadius ^ 2 <
      ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        (gArr.getD a.val 0 : ℝ) * Energy.Graph.RoundedSchurAngles.energy 1 (Planar.Phases.B18Actual.PhaseBounds.time x a) := by
  unfold fastTension at ok
  dsimp only at ok
  exact TenConvexSupport.lower M (fun a => gArr.getD a.val 0) _ _ ok x boxes nonneg cap

private theorem fastWeights_eq (bk : Directed.B18Actual.TenDirectedRoles.Bank) (C : Finset Stars.B18Actual.TenStarGeometry.Tile)
    (incC : Array Nat) (rowsC : List (List Nat))
    (hinc : ∀ i : Fin 10, incC.getD i.val 0 = Directed.B18Actual.TenDirectedRoles.incidence C i.val)
    (hrows : rowsC = Planar.Mesh.B18Actual.RawMesh.rows C) (r : Fans.B18Actual.FanChart.Ring) :
    fastWeights bk incC rowsC r = Directed.B18Actual.TenDirectedRoles.weights bk C r := by
  have hAt (k : Nat) : incC.getD (k % 10) 0 = Directed.B18Actual.TenDirectedRoles.incidence C k := by
    have hmod : (⟨k % 10, Nat.mod_lt k (by decide)⟩ : Fin 10).val = k % 10 := rfl
    rw [← hmod, hinc ⟨k % 10, Nat.mod_lt k (by decide)⟩]
    unfold Directed.B18Actual.TenDirectedRoles.incidence
    congr 1; ext t; rw [show Fin.ofNat 10 (k % 10) = Fin.ofNat 10 k from Fin.ext (Nat.mod_mod k 10)]
  have htyp (v : Nat) : fastTyp incC r v = Directed.B18Actual.TenDirectedRoles.typ C r v := by
    unfold fastTyp Directed.B18Actual.TenDirectedRoles.typ
    split_ifs <;> simp [hAt]
  have hpins : fastPins incC = Directed.B18Actual.TenDirectedRoles.pins C := by
    funext p; unfold fastPins Directed.B18Actual.TenDirectedRoles.pins; simp [hAt]
  have hout : fastOutgoing incC = Directed.B18Actual.TenDirectedRoles.outgoing C := by
    funext ear p e; unfold fastOutgoing Directed.B18Actual.TenDirectedRoles.outgoing; simp [hAt]
  have hcol : fastCollar incC r = Directed.B18Actual.TenDirectedRoles.collar C r := by
    funext f; unfold fastCollar Directed.B18Actual.TenDirectedRoles.collar; simp [htyp]
  have hcen : fastCentral incC r = Directed.B18Actual.TenDirectedRoles.central C r := by
    funext f; unfold fastCentral Directed.B18Actual.TenDirectedRoles.central; simp [htyp]
  unfold fastWeights fastKeys Directed.B18Actual.TenDirectedRoles.weights Directed.B18Actual.TenDirectedRoles.keys
  rw [hpins, hout, hcol, hcen, hrows]

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier

private theorem fastDirectedSingleBank_false {ρ : ℝ} (M : StrictModel ρ) (T : TenNecessary.Remaining M)
    (c : TenCanonical.Code)
    (incC : Array Nat) (rowsC : List (List Nat))
    (hinc : ∀ i : Fin 10, incC.getD i.val 0 = Directed.B18Actual.TenDirectedRoles.incidence (TenCanonical.center c) i.val)
    (hrows : rowsC = Planar.Mesh.B18Actual.RawMesh.rows (TenCanonical.center c))
    (bk : Directed.B18Actual.TenDirectedRoles.Bank)
    (Mraw : Array Int) (F : Lenses.B18Actual.LensWindows.Frame M.diagram.rho (Directed.B18Actual.TenDirectedRoles.rows (TenCanonical.center c) (Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag)))
    (hv : Valid18 F.phase Mraw) :
    (let R := Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag
     let fsD := Directed.B18Actual.TenDirectedRoles.rows (TenCanonical.center c) R
     let ws := fastWeights bk incC rowsC R
     let es := Planar.Phases.B18Actual.PhaseRods.original fsD ws
     if decide (ws.length = 156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff es ≤ Planar.Phases.B18Actual.PhaseRods.unit) then
       let tbl := fastConductTable es
       fastAttempt (outFast Mraw) tbl || fastTension (outFast Mraw) tbl
     else false) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  dsimp only at yes
  let R := Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag
  let C := TenCanonical.center c
  have hws_eq : fastWeights bk incC rowsC R =
      Directed.B18Actual.TenDirectedRoles.weights bk C R :=
    fastWeights_eq bk C incC rowsC hinc hrows R
  rw [hws_eq] at yes
  split_ifs at yes with hcond
  · have hbox : Planar.Phases.B18Actual.PhaseBounds.valid F.phase (outFast Mraw) := outFast_valid hv
    let ws := Directed.B18Actual.TenDirectedRoles.weights bk C R
    let fsD := Directed.B18Actual.TenDirectedRoles.rows C R
    let es := Planar.Phases.B18Actual.PhaseRods.original fsD ws
    have hhi := Planar.Phases.B18Actual.PhaseRods.energy F ws (of_decide_eq_true hcond).2
      M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le
    have hcap (j : Fin 18) : Four.B18Actual.FourCircle.gaps F.phase j ≤ (Four.B18Actual.FourAngle.gapCap : ℝ) :=
      (F.maximum j).trans (by norm_num [Four.B18Actual.FourAngle.gapCap, Classification.OwnerWindows.maxTurn])
    have hsum_eq : (∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        ((fastConductTable es).getD a.val 0 : ℝ) * Energy.Graph.RoundedSchurAngles.energy 1 (Planar.Phases.B18Actual.PhaseBounds.time F.phase a)) =
        ∑ a : Planar.Phases.B18Actual.PhaseBounds.Chord,
        (Planar.Phases.B18Actual.PhaseRods.conduct es a : ℝ) * Energy.Graph.RoundedSchurAngles.energy 1 (Planar.Phases.B18Actual.PhaseBounds.time F.phase a) := by
      apply Finset.sum_congr rfl; intro a _; rw [fastConductTable_eq es a]
    rcases Bool.or_eq_true_iff.mp yes with hatt | htens
    · have hlt := fastAttempt_sound (outFast Mraw) (fastConductTable es) hatt F.phase hbox F.positive hcap
      rw [hsum_eq] at hlt
      exact (not_lt_of_ge hhi) hlt
    · have hlt := fastTension_sound (outFast Mraw) (fastConductTable es) htens F.phase hbox F.positive hcap
      rw [hsum_eq] at hlt
      exact (not_lt_of_ge hhi) hlt

theorem fastDirectedWith_original {ρ : ℝ} (M : StrictModel ρ) (T : TenNecessary.Remaining M)
    (hB : M.diagram.B = 18) (hm : M.diagram.m = 30)
    (c : TenCanonical.Code)
    (id : TenCanonical.center c = Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (incC : Array Nat) (rowsC : List (List Nat))
    (hinc : ∀ i : Fin 10, incC.getD i.val 0 = Directed.B18Actual.TenDirectedRoles.incidence (TenCanonical.center c) i.val)
    (hrows : rowsC = Planar.Mesh.B18Actual.RawMesh.rows (TenCanonical.center c)) :
    fastDirectedWith (TenCanonical.center c) incC rowsC
      (Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  set R := Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag
  unfold fastDirectedWith at yes
  dsimp only at yes
  set C := TenCanonical.center c
  have hfs_eq : Fans.B18Actual.FanChart.outer R ++ rowsC = Directed.B18Actual.TenDirectedRoles.rows C R := by
    rw [hrows]; rfl
  rw [hfs_eq] at yes
  set fsD := Directed.B18Actual.TenDirectedRoles.rows C R
  by_cases hfit : TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame R) fsD
      (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)) = true
  · simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at yes
    have whole : Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R) =
        TenFaceMap.source M T.P T.ten T.whole T.x T.y := by
      rw [← T.read]
      unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus TenFaceMap.source TenOuter.raw
      change C ∪ _ = ((Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∪ _) ∪ _)
      simp only [C, id, Finset.union_assoc]
    rw [whole] at hfit
    obtain ⟨net, _⟩ := TenFaceMap.physical_mapped M T.P T.ten T.whole hB T.x T.y hm T.pair T.edge
      (Directed.B18Actual.TenDirectedRoles.frame R) fsD hfit
    obtain ⟨F, N, _, _, same⟩ := Fans.Window.B18Actual.FanMount.network_original net
    obtain ⟨Mraw, hrun, hv⟩ := runFastAt_eq_some (V := M.diagram) (Fans.B18Actual.FanChart.origin R) F N same R
    rw [hrun] at yes
    dsimp only at yes
    have hfail := fastDirectedSingleBank_false M T c incC rowsC hinc hrows fastDirectedBank0 Mraw F hv
    rw [hfail] at yes
    exact Bool.noConfusion yes
  · have hfitF : TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame R) fsD
        (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)) = false :=
      Bool.eq_false_iff.mpr hfit
    simp [hfitF] at yes

theorem fastDirectedRestWith_original {ρ : ℝ} (M : StrictModel ρ) (T : TenNecessary.Remaining M)
    (hB : M.diagram.B = 18) (hm : M.diagram.m = 30)
    (c : TenCanonical.Code)
    (id : TenCanonical.center c = Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (incC : Array Nat) (rowsC : List (List Nat))
    (hinc : ∀ i : Fin 10, incC.getD i.val 0 = Directed.B18Actual.TenDirectedRoles.incidence (TenCanonical.center c) i.val)
    (hrows : rowsC = Planar.Mesh.B18Actual.RawMesh.rows (TenCanonical.center c)) :
    fastDirectedRestWith (TenCanonical.center c) incC rowsC
      (Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  set R := Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag
  unfold fastDirectedRestWith at yes
  dsimp only at yes
  set C := TenCanonical.center c
  have hfs_eq : Fans.B18Actual.FanChart.outer R ++ rowsC = Directed.B18Actual.TenDirectedRoles.rows C R := by
    rw [hrows]; rfl
  rw [hfs_eq] at yes
  set fsD := Directed.B18Actual.TenDirectedRoles.rows C R
  by_cases hfit : TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame R) fsD
      (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)) = true
  · simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at yes
    have whole : Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R) =
        TenFaceMap.source M T.P T.ten T.whole T.x T.y := by
      rw [← T.read]
      unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus TenFaceMap.source TenOuter.raw
      change C ∪ _ = ((Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∪ _) ∪ _)
      simp only [C, id, Finset.union_assoc]
    rw [whole] at hfit
    obtain ⟨net, _⟩ := TenFaceMap.physical_mapped M T.P T.ten T.whole hB T.x T.y hm T.pair T.edge
      (Directed.B18Actual.TenDirectedRoles.frame R) fsD hfit
    obtain ⟨F, N, _, _, same⟩ := Fans.Window.B18Actual.FanMount.network_original net
    obtain ⟨Mraw, hrun, hv⟩ := runFastAt_eq_some (V := M.diagram) (Fans.B18Actual.FanChart.origin R) F N same R
    rw [hrun] at yes
    dsimp only at yes
    obtain ⟨idx, _, hidx⟩ := List.any_eq_true.mp yes
    have hfail := fastDirectedSingleBank_false M T c incC rowsC hinc hrows
      (TenOrderedPrices.bank (Fin.ofNat 4 idx)) Mraw F hv
    rw [hfail] at hidx
    exact Bool.noConfusion hidx
  · have hfitF : TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame R) fsD
        (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)) = false :=
      Bool.eq_false_iff.mpr hfit
    simp [hfitF] at yes

theorem fastDirected_original {ρ : ℝ} (M : StrictModel ρ) (T : TenNecessary.Remaining M)
    (hB : M.diagram.B = 18) (hm : M.diagram.m = 30)
    (c : TenCanonical.Code)
    (id : TenCanonical.center c = Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    fastDirected c (Planar.B18Actual.MeasuredRing.measured (TenOuter.originalWord M T.P T.ten T.whole) T.tag) = false :=
  fastDirectedWith_original M T hB hm c id (fastIncidence (TenCanonical.center c))
    (Planar.Mesh.B18Actual.RawMesh.rows (TenCanonical.center c))
    (fun i => ofFn_getD _ i.val i.isLt 0) rfl

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastAngular
