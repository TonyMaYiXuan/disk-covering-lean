module

public import DiskCovering.N29.Lower.B16.OuterBook
public import DiskCovering.N29.Lower.B16.WideProviders

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcTurnCap positiveOwners)
open Geometry.Basic (length)
open OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical
variable {k m:ℕ} [NeZero k] [NeZero m]

def pack (g:Fin k→ℕ) := (List.finRange k).foldl (fun a t=>5*a+g t) 0
def normalized (g:Fin k→ℕ) (f:Bool) (a:Fin k) := pack (fun j=>g (oldShell f a j))
def pose (g:Fin k→ℕ) : ℕ×Bool×Fin k :=
  let step:=fun (b:Bool) best=> (List.finRange k).foldl (fun (old:ℕ×Bool×Fin k) a=>
    let key:=normalized g b a
    if key<old.1 then (key,b,a) else old) best
  step true (step false (pack g,false,0))

def seek (codes:Array ℤ) (target:ℤ) : ℕ→ℕ→ℕ→ℕ
  | 0,_,_=>codes.size
  | n+1,lo,hi=>if hi≤lo then codes.size else
    let j:=(lo+hi)/2
    let a:=codes.getD j (-1)
    if target=a then j else if target<a then seek codes target n lo j else seek codes target n (j+1) hi

def atWord (codes:Array ℤ) (i:Fin m) :=word k (codes.getD i.val 0).toNat
def nomination (codes:Array ℤ) (g:Fin k→ℕ) : Fin m×Bool×Fin k :=
  let p:=pose g
  (⟨(seek codes p.1 32 0 codes.size)%m,Nat.mod_lt _ (NeZero.pos _)⟩,p.2)
def Fits (codes:Array ℤ) (g:Fin k→ℕ) (s:Fin m×Bool×Fin k) :=
  ∀ j,g j=raw (atWord codes s.1) s.2.1 s.2.2 j
instance (codes:Array ℤ) (g:Fin k→ℕ) (s:Fin m×Bool×Fin k) : Decidable (Fits codes g s):=by unfold Fits;infer_instance

/-- A lookup is credited only after comparison of all k original run lengths. A missing
key may pass only through a violated physical provider bound or the actual turn window. -/
def localTest (m:ℕ) [NeZero m] (codes:Array ℤ) (g:Fin k→ℕ) : Bool :=
  decide (¬((∀ i,OwnerAnnulus.Sixteen.Wide.Arcs.count g i≤4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g)∈DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k)) ||
    (decide (Fits codes g (nomination (m:=m) codes g)) || !OwnerAnnulus.Sixteen.Wide.Arcs.feasible g)
def asWord (k:ℕ) (xs:List ℕ) (i:Fin k) := xs[i.val]?.getD 0
def walk (p:List ℕ→Bool) : ℕ→ℕ→List ℕ→Bool
  | 0,s,pre=>if s=0 then p pre.reverse else true
  | n+1,s,pre=>if 4*(n+1)<s then true else (List.range 5).all fun v=>
      if v≤s then walk p n (s-v) (v::pre) else true

private theorem small (xs:List ℕ) (cap:∀ v∈xs,v≤4) : xs.sum≤4*xs.length := by
  induction xs with
  | nil=>simp
  | cons v xs ih=>
    have a:=cap v (by simp)
    have b:=ih (fun x hx=>cap x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons,List.length_cons];omega

theorem walk_sound (p:List ℕ→Bool) (xs:List ℕ) (cap:∀ v∈xs,v≤4) (pre:List ℕ)
    (ok:walk p xs.length xs.sum pre=true) : p (pre.reverse++xs)=true := by
  induction xs generalizing pre with
  | nil=>simpa [walk] using ok
  | cons v xs ih=>
    have a:=cap v (by simp)
    have b:=small (v::xs) cap
    simp only [List.length_cons,List.sum_cons] at ok b
    rw [walk,ite_eq_right (by omega)] at ok
    have next:=List.all_eq_true.mp ok v (List.mem_range.mpr (by omega))
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left] at next
    simpa [List.reverse_cons,List.append_assoc] using ih (fun x hx=>cap x (List.mem_cons_of_mem _ hx)) (v::pre) next

def complete (k m:ℕ) [NeZero k] [NeZero m] (codes:Array ℤ) :=walk (fun xs=>localTest m codes (asWord k xs)) k 16 []

private theorem lookup_of_test {codes : Array ℤ} {g : Fin k→ℕ}
    (role : (∀ i,OwnerAnnulus.Sixteen.Wide.Arcs.count g i≤4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g)∈DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k)
    (feasible : OwnerAnnulus.Sixteen.Wide.Arcs.feasible g=true) (pass : localTest m codes g=true) :
    Fits codes g (nomination (m:=m) codes g) := by
  unfold localTest at pass
  rcases Bool.or_eq_true_iff.mp pass with rejected | result
  · exact ((of_decide_eq_true rejected) role).elim
  · rcases Bool.or_eq_true_iff.mp result with found | impossible
    · exact of_decide_eq_true found
    · have no : (!OwnerAnnulus.Sixteen.Wide.Arcs.feasible g)=false := congrArg Bool.not feasible
      exact (Bool.false_ne_true (no.symm.trans impossible)).elim

theorem measured {n:ℕ} {d:Fin n→Point} {r:ℝ} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}
    {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n} (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (O:OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)
    {codes:Array ℤ} (cert:complete k m codes=true) : Fits codes W.g (nomination (m:=m) codes W.g) := by
  let xs:=List.ofFn W.g
  have len:xs.length=k:=List.length_ofFn
  have sum:xs.sum=16:=by simpa only [xs,List.sum_ofFn] using W.sum
  have cap : ∀ a∈xs,a≤4:=by
    intro a h
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp h
    exact eq ▸ W.cap i
  have walkCert : walk (fun l=>localTest m codes (asWord k l)) xs.length xs.sum []=true := by
    rw [len,sum]
    exact cert
  have pass:=walk_sound (fun l=>localTest m codes (asWord k l)) xs cap [] walkCert
  have eq : asWord k xs=W.g:=by funext j;simp [asWord,xs,j.isLt]
  simp only [List.reverse_nil,List.nil_append,eq] at pass
  exact lookup_of_test O.2.2.1 O.1 pass

def Retained (B:Source) (codes:Array ℤ) (g:Fin k→ℕ) (m:ℕ) [NeZero m] : Prop :=
  ∃ s:Fin m×Bool×Fin k,tariff B s.1.val= -1 ∧ Fits codes g s

theorem route {n:ℕ} {d:Fin n→Point} {r:ℝ} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}
    {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n} (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (O:OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)
    (B:Source) (codes:Array ℤ) (coverage:complete k m codes=true)
    (paid:∀ i:Fin m,checked B (atWord (k:=k) codes i) i.val=true)
    (hr:0≤r) (hu:r≤(Root.cap:ℝ)) : Retained B codes W.g m := by
  let s:=nomination (m:=m) codes W.g
  have hit:Fits codes W.g s:=measured W O coverage
  have entry:=paid s.1
  refine ⟨s,?_,hit⟩
  by_cases active:0≤tariff B s.1.val
  · exact (excludes B (atWord codes s.1) s.1.val active entry hr hu W.drawing s.2.1 s.2.2 (funext hit)).elim
  · simpa [checked,active] using entry

section FastCover
open scoped Fin.NatCast
open Residual.Bridge.Receiver.BridgeLeaf (steps turnLimit)

/-! ### 1. Reverse of `walk_sound` -/

private theorem walk_of_all (p : List ℕ → Bool) (n s : ℕ) (pre : List ℕ)
    (h : ∀ xs : List ℕ, xs.length = n → xs.sum = s → (∀ v ∈ xs, v ≤ 4) → p (pre.reverse ++ xs) = true) :
    walk p n s pre = true := by
  induction n generalizing s pre with
  | zero =>
    unfold walk
    by_cases hs : s = 0
    · subst hs
      simpa using h [] rfl rfl (by simp)
    · simp [hs]
  | succ n ih =>
    unfold walk
    by_cases hcap : 4 * (n + 1) < s
    · simp [hcap]
    · simp only [hcap, ite_false]
      apply List.all_eq_true.mpr
      intro v hv
      have hv5 : v < 5 := List.mem_range.mp hv
      by_cases hvs : v ≤ s
      · simp only [hvs, ite_true]
        apply ih (s - v) (v :: pre)
        intro xs hlen hsum hxs
        have h1 := h (v :: xs) (by simp [hlen]) (by simp [hsum]; omega)
          (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; omega; exact hxs x hx')
        simpa [List.reverse_cons, List.append_assoc] using h1
      · simp [hvs]

/-! ### 2. Dihedral group closure, `pose` minimality, and base-5 `pack`/`word` -/

private theorem oldShell_comp {k : ℕ} [NeZero k] (f1 f2 : Bool) (a1 a2 j : Fin k) :
    oldShell f1 a1 (oldShell f2 a2 j) =
      oldShell (xor f1 f2) (if f1 then if f2 then a2 - a1 else a1 + a2 else if f2 then a2 - a1 else a1 + a2) j := by
  cases f1 <;> cases f2 <;> simp [oldShell] <;> abel

private theorem oldShell_bijective {k : ℕ} [NeZero k] (f : Bool) (a : Fin k) :
    Function.Bijective (oldShell f a) := by
  cases f
  · let e : Fin k ≃ Fin k := Equiv.subRight a
    have h : oldShell false a = e := by funext j; rfl
    rw [h]; exact e.bijective
  · let e : Fin k ≃ Fin k := (Equiv.neg (Fin k)).trans (Equiv.addLeft a)
    have h : oldShell true a = e := by funext j; simp [oldShell, e, sub_eq_add_neg]
    rw [h]; exact e.bijective

private theorem raw_oldShell {k : ℕ} [NeZero k] (g : Fin k → ℕ) (f : Bool) (a j : Fin k) :
    raw (fun t => g (oldShell f a t)) f a j = g j := by
  cases f <;> simp [raw, oldShell]

private theorem pack_foldl_eq {k : ℕ} (g : Fin k → ℕ) (l : List (Fin k)) (acc : ℕ) :
    l.foldl (fun a t => 5 * a + g t) acc =
      acc * 5 ^ l.length + l.foldl (fun a t => 5 * a + g t) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, ih (5 * acc + g x), ih (5 * 0 + g x)]
    ring

private theorem pack_eq_sum {k : ℕ} (g : Fin k → ℕ) :
    pack g = ∑ j : Fin k, g j * 5 ^ (k - 1 - j.val) := by
  unfold pack
  suffices ∀ (n : ℕ) (f : Fin n → ℕ),
      (List.finRange n).foldl (fun a t => 5 * a + f t) 0 = ∑ j : Fin n, f j * 5 ^ (n - 1 - j.val) from
    this k g
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [List.finRange_succ, List.foldl_cons, Nat.mul_zero, zero_add]
    rw [pack_foldl_eq, List.length_map, List.length_finRange, List.foldl_map]
    have hrec := ih (fun t : Fin n => f t.succ)
    rw [hrec, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : n - 1 - j.val = n - (j.val + 1) := by omega
    rw [hsub]

private theorem pack_lt_pow {k : ℕ} (g : Fin k → ℕ) (hcap : ∀ j, g j ≤ 4) :
    pack g < 5 ^ k := by
  unfold pack
  suffices ∀ (l : List (Fin k)) (acc : ℕ),
      (∀ t ∈ l, g t ≤ 4) →
      l.foldl (fun a t => 5 * a + g t) acc < (acc + 1) * 5 ^ l.length by
    simpa [List.length_finRange] using this (List.finRange k) 0 (fun t _ => hcap t)
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons x xs ih =>
    intro acc h
    have hx := h x (List.mem_cons_self ..)
    have hrec := ih (5 * acc + g x) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.foldl_cons, List.length_cons]
    have hle : (5 * acc + g x + 1) * 5 ^ xs.length ≤ (acc + 1) * 5 ^ (xs.length + 1) := by
      have : 5 * acc + g x + 1 ≤ (acc + 1) * 5 := by omega
      calc (5 * acc + g x + 1) * 5 ^ xs.length
          ≤ (acc + 1) * 5 * 5 ^ xs.length := Nat.mul_le_mul_right _ this
        _ = (acc + 1) * 5 ^ (xs.length + 1) := by ring
    omega

private theorem word_pack {k : ℕ} (g : Fin k → ℕ) (hcap : ∀ j, g j ≤ 4) :
    word k (pack g) = g := by
  funext j
  unfold word
  rw [pack_eq_sum]
  let m := k - 1 - j.val
  have hSplit : (∑ t : Fin k, g t * 5 ^ (k - 1 - t.val)) =
      (∑ t : Fin k, if t.val < j.val then g t * 5 ^ (k - 1 - t.val) else 0) +
      g j * 5 ^ m +
      (∑ t : Fin k, if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) := by
    have hEach (t : Fin k) :
        g t * 5 ^ (k - 1 - t.val) =
          (if t.val < j.val then g t * 5 ^ (k - 1 - t.val) else 0) +
          (if t = j then g j * 5 ^ m else 0) +
          (if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) := by
      rcases lt_trichotomy t.val j.val with hlt | heq | hgt
      · have hne : t ≠ j := fun h => by subst h; omega
        have hnot : ¬j.val < t.val := by omega
        simp [hlt, hne, hnot]
      · have htj : t = j := Fin.ext heq
        subst htj
        simp [m]
      · have hne : t ≠ j := fun h => by subst h; omega
        have hnot : ¬t.val < j.val := by omega
        simp [hgt, hne, hnot]
    rw [Finset.sum_congr rfl fun t _ => hEach t, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hHiDiv : 5 ^ (m + 1) ∣ ∑ t : Fin k, if t.val < j.val then g t * 5 ^ (k - 1 - t.val) else 0 := by
    apply Finset.dvd_sum
    intro t _
    split_ifs with hlt
    · have hexp : m + 1 ≤ k - 1 - t.val := by dsimp [m]; omega
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 hexp) _
    · exact dvd_zero _
  have hLoLt : (∑ t : Fin k, if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) < 5 ^ m := by
    have hBnd : ∀ (r : ℕ), (∑ t ∈ Finset.range r, 4 * 5 ^ t) + 1 = 5 ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ]; omega
    have hLe : (∑ t : Fin k, if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) ≤
        ∑ t : Fin k, if j.val < t.val then 4 * 5 ^ (k - 1 - t.val) else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs
      · exact Nat.mul_le_mul_right _ (hcap t)
      · exact le_refl 0
    have hEqRange : (∑ t : Fin k, if j.val < t.val then 4 * 5 ^ (k - 1 - t.val) else 0) =
        ∑ r ∈ Finset.range m, 4 * 5 ^ r := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => k - 1 - t.val) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_range.mpr (by dsimp [m]; omega)
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        exact Fin.ext (by have := t1.isLt; have := t2.isLt; omega)
      · intro r hr
        have hr' : r < m := Finset.mem_range.mp hr
        refine ⟨⟨k - 1 - r, by dsimp [m] at hr'; omega⟩, ?_, by dsimp [m] at hr' ⊢; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [m] at hr' ⊢; omega
      · intro t _; rfl
    have hB := hBnd m
    omega
  obtain ⟨q, hq⟩ := hHiDiv
  rw [hSplit, hq]
  have hPowPos : 0 < 5 ^ m := Nat.pow_pos (by decide)
  have hDiv : (5 ^ (m + 1) * q + g j * 5 ^ m +
      ∑ t : Fin k, if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) / 5 ^ m =
      5 * q + g j := by
    have hRewrite : 5 ^ (m + 1) * q + g j * 5 ^ m +
        (∑ t : Fin k, if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) =
        (∑ t : Fin k, if j.val < t.val then g t * 5 ^ (k - 1 - t.val) else 0) + (5 * q + g j) * 5 ^ m := by
      rw [pow_succ]; ring
    rw [hRewrite, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hLoLt, zero_add]
  rw [hDiv]
  have hgj : g j < 5 := Nat.lt_succ_of_le (hcap j)
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgj]

private theorem pose_spec {k : ℕ} [NeZero k] (g : Fin k → ℕ) :
    let p := pose g
    p.1 = normalized g p.2.1 p.2.2 ∧
    ∀ b : Bool, ∀ a : Fin k, p.1 ≤ normalized g b a := by
  have hFold (b : Bool) (l : List (Fin k)) (init : ℕ × Bool × Fin k)
      (hInit : init.1 = normalized g init.2.1 init.2.2) :
      let res := l.foldl (fun (old : ℕ × Bool × Fin k) a =>
        let key := normalized g b a
        if key < old.1 then (key, b, a) else old) init
      res.1 = normalized g res.2.1 res.2.2 ∧
      res.1 ≤ init.1 ∧ ∀ a ∈ l, res.1 ≤ normalized g b a := by
    induction l generalizing init with
    | nil => exact ⟨hInit, le_refl _, fun _ h => (List.not_mem_nil h).elim⟩
    | cons x xs ih =>
      simp only [List.foldl_cons]
      let next := if normalized g b x < init.1 then (normalized g b x, b, x) else init
      have hNextEq : next.1 = normalized g next.2.1 next.2.2 := by
        dsimp only [next]; split_ifs; rfl; exact hInit
      have hNextLe1 : next.1 ≤ init.1 := by
        dsimp only [next]; split_ifs with h; exact le_of_lt h; exact le_refl _
      have hNextLe2 : next.1 ≤ normalized g b x := by
        dsimp only [next]; split_ifs with h; exact le_refl _; exact Nat.le_of_not_lt h
      obtain ⟨h1, h2, h3⟩ := ih next hNextEq
      refine ⟨h1, le_trans h2 hNextLe1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_trans h2 hNextLe2
      · exact h3 a hmem
  unfold pose
  dsimp only
  have h0 : (pack g, false, (0 : Fin k)).1 = normalized g false 0 := by
    simp [normalized, oldShell]
  obtain ⟨hf1, _, hf3⟩ := hFold false (List.finRange k) (pack g, false, 0) h0
  obtain ⟨ht1, ht2, ht3⟩ := hFold true (List.finRange k) _ hf1
  refine ⟨ht1, fun b a => ?_⟩
  cases b
  · exact le_trans ht2 (hf3 a (List.mem_finRange a))
  · exact ht3 a (List.mem_finRange a)

/-! ### 3. Dihedral invariance of `Arcs.count` and `SixteenRoleBudget.profile` -/

private theorem endAt_eq_start_succ {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (hsum : (∑ j : Fin k, g j) = 16) (j : Fin k) :
    OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = OwnerAnnulus.Sixteen.Wide.Arcs.start g (j + 1) := by
  rw [OwnerAnnulus.Sixteen.Wide.Arcs.end_prefix, OwnerAnnulus.Sixteen.Wide.Arcs.start]
  by_cases hlt : j.val + 1 < k
  · have hv : (j + 1).val = j.val + 1 := by
      change (j.val + 1 % k) % k = j.val + 1
      by_cases hk1 : k = 1
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hlt]
    rw [hv]
  · have heq : j.val + 1 = k := by omega
    have hzero : j + 1 = 0 := by
      apply Fin.ext
      change (j.val + 1 % k) % k = 0
      by_cases hk1 : k = 1
      · subst hk1; omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < k), heq, Nat.mod_self]
    rw [hzero, heq]
    have h16 : OwnerAnnulus.Sixteen.Wide.Paths.startAt g k = 16 := by
      unfold OwnerAnnulus.Sixteen.Wide.Paths.startAt
      rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ => g (t : Fin k)) k]
      have hcast : ∀ t : Fin k, (t.val : Fin k) = t := fun t => Fin.ext (Nat.mod_eq_of_lt t.isLt)
      simpa only [hcast] using hsum
    rw [h16]
    simp [OwnerAnnulus.Sixteen.Wide.Paths.startAt]

private theorem start_oldShell_false {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (hsum : (∑ j : Fin k, g j) = 16) (a : Fin k) (j : Fin k) :
    OwnerAnnulus.Sixteen.Wide.Arcs.start (fun t => g (oldShell false a t)) j = OwnerAnnulus.Sixteen.Wide.Arcs.start g (j - a) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a) := by
  let g' := fun t => g (oldShell false a t)
  suffices ∀ (m : ℕ) (hm : m < k),
      OwnerAnnulus.Sixteen.Wide.Arcs.start g' ⟨m, hm⟩ = OwnerAnnulus.Sixteen.Wide.Arcs.start g (⟨m, hm⟩ - a) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a) from
    this j.val j.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : (⟨0, hm⟩ : Fin k) = 0 := rfl
    rw [h0, zero_sub, sub_self]
    simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt]
  | succ m ih =>
    intro hm
    have hm' : m < k := by omega
    have hrec := ih hm'
    have hstep : OwnerAnnulus.Sixteen.Wide.Arcs.start g' ⟨m + 1, hm⟩ = OwnerAnnulus.Sixteen.Wide.Arcs.start g' ⟨m, hm'⟩ + (g' ⟨m, hm'⟩ : O) := by
      simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.sum_range_succ, show (m : Fin k) = ⟨m, hm'⟩ from
        Fin.ext (Nat.mod_eq_of_lt hm')]
    have hfin : (⟨m + 1, hm⟩ : Fin k) = ⟨m, hm'⟩ + 1 := by
      apply Fin.ext
      change m + 1 = (m + 1 % k) % k
      have hk1 : 1 < k := by omega
      rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hm]
    rw [hstep, hrec, hfin]
    have hge : (g' ⟨m, hm'⟩ : O) = (g (⟨m, hm'⟩ - a) : O) := rfl
    rw [hge]
    have hend := endAt_eq_start_succ g hsum (⟨m, hm'⟩ - a)
    unfold OwnerAnnulus.Sixteen.Wide.Arcs.endAt at hend
    have hadd : ⟨m, hm'⟩ - a + 1 = ⟨m, hm'⟩ + 1 - a := by abel
    rw [hadd] at hend
    calc OwnerAnnulus.Sixteen.Wide.Arcs.start g (⟨m, hm'⟩ - a) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a) + (g (⟨m, hm'⟩ - a) : O)
        = (OwnerAnnulus.Sixteen.Wide.Arcs.start g (⟨m, hm'⟩ - a) + (g (⟨m, hm'⟩ - a) : O)) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a) := by abel
      _ = OwnerAnnulus.Sixteen.Wide.Arcs.start g (⟨m, hm'⟩ + 1 - a) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a) := by rw [hend]

private theorem start_oldShell_true {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (hsum : (∑ j : Fin k, g j) = 16) (a : Fin k) (j : Fin k) :
    OwnerAnnulus.Sixteen.Wide.Arcs.start (fun t => g (oldShell true a t)) j = OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a - OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - j) := by
  let g' := fun t => g (oldShell true a t)
  suffices ∀ (m : ℕ) (hm : m < k),
      OwnerAnnulus.Sixteen.Wide.Arcs.start g' ⟨m, hm⟩ = OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a - OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - ⟨m, hm⟩) from
    this j.val j.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : (⟨0, hm⟩ : Fin k) = 0 := rfl
    rw [h0, sub_zero, sub_self]
    simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt]
  | succ m ih =>
    intro hm
    have hm' : m < k := by omega
    have hrec := ih hm'
    have hstep : OwnerAnnulus.Sixteen.Wide.Arcs.start g' ⟨m + 1, hm⟩ = OwnerAnnulus.Sixteen.Wide.Arcs.start g' ⟨m, hm'⟩ + (g' ⟨m, hm'⟩ : O) := by
      simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.sum_range_succ, show (m : Fin k) = ⟨m, hm'⟩ from
        Fin.ext (Nat.mod_eq_of_lt hm')]
    have hfin : (⟨m + 1, hm⟩ : Fin k) = ⟨m, hm'⟩ + 1 := by
      apply Fin.ext
      change m + 1 = (m + 1 % k) % k
      have hk1 : 1 < k := by omega
      rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hm]
    rw [hstep, hrec, hfin]
    have hge : (g' ⟨m, hm'⟩ : O) = (g (a - ⟨m, hm'⟩) : O) := rfl
    rw [hge]
    have hend1 : OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - ⟨m, hm'⟩) = OwnerAnnulus.Sixteen.Wide.Arcs.start g (a - ⟨m, hm'⟩) + (g (a - ⟨m, hm'⟩) : O) := rfl
    have hend2 := endAt_eq_start_succ g hsum (a - (⟨m, hm'⟩ + 1))
    have hsub : a - (⟨m, hm'⟩ + 1) + 1 = a - ⟨m, hm'⟩ := by abel
    rw [hsub] at hend2
    rw [hend1, ← hend2]
    abel

private theorem dihedral_count_profile {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (hsum : (∑ j : Fin k, g j) = 16) (f : Bool) (a : Fin k) :
    let g' := fun t => g (oldShell f a t)
    ((∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count g i ≤ 4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g) ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k) ↔
    ((∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count g' i ≤ 4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g') ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k) := by
  intro g'
  obtain ⟨eO, eK, he⟩ : ∃ (eO : O ≃ O) (eK : Fin k ≃ Fin k),
      ∀ j : Fin k, OwnerAnnulus.Sixteen.Wide.Arcs.endAt g' j = eO (OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (eK j)) := by
    cases f
    · refine ⟨Equiv.subRight (OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a)), Equiv.subRight a, fun j => ?_⟩
      change OwnerAnnulus.Sixteen.Wide.Arcs.start g' j + (g' j : O) = OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (j - a) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a)
      rw [start_oldShell_false g hsum a j]
      change OwnerAnnulus.Sixteen.Wide.Arcs.start g (j - a) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a) + (g (j - a) : O) =
        OwnerAnnulus.Sixteen.Wide.Arcs.start g (j - a) + (g (j - a) : O) - OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a)
      abel
    · refine ⟨(Equiv.neg O).trans (Equiv.addLeft (OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a)),
        (Equiv.neg (Fin k)).trans (Equiv.addLeft (a - 1)), fun j => ?_⟩
      change OwnerAnnulus.Sixteen.Wide.Arcs.start g' j + (g' j : O) = OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a + (-OwnerAnnulus.Sixteen.Wide.Arcs.endAt g ((a - 1) + (-j)))
      rw [start_oldShell_true g hsum a j]
      have h1 : OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - j) = OwnerAnnulus.Sixteen.Wide.Arcs.start g (a - j) + (g (a - j) : O) := rfl
      have h2 := endAt_eq_start_succ g hsum ((a - 1) + (-j))
      have h3 : (a - 1) + (-j) + 1 = a - j := by abel
      rw [h3] at h2
      change OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a - OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - j) + (g (a - j) : O) =
        OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a + -OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - 1 + -j)
      rw [h1, ← h2]; abel
  have hCount (i : O) : OwnerAnnulus.Sixteen.Wide.Arcs.count g' (eO i) = OwnerAnnulus.Sixteen.Wide.Arcs.count g i := by
    unfold OwnerAnnulus.Sixteen.Wide.Arcs.count
    refine Finset.card_bij (fun j _ => eK j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact eO.injective ((he j).symm.trans hj)
    · intro j1 _ j2 _ h; exact eK.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨eK.symm j, ?_, eK.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, he, eK.apply_symm_apply, hj]
  have hLevel (c : ℕ) : DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.level (OwnerAnnulus.Sixteen.Wide.Arcs.count g') c = DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.level (OwnerAnnulus.Sixteen.Wide.Arcs.count g) c := by
    unfold DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.level
    refine Finset.card_bij (fun i _ => eO.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hCount (eO.symm i)
      rw [eO.apply_symm_apply] at this
      omega
    · intro i1 _ i2 _ h; exact eO.symm.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨eO i, ?_, eO.symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCount, hi]
  have hProf : DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g') = DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g) := by
    simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile, hLevel]
  rw [hProf]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    have := hCount (eO.symm i)
    rw [eO.apply_symm_apply] at this
    rw [this]; exact h1 _
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => hCount i ▸ h1 (eO i), h2⟩

/-! ### 4. Floyd-Warshall potential existence & dihedral invariance of `Arcs.feasible` -/

private def floydPrefix (M0 : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16) (t : ℕ) : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16 :=
  ((List.finRange 16).take t).foldl OwnerAnnulus.Sixteen.Wide.Arcs.relax M0

private theorem floydPrefix_succ (M0 : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16) (t : ℕ) (ht : t < 16) :
    floydPrefix M0 (t + 1) = OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 t) ⟨t, ht⟩ := by
  unfold floydPrefix
  have htake : (List.finRange 16).take (t + 1) = (List.finRange 16).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ht])]
    simp [List.getElem_finRange]
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem floydPrefix_mono (M0 : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16) (t s : ℕ) (hts : t ≤ s) (hs : s ≤ 16) (i j : O) :
    ((floydPrefix M0 s).get i).get j ≤ ((floydPrefix M0 t).get i).get j := by
  induction s with
  | zero =>
    have : t = 0 := by omega
    subst this; exact le_refl _
  | succ s ih =>
    by_cases hts' : t ≤ s
    · rw [floydPrefix_succ M0 s (by omega)]
      have h1 : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 s) ⟨s, by omega⟩).get i).get j ≤
          ((floydPrefix M0 s).get i).get j := by
        simp only [OwnerAnnulus.Sixteen.Wide.Arcs.relax, OwnerAnnulus.Sixteen.Wide.Arcs.get_fn]; exact min_le_left _ _
      exact le_trans h1 (ih hts' (by omega))
    · have : t = s + 1 := by omega
      subst this; exact le_refl _

private theorem floyd_potential {M0 : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16}
    (hNonneg : ∀ i : O, 0 ≤ ((floydPrefix M0 16).get i).get i) :
    ∃ pot : O → ℚ, ∀ i j : O, pot j - pot i ≤ (M0.get i).get j := by
  have hDiag (s : ℕ) (hs : s ≤ 16) (i : O) : 0 ≤ ((floydPrefix M0 s).get i).get i :=
    le_trans (hNonneg i) (floydPrefix_mono M0 s 16 hs (le_refl 16) i i)
  have hTri : ∀ (s : ℕ) (hs : s ≤ 16) (t : ℕ) (ht : t < s) (i j : O),
      ((floydPrefix M0 s).get i).get j ≤
        ((floydPrefix M0 s).get i).get ⟨t, by omega⟩ + ((floydPrefix M0 s).get ⟨t, by omega⟩).get j := by
    intro s
    induction s with
    | zero => intro _ t ht; omega
    | succ s ih =>
      intro hs16 t ht i j
      have hs : s < 16 := by omega
      let s' : O := ⟨s, hs⟩
      rw [floydPrefix_succ M0 s hs]
      by_cases hts : t = s
      · subst hts
        have hstep (a b : O) : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 t) s').get a).get b =
            min (((floydPrefix M0 t).get a).get b)
              (((floydPrefix M0 t).get a).get s' + ((floydPrefix M0 t).get s').get b) := by
          simp [OwnerAnnulus.Sixteen.Wide.Arcs.relax, OwnerAnnulus.Sixteen.Wide.Arcs.get_fn]
        have h1 : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 t) s').get i).get j ≤
            ((floydPrefix M0 t).get i).get s' + ((floydPrefix M0 t).get s').get j := by
          rw [hstep]; exact min_le_right _ _
        have hds := hDiag t (by omega) s'
        have h2 : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 t) s').get i).get s' = ((floydPrefix M0 t).get i).get s' := by
          rw [hstep]; exact min_eq_left (by linarith)
        have h3 : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 t) s').get s').get j = ((floydPrefix M0 t).get s').get j := by
          rw [hstep]; exact min_eq_left (by linarith)
        have ht' : (⟨t, by omega⟩ : O) = s' := rfl
        rw [ht', h2, h3]; exact h1
      · have htlt : t < s := by omega
        let t' : O := ⟨t, by omega⟩
        have hB := ih (by omega) t htlt
        have hstep (a b : O) : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 s) s').get a).get b =
            min (((floydPrefix M0 s).get a).get b)
              (((floydPrefix M0 s).get a).get s' + ((floydPrefix M0 s).get s').get b) := by
          simp [OwnerAnnulus.Sixteen.Wide.Arcs.relax, OwnerAnnulus.Sixteen.Wide.Arcs.get_fn]
        have hij1 : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 s) s').get i).get j ≤ ((floydPrefix M0 s).get i).get j := by
          rw [hstep]; exact min_le_left _ _
        have hij2 : ((OwnerAnnulus.Sixteen.Wide.Arcs.relax (floydPrefix M0 s) s').get i).get j ≤
            ((floydPrefix M0 s).get i).get s' + ((floydPrefix M0 s).get s').get j := by
          rw [hstep]; exact min_le_right _ _
        have hds := hDiag s (by omega) s'
        have hit := hB i j
        have his := hB i s'
        have hsj := hB s' j
        have hss := hB s' s'
        rw [hstep i t', hstep t' j]
        rcases min_cases (((floydPrefix M0 s).get i).get t')
            (((floydPrefix M0 s).get i).get s' + ((floydPrefix M0 s).get s').get t') with ⟨hL, _⟩ | ⟨hL, _⟩ <;>
        rcases min_cases (((floydPrefix M0 s).get t').get j)
            (((floydPrefix M0 s).get t').get s' + ((floydPrefix M0 s).get s').get j) with ⟨hR, _⟩ | ⟨hR, _⟩ <;>
        linarith
  refine ⟨fun j => ((floydPrefix M0 16).get 0).get j, fun i j => ?_⟩
  have h1 := hTri 16 (le_refl 16) i.val i.isLt 0 j
  have h2 := floydPrefix_mono M0 0 16 (Nat.zero_le 16) (le_refl 16) i j
  have h0 : floydPrefix M0 0 = M0 := rfl
  rw [h0] at h2
  have hi : (⟨i.val, by omega⟩ : O) = i := Fin.eta i _
  rw [hi] at h1
  linarith

private theorem feasible_of_potential {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (pot : O → ℚ) (hpot : ∀ i j : O, pot j - pot i ≤ OwnerAnnulus.Sixteen.Wide.Arcs.initial g i j) :
    OwnerAnnulus.Sixteen.Wide.Arcs.feasible g = true := by
  apply decide_eq_true
  have hValid : ∀ (l : List O) (B : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16),
      (∀ i j, pot j - pot i ≤ (B.get i).get j) →
      ∀ i j, pot j - pot i ≤ ((l.foldl OwnerAnnulus.Sixteen.Wide.Arcs.relax B).get i).get j := by
    intro l
    induction l with
    | nil => intro B hB; exact hB
    | cons p ps ih =>
      intro B hB
      apply ih
      intro i j
      simp only [OwnerAnnulus.Sixteen.Wide.Arcs.relax, OwnerAnnulus.Sixteen.Wide.Arcs.get_fn, le_min_iff]
      exact ⟨hB i j, by linarith [hB i p, hB p j]⟩
  intro i
  have h := hValid (List.finRange 16) (Vector.ofFn fun i => Vector.ofFn (OwnerAnnulus.Sixteen.Wide.Arcs.initial g i))
    (fun a b => by simpa [OwnerAnnulus.Sixteen.Wide.Arcs.get_fn] using hpot a b) i i
  change 0 ≤ (((List.finRange 16).foldl OwnerAnnulus.Sixteen.Wide.Arcs.relax (Vector.ofFn fun i => Vector.ofFn (OwnerAnnulus.Sixteen.Wide.Arcs.initial g i))).get i).get i
  linarith

private theorem floydPrefix_16 (M0 : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16) :
    floydPrefix M0 16 = (List.finRange 16).foldl OwnerAnnulus.Sixteen.Wide.Arcs.relax M0 := by
  unfold floydPrefix
  rw [List.take_of_length_le (by simp)]

private theorem potential_of_feasible {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (h : OwnerAnnulus.Sixteen.Wide.Arcs.feasible g = true) :
    ∃ pot : O → ℚ, ∀ i j : O, pot j - pot i ≤ OwnerAnnulus.Sixteen.Wide.Arcs.initial g i j := by
  let M0 : OwnerAnnulus.Sixteen.Wide.Arcs.Matrix16 := Vector.ofFn fun i => Vector.ofFn (OwnerAnnulus.Sixteen.Wide.Arcs.initial g i)
  unfold OwnerAnnulus.Sixteen.Wide.Arcs.feasible at h
  have h1 := of_decide_eq_true h
  have hmat : floydPrefix M0 16 = OwnerAnnulus.Sixteen.Wide.Arcs.matrix g := by
    rw [floydPrefix_16]
    unfold OwnerAnnulus.Sixteen.Wide.Arcs.matrix
    rfl
  have hnn : ∀ i : O, 0 ≤ ((floydPrefix M0 16).get i).get i := by
    rw [hmat]
    exact h1
  obtain ⟨pot, hpot⟩ := floyd_potential hnn
  exact ⟨pot, fun i j => by simpa [M0, OwnerAnnulus.Sixteen.Wide.Arcs.get_fn] using hpot i j⟩

private theorem pot_backward_bound (pot : O → ℚ)
    (hback : ∀ i j : O, i = j + 1 → pot j - pot i ≤ OwnerAnnulus.Sixteen.Window.wrap j i) :
    ∀ i j : O, pot j - pot i ≤ 2 := by
  have hStep : ∀ (d : ℕ) (j : O),
      pot j - pot (j + (d : O)) ≤ ∑ t ∈ Finset.range d, OwnerAnnulus.Sixteen.Window.wrap (j + (t : O)) (j + (t : O) + 1) := by
    intro d
    induction d with
    | zero => intro j; simp
    | succ d ih =>
      intro j
      rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
      have h1 := ih j
      have h2 := hback (j + (d : O) + 1) (j + (d : O)) rfl
      linarith
  intro i j
  let d := (i - j).val
  have hd : j + (d : O) = i := by
    have : (d : O) = i - j := Fin.ext (by simp [d])
    rw [this]; abel
  have h1 := hStep d j
  rw [hd] at h1
  have hWrapOne : ∀ (t : ℕ), OwnerAnnulus.Sixteen.Window.wrap (j + (t : O)) (j + (t : O) + 1) ≤ (if (j + (t : O)).val = 15 then (1 : ℚ) else 0) := by
    intro t
    have h := (by decide : ∀ x : O, OwnerAnnulus.Sixteen.Window.wrap x (x + 1) = if x.val = 15 then (1 : ℚ) else 0) (j + (t : O))
    rw [h]
  have hSumLe : ∑ t ∈ Finset.range d, OwnerAnnulus.Sixteen.Window.wrap (j + (t : O)) (j + (t : O) + 1) ≤ 1 := by
    have hd16 : d < 16 := (i - j).isLt
    calc ∑ t ∈ Finset.range d, OwnerAnnulus.Sixteen.Window.wrap (j + (t : O)) (j + (t : O) + 1)
        ≤ ∑ t ∈ Finset.range d, (if (j + (t : O)).val = 15 then (1 : ℚ) else 0) :=
          Finset.sum_le_sum fun t _ => hWrapOne t
      _ ≤ ∑ x : O, (if x.val = 15 then (1 : ℚ) else 0) := by
          have hRange : ∑ t ∈ Finset.range d, (if (j + (t : O)).val = 15 then (1 : ℚ) else 0) =
              ∑ x ∈ (Finset.range d).image (fun (t : ℕ) => j + (t : O)), (if x.val = 15 then (1 : ℚ) else 0) := by
            symm
            apply Finset.sum_image
            intro a ha b hb hab
            have ha' : a < 16 := lt_trans (Finset.mem_range.mp ha) hd16
            have hb' : b < 16 := lt_trans (Finset.mem_range.mp hb) hd16
            have hcast : (a : O) = (b : O) := add_left_cancel hab
            have hval := congrArg Fin.val hcast
            simpa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hval
          rw [hRange]
          exact Finset.sum_le_univ_sum_of_nonneg fun x => by split_ifs <;> norm_num
      _ = 1 := by
          rw [Finset.sum_eq_single (15 : O)]
          · simp
          · intro x _ hx; simp [show x.val ≠ 15 from fun h => hx (Fin.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
  linarith

private theorem dihedral_feasible {k : ℕ} [NeZero k] (g : Fin k → ℕ)
    (hsum : (∑ j : Fin k, g j) = 16) (hcap : ∀ j, g j ≤ 4) (f : Bool) (a : Fin k)
    (h : OwnerAnnulus.Sixteen.Wide.Arcs.feasible g = true) :
    OwnerAnnulus.Sixteen.Wide.Arcs.feasible (fun t => g (oldShell f a t)) = true := by
  let g' := fun t => g (oldShell f a t)
  obtain ⟨pot, hpot⟩ := potential_of_feasible g h
  cases f
  · let s0 : O := OwnerAnnulus.Sixteen.Wide.Arcs.start g (-a)
    let pot' : O → ℚ := fun i => pot (s0 + i) + OwnerAnnulus.Sixteen.Wide.Arcs.carry s0 i
    have hBack : ∀ i j : O, i = j + 1 → pot' j - pot' i ≤ OwnerAnnulus.Sixteen.Window.wrap j i := by
      intro i j hij
      have h0 := hpot (s0 + i) (s0 + j)
      have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (s0 + i) (s0 + j) ≤ OwnerAnnulus.Sixteen.Window.wrap (s0 + j) (s0 + i) := by
        unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
        have : s0 + i = (s0 + j) + 1 := by rw [hij]; abel
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp [this]))
      have hRot := OwnerAnnulus.Sixteen.Wide.Arcs.rotated.1 s0 j i
      dsimp only [pot']
      linarith
    apply feasible_of_potential g' pot'
    intro i j
    unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
    simp only [le_min_iff]
    have hFall := pot_backward_bound pot' hBack i j
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs with hij
      · have h0 := hpot (s0 + i) (s0 + j)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (s0 + i) (s0 + j) ≤ arcTurnCap - OwnerAnnulus.Sixteen.Window.wrap (s0 + i) (s0 + j) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
          have : s0 + j = (s0 + i) + 1 := by rw [hij]; abel
          exact le_trans (min_le_left _ _) (by simp [this])
        have hRot := OwnerAnnulus.Sixteen.Wide.Arcs.rotated.1 s0 i j
        dsimp only [pot']; linarith
      · exact hFall
    · split_ifs with hij
      · exact hBack i j hij
      · exact hFall
    · split_ifs with hall
      · have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g false (s0 + i) (s0 + j) := by
          rcases hall with ⟨h1, h2, x, y, hx, hy, hxy⟩
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.allowed
          rw [OwnerAnnulus.Sixteen.Wide.Arcs.rotated.2.1 s0 i j]
          refine ⟨h1, h2, x - a, y - a, ?_, ?_, ?_⟩
          · rcases hx with ⟨t, ht, heq⟩
            refine ⟨t, ht, ?_⟩
            rw [start_oldShell_false g hsum a x] at heq
            have : s0 + i + 1 = s0 + (i + 1) := by abel
            rw [this, heq]; dsimp only [s0]; abel
          · rcases hy with ⟨t, ht, heq⟩
            refine ⟨t, ht, ?_⟩
            rw [start_oldShell_false g hsum a y] at heq
            have : s0 + j + 1 = s0 + (j + 1) := by abel
            rw [this, heq]; dsimp only [s0]; abel
          · simpa [OwnerAnnulus.Sixteen.Wide.Arcs.linked] using congrArg (· - a) hxy
        have h0 := hpot (s0 + i) (s0 + j)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (s0 + i) (s0 + j) ≤ turnLimit false - OwnerAnnulus.Sixteen.Window.wrap (s0 + i) (s0 + j) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp [hAllow])))
        have hRot := OwnerAnnulus.Sixteen.Wide.Arcs.rotated.1 s0 i j
        dsimp only [pot']; linarith
      · exact hFall
    · split_ifs with hall
      · have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g true (s0 + i) (s0 + j) := by
          rcases hall with ⟨h1, h2, x, y, hx, hy, hxy⟩
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.allowed
          rw [OwnerAnnulus.Sixteen.Wide.Arcs.rotated.2.1 s0 i j]
          refine ⟨h1, h2, x - a, y - a, ?_, ?_, ?_⟩
          · rcases hx with ⟨t, ht, heq⟩
            refine ⟨t, ht, ?_⟩
            rw [start_oldShell_false g hsum a x] at heq
            have : s0 + i + 1 = s0 + (i + 1) := by abel
            rw [this, heq]; dsimp only [s0]; abel
          · rcases hy with ⟨t, ht, heq⟩
            refine ⟨t, ht, ?_⟩
            rw [start_oldShell_false g hsum a y] at heq
            have : s0 + j + 1 = s0 + (j + 1) := by abel
            rw [this, heq]; dsimp only [s0]; abel
          · simp only [OwnerAnnulus.Sixteen.Wide.Arcs.linked, ite_true] at hxy ⊢
            rcases hxy with hxy | hxy
            · left; rw [← hxy]; abel
            · right; rw [← hxy]; abel
        have h0 := hpot (s0 + i) (s0 + j)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (s0 + i) (s0 + j) ≤ turnLimit true - OwnerAnnulus.Sixteen.Window.wrap (s0 + i) (s0 + j) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by simp [hAllow])))
        have hRot := OwnerAnnulus.Sixteen.Wide.Arcs.rotated.1 s0 i j
        dsimp only [pot']; linarith
      · exact hFall
  · let s0 : O := OwnerAnnulus.Sixteen.Wide.Arcs.endAt g a
    let phi : O → O := fun i => s0 + ((15 : O) - i)
    let pot' : O → ℚ := fun i => -pot (phi i) - OwnerAnnulus.Sixteen.Wide.Arcs.carry s0 ((15 : O) - i)
    have hRevWrap : ∀ i j : O, OwnerAnnulus.Sixteen.Window.wrap ((15 : O) - j) ((15 : O) - i) = OwnerAnnulus.Sixteen.Window.wrap i j := by decide
    have hRevSteps : ∀ i j : O, steps (phi j) (phi i) = steps i j := by
      intro i j
      dsimp only [phi]
      rw [OwnerAnnulus.Sixteen.Wide.Arcs.rotated.2.1 s0 ((15 : O) - j) ((15 : O) - i)]
      exact (by decide : ∀ i j : O, steps ((15 : O) - j) ((15 : O) - i) = steps i j) i j
    have hPhiWrap (i j : O) :
        OwnerAnnulus.Sixteen.Window.wrap (phi j) (phi i) = OwnerAnnulus.Sixteen.Window.wrap i j + OwnerAnnulus.Sixteen.Wide.Arcs.carry s0 ((15 : O) - i) - OwnerAnnulus.Sixteen.Wide.Arcs.carry s0 ((15 : O) - j) := by
      dsimp only [phi]
      rw [OwnerAnnulus.Sixteen.Wide.Arcs.rotated.1 s0 ((15 : O) - j) ((15 : O) - i), hRevWrap]
    have hTouchRev (x : Fin k) (i : O) (ht : OwnerAnnulus.Sixteen.Wide.Arcs.touches g' x i) :
        OwnerAnnulus.Sixteen.Wide.Arcs.touches g (a - x) (phi i) := by
      rcases ht with ⟨t, htle, heq⟩
      have hgx : g' x = g (a - x) := rfl
      rw [hgx] at htle
      have hcapx : g (a - x) ≤ 4 := hcap (a - x)
      refine ⟨⟨g (a - x) + 1 - t.val, by omega⟩, by dsimp only; omega, ?_⟩
      rw [start_oldShell_true g hsum a x] at heq
      have hEnd : OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - x) = OwnerAnnulus.Sixteen.Wide.Arcs.start g (a - x) + (g (a - x) : O) := rfl
      have h15 : (15 : O) + 1 = 0 := by decide
      have hCast : ((g (a - x) + 1 - t.val : ℕ) : O) = (g (a - x) : O) + 1 - (t.val : O) := by
        have hsumNat : g (a - x) + 1 - t.val + t.val = g (a - x) + 1 := by omega
        have hcastEq : ((g (a - x) + 1 - t.val : ℕ) : O) + (t.val : O) = (g (a - x) : O) + 1 := by
          exact_mod_cast congrArg (fun n : ℕ => (n : O)) hsumNat
        calc ((g (a - x) + 1 - t.val : ℕ) : O)
            = ((g (a - x) + 1 - t.val : ℕ) : O) + (t.val : O) - (t.val : O) := by abel
          _ = (g (a - x) : O) + 1 - (t.val : O) := by rw [hcastEq]
      dsimp only [phi]
      rw [hCast]
      have hRhs : OwnerAnnulus.Sixteen.Wide.Arcs.start g (a - x) + ((g (a - x) : O) + 1 - (t.val : O)) =
          OwnerAnnulus.Sixteen.Wide.Arcs.endAt g (a - x) + 1 - (t.val : O) := by rw [hEnd]; abel
      rw [hRhs]
      have hPhiEq : s0 + ((15 : O) - i) + 1 = s0 - (i + 1) + 1 := by
        calc s0 + ((15 : O) - i) + 1 = s0 + ((15 : O) + 1) - i := by abel
          _ = s0 - i := by rw [h15]; abel
          _ = s0 - (i + 1) + 1 := by abel
      rw [hPhiEq, heq]
      dsimp only [s0]
      abel
    have hBack : ∀ i j : O, i = j + 1 → pot' j - pot' i ≤ OwnerAnnulus.Sixteen.Window.wrap j i := by
      intro i j hij
      have h0 := hpot (phi j) (phi i)
      have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (phi j) (phi i) ≤ OwnerAnnulus.Sixteen.Window.wrap (phi i) (phi j) := by
        unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
        have hstep : phi j = phi i + 1 := by dsimp only [phi]; rw [hij]; abel
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp [hstep]))
      have hW := hPhiWrap j i
      dsimp only [pot']; linarith
    apply feasible_of_potential g' pot'
    intro i j
    unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
    simp only [le_min_iff]
    have hFall := pot_backward_bound pot' hBack i j
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs with hij
      · have h0 := hpot (phi j) (phi i)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (phi j) (phi i) ≤ arcTurnCap - OwnerAnnulus.Sixteen.Window.wrap (phi j) (phi i) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
          have hstep : phi i = phi j + 1 := by dsimp only [phi]; rw [hij]; abel
          exact le_trans (min_le_left _ _) (by simp [hstep])
        have hW := hPhiWrap i j
        dsimp only [pot']; linarith
      · exact hFall
    · split_ifs with hij
      · exact hBack i j hij
      · exact hFall
    · split_ifs with hall
      · have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g false (phi j) (phi i) := by
          rcases hall with ⟨h1, h2, x, y, hx, hy, hxy⟩
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.allowed
          rw [hRevSteps]
          refine ⟨h1, h2, a - y, a - x, hTouchRev y j hy, hTouchRev x i hx, ?_⟩
          simpa [OwnerAnnulus.Sixteen.Wide.Arcs.linked] using congrArg (fun t => a - t) hxy.symm
        have h0 := hpot (phi j) (phi i)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (phi j) (phi i) ≤ turnLimit false - OwnerAnnulus.Sixteen.Window.wrap (phi j) (phi i) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp [hAllow])))
        have hW := hPhiWrap i j
        dsimp only [pot']; linarith
      · exact hFall
    · split_ifs with hall
      · have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g true (phi j) (phi i) := by
          rcases hall with ⟨h1, h2, x, y, hx, hy, hxy⟩
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.allowed
          rw [hRevSteps]
          refine ⟨h1, h2, a - y, a - x, hTouchRev y j hy, hTouchRev x i hx, ?_⟩
          simp only [OwnerAnnulus.Sixteen.Wide.Arcs.linked, ite_true] at hxy ⊢
          rcases hxy with hxy | hxy
          · left; rw [← hxy]; abel
          · right; rw [← hxy]; abel
        have h0 := hpot (phi j) (phi i)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (phi j) (phi i) ≤ turnLimit true - OwnerAnnulus.Sixteen.Window.wrap (phi j) (phi i) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by simp [hAllow])))
        have hW := hPhiWrap i j
        dsimp only [pot']; linarith
      · exact hFall

/-! ### 5. Fast integer Floyd-Warshall, role-budget, and canonical checks -/

private def scaleInt : ℤ := 1000000000
private def arcInt : ℤ := 71150021
private def tlFalseInt : ℤ := 231569790
private def tlTrueInt : ℤ := 346987971

private def wrapInt (i j : O) : ℤ := if j.val < i.val then scaleInt else 0

private theorem wrapInt_eq (i j : O) : (wrapInt i j : ℚ) = (scaleInt : ℚ) * OwnerAnnulus.Sixteen.Window.wrap i j := by
  unfold wrapInt OwnerAnnulus.Sixteen.Window.wrap
  split_ifs <;> norm_num [scaleInt]

private def minMat (D : Vector ℤ 256) (i j : O) (v : ℤ) : Vector ℤ 256 :=
  let idx := i.val * 16 + j.val
  if v < D[idx]'(by omega) then D.set idx v (by omega) else D

private def ValidDist (pot : O → ℚ) (D : Vector ℤ 256) : Prop :=
  ∀ i j : O, (scaleInt : ℚ) * (pot j - pot i) ≤ (D[i.val * 16 + j.val]'(by omega) : ℚ)

private theorem validDist_minMat {pot : O → ℚ} {D : Vector ℤ 256} (hD : ValidDist pot D)
    (i j : O) (v : ℤ) (hv : (scaleInt : ℚ) * (pot j - pot i) ≤ (v : ℚ)) :
    ValidDist pot (minMat D i j v) := by
  intro p q
  unfold minMat
  dsimp only
  split_ifs with hlt
  · by_cases hpq : p.val * 16 + q.val = i.val * 16 + j.val
    · have hp : p = i := Fin.ext (by omega)
      have hq : q = j := Fin.ext (by omega)
      subst hp; subst hq
      simpa using hv
    · have hget : (D.set (i.val * 16 + j.val) v (by omega))[p.val * 16 + q.val]'(by omega) =
          D[p.val * 16 + q.val]'(by omega) :=
        Vector.getElem_set_ne (by omega) (by omega) (Ne.symm hpq)
      rw [hget]; exact hD p q
  · exact hD p q

private theorem steps_bound_false (i j : O) (hd : 4 ≤ steps i j ∧ steps i j ≤ 10) :
    turnLimit false < (steps i j : ℚ) * arcTurnCap ∧ (steps i j : ℚ) * arcTurnCap < 1 - turnLimit false := by
  have h4 : (4 : ℚ) ≤ (steps i j : ℚ) := by exact_mod_cast hd.1
  have h10 : (steps i j : ℚ) ≤ (10 : ℚ) := by exact_mod_cast hd.2
  simp only [turnLimit, arcTurnCap, Bool.false_eq_true, ite_false]
  constructor <;> linarith

private theorem steps_bound_true (i j : O) (hd : 5 ≤ steps i j ∧ steps i j ≤ 9) :
    turnLimit true < (steps i j : ℚ) * arcTurnCap ∧ (steps i j : ℚ) * arcTurnCap < 1 - turnLimit true := by
  have h5 : (5 : ℚ) ≤ (steps i j : ℚ) := by exact_mod_cast hd.1
  have h9 : (steps i j : ℚ) ≤ (9 : ℚ) := by exact_mod_cast hd.2
  simp only [turnLimit, arcTurnCap, ite_true]
  constructor <;> linarith

private def addChordsFalse (g : Array ℕ) (k : ℕ) [NeZero k] (D : Vector ℤ 256) : Vector ℤ 256 :=
  let rec loopX (x s : ℕ) (D : Vector ℤ 256) : Vector ℤ 256 :=
    if h : x < k then
      let gx := g.getD x 0
      let D' :=
        if 3 ≤ gx && gx ≤ 4 then
          (List.range (gx + 2)).foldl (fun D1 t1 =>
            let i : O := ⟨(s + t1 + 15) % 16, Nat.mod_lt _ (by decide)⟩
            (List.range (gx + 2)).foldl (fun D2 t2 =>
              let j : O := ⟨(s + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
              let d := (j.val + 16 - i.val) % 16
              if 4 ≤ d && d ≤ 10 then minMat D2 i j (tlFalseInt - wrapInt i j) else D2) D1) D
        else D
      loopX (x + 1) ((s + gx) % 16) D'
    else D
  termination_by k - x
  loopX 0 0 D

private def addChordsTrue (g : Array ℕ) (k : ℕ) [NeZero k] (D : Vector ℤ 256) : Vector ℤ 256 :=
  let rec loopX (x s : ℕ) (D : Vector ℤ 256) : Vector ℤ 256 :=
    if h : x < k then
      let gx := g.getD x 0
      let y := if x + 1 < k then x + 1 else 0
      let gy := g.getD y 0
      let sy := (s + gx) % 16
      let D' :=
        if 4 ≤ gx + gy && gx ≤ 4 && gy ≤ 4 then
          (List.range (gx + 2)).foldl (fun D1 t1 =>
            let i : O := ⟨(s + t1 + 15) % 16, Nat.mod_lt _ (by decide)⟩
            (List.range (gy + 2)).foldl (fun D2 t2 =>
              let j : O := ⟨(sy + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
              let d1 := (j.val + 16 - i.val) % 16
              let D3 := if 5 ≤ d1 && d1 ≤ 9 then minMat D2 i j (tlTrueInt - wrapInt i j) else D2
              let d2 := (i.val + 16 - j.val) % 16
              if 5 ≤ d2 && d2 ≤ 9 then minMat D3 j i (tlTrueInt - wrapInt j i) else D3) D1) D
        else D
      loopX (x + 1) sy D'
    else D
  termination_by k - x
  loopX 0 0 D

private def buildDistInt (g : Array ℕ) (k : ℕ) [NeZero k] : Vector ℤ 256 :=
  let D0 : Vector ℤ 256 := Vector.replicate 256 (2 * scaleInt)
  let D1 := (List.finRange 16).foldl (fun D i =>
    let D' := minMat D i (i + 1) (arcInt - wrapInt i (i + 1))
    minMat D' (i + 1) i (wrapInt i (i + 1))) D0
  let D2 := addChordsFalse g k D1
  addChordsTrue g k D2

private def relaxRow (D : Vector ℤ 256) (p i : O) : Vector ℤ 256 :=
  let dip := D[i.val * 16 + p.val]'(by omega)
  if dip < 2 * scaleInt then
    (List.finRange 16).foldl (fun acc j =>
      let dpj := acc[p.val * 16 + j.val]'(by omega)
      if dpj < 2 * scaleInt then
        let v := dip + dpj
        if v < acc[i.val * 16 + j.val]'(by omega) then
          acc.set (i.val * 16 + j.val) v (by omega)
        else acc
      else acc) D
  else D

private def relaxStep (D : Vector ℤ 256) (p : O) : Vector ℤ 256 :=
  (List.finRange 16).foldl (fun acc i => relaxRow acc p i) D

private def hasNegDiag (D : Vector ℤ 256) : Bool :=
  (List.finRange 16).any fun i => decide (D[i.val * 16 + i.val]'(by omega) < 0)

private def floydIntLoop (D : Vector ℤ 256) : List O → Bool
  | [] => true
  | p :: ps =>
    let D' := relaxStep D p
    if hasNegDiag D' then false else floydIntLoop D' ps

private def feasibleInt (k : ℕ) [NeZero k] (g : Array ℕ) : Bool :=
  floydIntLoop (buildDistInt g k) (List.finRange 16)

private def asArr (k : ℕ) (arr : Array ℕ) (i : Fin k) : ℕ := arr.getD i.val 0

private theorem validDist_relaxRow {pot : O → ℚ} {D : Vector ℤ 256} (hD : ValidDist pot D) (p i : O) :
    ValidDist pot (relaxRow D p i) := by
  unfold relaxRow
  dsimp only
  split_ifs with hlt
  · suffices ∀ (l : List O) (acc : Vector ℤ 256), ValidDist pot acc →
        (scaleInt : ℚ) * (pot p - pot i) ≤ (D[i.val * 16 + p.val]'(by omega) : ℚ) →
        ValidDist pot (l.foldl (fun acc j =>
          let dpj := acc[p.val * 16 + j.val]'(by omega)
          if dpj < 2 * scaleInt then
            let v := D[i.val * 16 + p.val]'(by omega) + dpj
            if v < acc[i.val * 16 + j.val]'(by omega) then
              acc.set (i.val * 16 + j.val) v (by omega)
            else acc
          else acc) acc) from
      this (List.finRange 16) D hD (hD i p)
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons j js ih =>
      intro acc hacc hdip
      simp only [List.foldl_cons]
      apply ih _ _ hdip
      split_ifs with h1 h2
      · intro r c
        by_cases hrc : r.val * 16 + c.val = i.val * 16 + j.val
        · have hr : r = i := Fin.ext (by omega)
          have hc : c = j := Fin.ext (by omega)
          subst hr; subst hc
          have hset : (acc.set (r.val * 16 + c.val) (D[r.val * 16 + p.val]'(by omega) + acc[p.val * 16 + c.val]'(by omega)) (by omega))[r.val * 16 + c.val]'(by omega) =
              D[r.val * 16 + p.val]'(by omega) + acc[p.val * 16 + c.val]'(by omega) := by simp
          rw [hset, Int.cast_add]
          have hdpj := hacc p c
          linarith
        · have hset : (acc.set (i.val * 16 + j.val) (D[i.val * 16 + p.val]'(by omega) + acc[p.val * 16 + j.val]'(by omega)) (by omega))[r.val * 16 + c.val]'(by omega) =
              acc[r.val * 16 + c.val]'(by omega) :=
            Vector.getElem_set_ne (by omega) (by omega) (Ne.symm hrc)
          rw [hset]; exact hacc r c
      · exact hacc
      · exact hacc
  · exact hD

private theorem feasibleInt_true_of_feasible {k : ℕ} [NeZero k] (arr : Array ℕ)
    (hsum : (∑ j : Fin k, asArr k arr j) = 16)
    (h : OwnerAnnulus.Sixteen.Wide.Arcs.feasible (asArr k arr) = true) :
    feasibleInt k arr = true := by
  let g := asArr k arr
  obtain ⟨pot, hpot⟩ := potential_of_feasible g h
  have hScalePos : (0 : ℚ) < (scaleInt : ℚ) := by norm_num [scaleInt]
  have hD0 : ValidDist pot (Vector.replicate 256 (2 * scaleInt)) := by
    intro i j
    have h0 := hpot i j
    have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g i j ≤ 2 := by
      unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by
        split_ifs
        · unfold turnLimit OwnerAnnulus.Sixteen.Window.wrap; split_ifs <;> norm_num
        · exact le_refl 2)))
    have hget : (Vector.replicate 256 (2 * scaleInt))[i.val * 16 + j.val]'(by omega) = 2 * scaleInt := by simp
    rw [hget]
    push_cast
    nlinarith
  let D1 : Vector ℤ 256 := (List.finRange 16).foldl (fun D i =>
      let D' := minMat D i (i + 1) (arcInt - wrapInt i (i + 1))
      minMat D' (i + 1) i (wrapInt i (i + 1))) (Vector.replicate 256 (2 * scaleInt))
  have hD1 : ValidDist pot D1 := by
    suffices ∀ (l : List O) (D : Vector ℤ 256), ValidDist pot D →
        ValidDist pot (l.foldl (fun D i =>
          let D' := minMat D i (i + 1) (arcInt - wrapInt i (i + 1))
          minMat D' (i + 1) i (wrapInt i (i + 1))) D) from
      this (List.finRange 16) _ hD0
    intro l
    induction l with
    | nil => intro D hD; exact hD
    | cons i is ih =>
      intro D hD
      simp only [List.foldl_cons]
      apply ih
      apply validDist_minMat
      · apply validDist_minMat hD
        have h0 := hpot i (i + 1)
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g i (i + 1) ≤ arcTurnCap - OwnerAnnulus.Sixteen.Window.wrap i (i + 1) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial; exact le_trans (min_le_left _ _) (by simp)
        rw [Int.cast_sub, wrapInt_eq]
        have harc : (arcInt : ℚ) = (scaleInt : ℚ) * arcTurnCap := by norm_num [arcInt, scaleInt, arcTurnCap]
        rw [harc]; nlinarith
      · have h0 := hpot (i + 1) i
        have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g (i + 1) i ≤ OwnerAnnulus.Sixteen.Window.wrap i (i + 1) := by
          unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp))
        rw [wrapInt_eq]; nlinarith
  have hStartMod : ∀ (x : ℕ) (hx : x < k),
      ((OwnerAnnulus.Sixteen.Wide.Paths.startAt g x : ℕ) : O) = OwnerAnnulus.Sixteen.Wide.Arcs.start g ⟨x, hx⟩ := fun _ _ => rfl
  have hTouchHelper (x : Fin k) (s : ℕ) (hs : (s : O) = OwnerAnnulus.Sixteen.Wide.Arcs.start g x)
      (t : ℕ) (ht : t ≤ g x + 1) (hgx : g x ≤ 4) :
      OwnerAnnulus.Sixteen.Wide.Arcs.touches g x ⟨(s + t + 15) % 16, Nat.mod_lt _ (by decide)⟩ := by
    refine ⟨⟨t, by omega⟩, ht, ?_⟩
    rw [← hs]
    apply Fin.ext
    change ((s + t + 15) % 16 + 1) % 16 = (s % 16 + t % 16) % 16
    omega
  have hD2 : ValidDist pot (addChordsFalse arr k D1) := by
    unfold addChordsFalse
    suffices ∀ (x s : ℕ) (D : Vector ℤ 256),
        ValidDist pot D → (∀ hx : x < k, (s : O) = OwnerAnnulus.Sixteen.Wide.Arcs.start g ⟨x, hx⟩) →
        ValidDist pot (addChordsFalse.loopX arr k x s D) from
      this 0 0 D1 hD1 (fun hx => by simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt])
    intro x
    induction hrem : k - x generalizing x with
    | zero =>
      intro s D hD _
      rw [addChordsFalse.loopX]
      have hnot : ¬x < k := by omega
      simp [hnot, hD]
    | succ r ih =>
      intro s D hD hs
      rw [addChordsFalse.loopX]
      have hx : x < k := by omega
      simp only [hx, dite_true]
      apply ih (x + 1) (by omega) ((s + arr.getD x 0) % 16)
      · split_ifs with hcond
        · obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp hcond
          have hgx4 : g ⟨x, hx⟩ ≤ 4 := of_decide_eq_true h4
          have hOuter : ∀ (l1 : List ℕ) (Dcur : Vector ℤ 256),
              (∀ t1 ∈ l1, t1 ≤ g ⟨x, hx⟩ + 1) → ValidDist pot Dcur →
              ValidDist pot (l1.foldl (fun D1 t1 =>
                let i : O := ⟨(s + t1 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                (List.range (arr.getD x 0 + 2)).foldl (fun D2 t2 =>
                  let j : O := ⟨(s + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                  let d := (j.val + 16 - i.val) % 16
                  if 4 ≤ d && d ≤ 10 then minMat D2 i j (tlFalseInt - wrapInt i j) else D2) D1) Dcur) := by
            intro l1
            induction l1 with
            | nil => intro Dcur _ hDc; exact hDc
            | cons t1 ts1 ih1 =>
              intro Dcur hl1 hDc
              simp only [List.foldl_cons]
              apply ih1 _ (fun t ht => hl1 t (List.mem_cons_of_mem _ ht))
              have ht1 : t1 ≤ g ⟨x, hx⟩ + 1 := hl1 t1 (List.mem_cons_self ..)
              let i : O := ⟨(s + t1 + 15) % 16, Nat.mod_lt _ (by decide)⟩
              have hInner : ∀ (l2 : List ℕ) (Dcur2 : Vector ℤ 256),
                  (∀ t2 ∈ l2, t2 ≤ g ⟨x, hx⟩ + 1) → ValidDist pot Dcur2 →
                  ValidDist pot (l2.foldl (fun D2 t2 =>
                    let j : O := ⟨(s + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                    let d := (j.val + 16 - i.val) % 16
                    if 4 ≤ d && d ≤ 10 then minMat D2 i j (tlFalseInt - wrapInt i j) else D2) Dcur2) := by
                intro l2
                induction l2 with
                | nil => intro Dcur2 _ hDc2; exact hDc2
                | cons t2 ts2 ih2 =>
                  intro Dcur2 hl2 hDc2
                  simp only [List.foldl_cons]
                  apply ih2 _ (fun t ht => hl2 t (List.mem_cons_of_mem _ ht))
                  split_ifs with hd
                  · obtain ⟨hd4, hd10⟩ := Bool.and_eq_true_iff.mp hd
                    let j : O := ⟨(s + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                    apply validDist_minMat hDc2
                    have hSteps : 4 ≤ steps i j ∧ steps i j ≤ 10 :=
                      ⟨of_decide_eq_true hd4, of_decide_eq_true hd10⟩
                    have hBnd := steps_bound_false i j hSteps
                    have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g false i j :=
                      ⟨hBnd.1, hBnd.2, ⟨x, hx⟩, ⟨x, hx⟩,
                        hTouchHelper ⟨x, hx⟩ s (hs hx) t1 ht1 hgx4,
                        hTouchHelper ⟨x, hx⟩ s (hs hx) t2 (hl2 t2 (List.mem_cons_self ..)) hgx4,
                        rfl⟩
                    have h0 := hpot i j
                    have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g i j ≤ turnLimit false - OwnerAnnulus.Sixteen.Window.wrap i j := by
                      unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
                      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp [hAllow])))
                    rw [Int.cast_sub, wrapInt_eq]
                    have htl : (tlFalseInt : ℚ) = (scaleInt : ℚ) * turnLimit false := by
                      norm_num [tlFalseInt, scaleInt, turnLimit]
                    rw [htl]; nlinarith
                  · exact hDc2
              exact hInner _ Dcur (fun t2 ht2 => Nat.lt_succ_iff.mp (List.mem_range.mp ht2)) hDc
          exact hOuter _ D (fun t1 ht1 => Nat.lt_succ_iff.mp (List.mem_range.mp ht1)) hD
        · exact hD
      · intro hx1
        have hstep : OwnerAnnulus.Sixteen.Wide.Arcs.start g ⟨x + 1, hx1⟩ = OwnerAnnulus.Sixteen.Wide.Arcs.start g ⟨x, hx⟩ + (g ⟨x, hx⟩ : O) := by
          simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.sum_range_succ, show (x : Fin k) = ⟨x, hx⟩ from
            Fin.ext (Nat.mod_eq_of_lt hx)]
        rw [hstep, ← hs hx]
        apply Fin.ext
        change ((s + arr.getD x 0) % 16) % 16 = (s % 16 + arr.getD x 0 % 16) % 16
        omega
  have hD3 : ValidDist pot (buildDistInt arr k) := by
    unfold buildDistInt
    dsimp only
    unfold addChordsTrue
    suffices ∀ (x s : ℕ) (D : Vector ℤ 256),
        ValidDist pot D → (∀ hx : x < k, (s : O) = OwnerAnnulus.Sixteen.Wide.Arcs.start g ⟨x, hx⟩) →
        ValidDist pot (addChordsTrue.loopX arr k x s D) from
      this 0 0 _ hD2 (fun hx => by simp [OwnerAnnulus.Sixteen.Wide.Arcs.start, OwnerAnnulus.Sixteen.Wide.Paths.startAt])
    intro x
    induction hrem : k - x generalizing x with
    | zero =>
      intro s D hD _
      rw [addChordsTrue.loopX]
      have hnot : ¬x < k := by omega
      simp [hnot, hD]
    | succ r ih =>
      intro s D hD hs
      rw [addChordsTrue.loopX]
      have hx : x < k := by omega
      simp only [hx, dite_true]
      let xFin : Fin k := ⟨x, hx⟩
      let yFin : Fin k := xFin + 1
      have hyVal : (if x + 1 < k then x + 1 else 0) = yFin.val := by
        dsimp only [yFin, xFin]
        change (if x + 1 < k then x + 1 else 0) = (x + 1 % k) % k
        by_cases hk1 : k = 1
        · have hx0 : x = 0 := by omega
          simp [hk1, hx0]
        · rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
          by_cases hlt : x + 1 < k
          · simp [hlt, Nat.mod_eq_of_lt hlt]
          · have heq : x + 1 = k := by omega
            simp [heq]
      have hsy : (((s + arr.getD x 0) % 16 : ℕ) : O) = OwnerAnnulus.Sixteen.Wide.Arcs.start g yFin := by
        rw [← endAt_eq_start_succ g hsum xFin]
        unfold OwnerAnnulus.Sixteen.Wide.Arcs.endAt
        rw [← hs hx]
        apply Fin.ext
        change ((s + arr.getD x 0) % 16) % 16 = (s % 16 + arr.getD x 0 % 16) % 16
        omega
      apply ih (x + 1) (by omega) ((s + arr.getD x 0) % 16)
      · by_cases hcond : (decide (4 ≤ arr.getD x 0 + arr.getD (if x + 1 < k then x + 1 else 0) 0) &&
            decide (arr.getD x 0 ≤ 4) && decide (arr.getD (if x + 1 < k then x + 1 else 0) 0 ≤ 4)) = true
        · rw [ite_eq_left hcond]
          obtain ⟨hcond1, hgy4b⟩ := Bool.and_eq_true_iff.mp hcond
          obtain ⟨_, hgx4b⟩ := Bool.and_eq_true_iff.mp hcond1
          have hgx4 : g xFin ≤ 4 := of_decide_eq_true hgx4b
          have hgy4 : g yFin ≤ 4 := by
            have : arr.getD (if x + 1 < k then x + 1 else 0) 0 ≤ 4 := of_decide_eq_true hgy4b
            rwa [hyVal] at this
          have hOuter : ∀ (l1 : List ℕ) (Dcur : Vector ℤ 256),
              (∀ t1 ∈ l1, t1 ≤ g xFin + 1) → ValidDist pot Dcur →
              ValidDist pot (l1.foldl (fun D1 t1 =>
                let i : O := ⟨(s + t1 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                (List.range (arr.getD (if x + 1 < k then x + 1 else 0) 0 + 2)).foldl (fun D2 t2 =>
                  let j : O := ⟨((s + arr.getD x 0) % 16 + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                  let d1 := (j.val + 16 - i.val) % 16
                  let D3 := if 5 ≤ d1 && d1 ≤ 9 then minMat D2 i j (tlTrueInt - wrapInt i j) else D2
                  let d2 := (i.val + 16 - j.val) % 16
                  if 5 ≤ d2 && d2 ≤ 9 then minMat D3 j i (tlTrueInt - wrapInt j i) else D3) D1) Dcur) := by
            intro l1
            induction l1 with
            | nil => intro Dcur _ hDc; exact hDc
            | cons t1 ts1 ih1 =>
              intro Dcur hl1 hDc
              simp only [List.foldl_cons]
              apply ih1 _ (fun t ht => hl1 t (List.mem_cons_of_mem _ ht))
              have ht1 : t1 ≤ g xFin + 1 := hl1 t1 (List.mem_cons_self ..)
              let i : O := ⟨(s + t1 + 15) % 16, Nat.mod_lt _ (by decide)⟩
              have hInner : ∀ (l2 : List ℕ) (Dcur2 : Vector ℤ 256),
                  (∀ t2 ∈ l2, t2 ≤ g yFin + 1) → ValidDist pot Dcur2 →
                  ValidDist pot (l2.foldl (fun D2 t2 =>
                    let j : O := ⟨((s + arr.getD x 0) % 16 + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                    let d1 := (j.val + 16 - i.val) % 16
                    let D3 := if 5 ≤ d1 && d1 ≤ 9 then minMat D2 i j (tlTrueInt - wrapInt i j) else D2
                    let d2 := (i.val + 16 - j.val) % 16
                    if 5 ≤ d2 && d2 ≤ 9 then minMat D3 j i (tlTrueInt - wrapInt j i) else D3) Dcur2) := by
                intro l2
                induction l2 with
                | nil => intro Dcur2 _ hDc2; exact hDc2
                | cons t2 ts2 ih2 =>
                  intro Dcur2 hl2 hDc2
                  simp only [List.foldl_cons]
                  apply ih2 _ (fun t ht => hl2 t (List.mem_cons_of_mem _ ht))
                  have ht2 : t2 ≤ g yFin + 1 := hl2 t2 (List.mem_cons_self ..)
                  let j : O := ⟨((s + arr.getD x 0) % 16 + t2 + 15) % 16, Nat.mod_lt _ (by decide)⟩
                  have hti := hTouchHelper xFin s (hs hx) t1 ht1 hgx4
                  have htj := hTouchHelper yFin ((s + arr.getD x 0) % 16) hsy t2 ht2 hgy4
                  have hD3step : ValidDist pot
                      (if (decide (5 ≤ (j.val + 16 - i.val) % 16) && decide ((j.val + 16 - i.val) % 16 ≤ 9)) = true then
                        minMat Dcur2 i j (tlTrueInt - wrapInt i j) else Dcur2) := by
                    by_cases hd : (decide (5 ≤ (j.val + 16 - i.val) % 16) && decide ((j.val + 16 - i.val) % 16 ≤ 9)) = true
                    · rw [ite_eq_left hd]
                      obtain ⟨hd5, hd9⟩ := Bool.and_eq_true_iff.mp hd
                      apply validDist_minMat hDc2
                      have hBnd := steps_bound_true i j ⟨of_decide_eq_true hd5, of_decide_eq_true hd9⟩
                      have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g true i j :=
                        ⟨hBnd.1, hBnd.2, xFin, yFin, hti, htj, Or.inl rfl⟩
                      have h0 := hpot i j
                      have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g i j ≤ turnLimit true - OwnerAnnulus.Sixteen.Window.wrap i j := by
                        unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
                        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by simp [hAllow])))
                      rw [Int.cast_sub, wrapInt_eq]
                      have htl : (tlTrueInt : ℚ) = (scaleInt : ℚ) * turnLimit true := by
                        norm_num [tlTrueInt, scaleInt, turnLimit]
                      rw [htl]; nlinarith
                    · rw [ite_eq_right hd]; exact hDc2
                  by_cases hd2 : (decide (5 ≤ (i.val + 16 - j.val) % 16) && decide ((i.val + 16 - j.val) % 16 ≤ 9)) = true
                  · rw [ite_eq_left hd2]
                    obtain ⟨hd5, hd9⟩ := Bool.and_eq_true_iff.mp hd2
                    apply validDist_minMat hD3step
                    have hBnd := steps_bound_true j i ⟨of_decide_eq_true hd5, of_decide_eq_true hd9⟩
                    have hAllow : OwnerAnnulus.Sixteen.Wide.Arcs.allowed g true j i :=
                      ⟨hBnd.1, hBnd.2, yFin, xFin, htj, hti, Or.inr rfl⟩
                    have h0 := hpot j i
                    have hInit : OwnerAnnulus.Sixteen.Wide.Arcs.initial g j i ≤ turnLimit true - OwnerAnnulus.Sixteen.Window.wrap j i := by
                      unfold OwnerAnnulus.Sixteen.Wide.Arcs.initial
                      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by simp [hAllow])))
                    rw [Int.cast_sub, wrapInt_eq]
                    have htl : (tlTrueInt : ℚ) = (scaleInt : ℚ) * turnLimit true := by
                      norm_num [tlTrueInt, scaleInt, turnLimit]
                    rw [htl]; nlinarith
                  · rw [ite_eq_right hd2]; exact hD3step
              exact hInner _ Dcur (fun t2 ht2 => by
                have := Nat.lt_succ_iff.mp (List.mem_range.mp ht2)
                rwa [hyVal] at this) hDc
          exact hOuter _ D (fun t1 ht1 => Nat.lt_succ_iff.mp (List.mem_range.mp ht1)) hD
        · rw [ite_eq_right hcond]; exact hD
      · intro hx1
        have hEq : yFin = ⟨x + 1, hx1⟩ := Fin.ext (by rw [← hyVal, ite_eq_left hx1])
        rwa [← hEq]
  -- Now induction on floydIntLoop
  have hLoop : ∀ (ps : List O) (D : Vector ℤ 256), ValidDist pot D → floydIntLoop D ps = true := by
    intro ps
    induction ps with
    | nil => intro D _; rfl
    | cons p ps ih =>
      intro D hD
      unfold floydIntLoop
      have hStep : ValidDist pot (relaxStep D p) := by
        unfold relaxStep
        suffices ∀ (l : List O) (acc : Vector ℤ 256), ValidDist pot acc →
            ValidDist pot (l.foldl (fun acc i => relaxRow acc p i) acc) from
          this (List.finRange 16) D hD
        intro l
        induction l with
        | nil => intro acc hacc; exact hacc
        | cons i is ihl =>
          intro acc hacc
          simp only [List.foldl_cons]
          exact ihl _ (validDist_relaxRow hacc p i)
      have hNoNeg : hasNegDiag (relaxStep D p) = false := by
        unfold hasNegDiag
        rw [List.any_eq_false]
        intro i _
        have hdiag := hStep i i
        rw [sub_self, mul_zero] at hdiag
        have h0 : (0 : ℤ) ≤ (relaxStep D p)[i.val * 16 + i.val]'(by omega) := by exact_mod_cast hdiag
        simp [not_lt.mpr h0]
      simp [hNoNeg, ih _ hStep]
  exact hLoop (List.finRange 16) _ hD3

/-! ### 6. Fast O(k) role-budget & canonicality & DFS walker -/

private def countArr (k : ℕ) (arr : Array ℕ) : Vector ℕ 16 :=
  let rec loop (x s : ℕ) (cnt : Vector ℕ 16) : Vector ℕ 16 :=
    if x < k then
      let s' := (s + arr.getD x 0) % 16
      let idx : Fin 16 := ⟨s', Nat.mod_lt _ (by decide)⟩
      loop (x + 1) s' (cnt.set idx.val (cnt[idx.val] + 1) idx.isLt)
    else cnt
  termination_by k - x
  loop 0 0 (Vector.replicate 16 0)

private theorem countArr_get (k : ℕ) [NeZero k] (arr : Array ℕ) (i : O) :
    (countArr k arr)[i.val] = OwnerAnnulus.Sixteen.Wide.Arcs.count (asArr k arr) i := by
  let g := asArr k arr
  unfold countArr
  suffices ∀ (x s : ℕ) (cnt : Vector ℕ 16),
      x ≤ k → (s : O) = ((OwnerAnnulus.Sixteen.Wide.Paths.startAt g x : ℕ) : O) →
      (countArr.loop k arr x s cnt)[i.val] =
        cnt[i.val] + (Finset.univ.filter fun j : Fin k => x ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i).card by
    have h := this 0 0 (Vector.replicate 16 0) (Nat.zero_le k) (by simp [OwnerAnnulus.Sixteen.Wide.Paths.startAt])
    have h0 : (Vector.replicate 16 0)[i.val] = 0 := by simp
    rw [h0, zero_add] at h
    rw [h]
    unfold OwnerAnnulus.Sixteen.Wide.Arcs.count
    congr 1
  intro x
  induction hrem : k - x generalizing x with
  | zero =>
    intro s cnt hxk _
    rw [countArr.loop]
    have hnot : ¬x < k := by omega
    simp only [hnot, ite_false]
    have hempty : (Finset.univ.filter fun j : Fin k => x ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := j.isLt; omega
    rw [hempty, Finset.card_empty, add_zero]
  | succ r ih =>
    intro s cnt hxk hs
    rw [countArr.loop]
    have hx : x < k := by omega
    simp only [hx, ite_true]
    let xFin : Fin k := ⟨x, hx⟩
    have hs' : (((s + arr.getD x 0) % 16 : ℕ) : O) = ((OwnerAnnulus.Sixteen.Wide.Paths.startAt g (x + 1) : ℕ) : O) := by
      rw [OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.sum_range_succ]
      change (((s + arr.getD x 0) % 16 : ℕ) : O) = ((OwnerAnnulus.Sixteen.Wide.Paths.startAt g x + g (x : Fin k) : ℕ) : O)
      rw [Nat.cast_add, ← hs, show (x : Fin k) = xFin from Fin.ext (Nat.mod_eq_of_lt hx)]
      apply Fin.ext
      change ((s + arr.getD x 0) % 16) % 16 = (s % 16 + arr.getD x 0 % 16) % 16
      omega
    rw [ih (x + 1) (by omega) ((s + arr.getD x 0) % 16) _ (by omega) hs']
    have hendx : OwnerAnnulus.Sixteen.Wide.Arcs.endAt g xFin = ⟨(s + arr.getD x 0) % 16, Nat.mod_lt _ (by decide)⟩ := by
      rw [OwnerAnnulus.Sixteen.Wide.Arcs.end_prefix]
      have h1 := hs'.symm
      rw [show (((s + arr.getD x 0) % 16 : ℕ) : O) = ⟨(s + arr.getD x 0) % 16, Nat.mod_lt _ (by decide)⟩ from
        Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))] at h1
      exact h1
    have hSet : (cnt.set ((s + arr.getD x 0) % 16) (cnt[(s + arr.getD x 0) % 16]'(Nat.mod_lt _ (by decide)) + 1) (Nat.mod_lt _ (by decide)))[i.val] =
        cnt[i.val] + (if OwnerAnnulus.Sixteen.Wide.Arcs.endAt g xFin = i then 1 else 0) := by
      rw [hendx]
      by_cases hi : i.val = (s + arr.getD x 0) % 16
      · have hEq : (⟨(s + arr.getD x 0) % 16, Nat.mod_lt _ (by decide)⟩ : O) = i := Fin.ext hi.symm
        rw [ite_eq_left hEq]
        simp [hi]
      · have hNe : (⟨(s + arr.getD x 0) % 16, Nat.mod_lt _ (by decide)⟩ : O) ≠ i := fun h => hi (congrArg Fin.val h).symm
        rw [ite_eq_right hNe, add_zero]
        exact Vector.getElem_set_ne (Nat.mod_lt _ (by decide)) i.isLt (Ne.symm hi)
    rw [hSet]
    have hCardSplit : (Finset.univ.filter fun j : Fin k => x ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i).card =
        (if OwnerAnnulus.Sixteen.Wide.Arcs.endAt g xFin = i then 1 else 0) +
        (Finset.univ.filter fun j : Fin k => x + 1 ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i).card := by
      let S := Finset.univ.filter fun j : Fin k => x + 1 ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i
      have hnotmem : xFin ∉ S := by simp [S, xFin]
      by_cases hxi : OwnerAnnulus.Sixteen.Wide.Arcs.endAt g xFin = i
      · have hEq : (Finset.univ.filter fun j : Fin k => x ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i) = insert xFin S := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, xFin]
          constructor
          · rintro ⟨hle, heq⟩
            by_cases hjx : j.val = x
            · left; exact Fin.ext hjx
            · right; exact ⟨by omega, heq⟩
          · rintro (rfl | ⟨hlt, heq⟩)
            · exact ⟨le_refl x, hxi⟩
            · exact ⟨by omega, heq⟩
        rw [hEq, Finset.card_insert_of_notMem hnotmem, ite_eq_left hxi]
        dsimp only [S]; omega
      · have hEq : (Finset.univ.filter fun j : Fin k => x ≤ j.val ∧ OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j = i) = S := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          constructor
          · rintro ⟨hle, heq⟩
            have hjx : j.val ≠ x := fun h => hxi ((Fin.ext h : j = xFin) ▸ heq)
            exact ⟨by omega, heq⟩
          · rintro ⟨hlt, heq⟩
            exact ⟨by omega, heq⟩
        rw [hEq, ite_eq_right hxi, zero_add]
    omega

private def roleOkFast (k : ℕ) (arr : Array ℕ) : Bool :=
  let cnt := countArr k arr
  let ok4 := (List.finRange 16).all fun i => decide (cnt[i.val] ≤ 4)
  if !ok4 then false
  else
    let (n1, n2, n3, n4) := (List.finRange 16).foldl (fun (a, b, c, d) i =>
      match cnt[i.val] with
      | 1 => (a + 1, b, c, d)
      | 2 => (a, b + 1, c, d)
      | 3 => (a, b, c + 1, d)
      | 4 => (a, b, c, d + 1)
      | _ => (a, b, c, d)) (0, 0, 0, 0)
    decide ((n1, n2, n3, n4) ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k)

private theorem roleOkFast_eq (k : ℕ) [NeZero k] (arr : Array ℕ) :
    roleOkFast k arr =
      decide ((∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count (asArr k arr) i ≤ 4) ∧
        DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count (asArr k arr)) ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k) := by
  let g := asArr k arr
  have hCnt := countArr_get k arr
  have hFold (l : List O) (a b c d : ℕ) :
      l.foldl (fun (p : ℕ × ℕ × ℕ × ℕ) i =>
        match (countArr k arr)[i.val] with
        | 1 => (p.1 + 1, p.2.1, p.2.2.1, p.2.2.2)
        | 2 => (p.1, p.2.1 + 1, p.2.2.1, p.2.2.2)
        | 3 => (p.1, p.2.1, p.2.2.1 + 1, p.2.2.2)
        | 4 => (p.1, p.2.1, p.2.2.1, p.2.2.2 + 1)
        | _ => p) (a, b, c, d) =
      (a + (l.filter fun i => decide (OwnerAnnulus.Sixteen.Wide.Arcs.count g i = 1)).length,
       b + (l.filter fun i => decide (OwnerAnnulus.Sixteen.Wide.Arcs.count g i = 2)).length,
       c + (l.filter fun i => decide (OwnerAnnulus.Sixteen.Wide.Arcs.count g i = 3)).length,
       d + (l.filter fun i => decide (OwnerAnnulus.Sixteen.Wide.Arcs.count g i = 4)).length) := by
    induction l generalizing a b c d with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldl_cons, List.filter_cons, hCnt i]
      cases hc : OwnerAnnulus.Sixteen.Wide.Arcs.count g i with
      | zero => simp [ih]
      | succ n1 =>
        cases n1 with
        | zero => simp [ih]; omega
        | succ n2 =>
          cases n2 with
          | zero => simp [ih]; omega
          | succ n3 =>
            cases n3 with
            | zero => simp [ih]; omega
            | succ n4 =>
              cases n4 with
              | zero => simp [ih]; omega
              | succ n5 => simp [ih]
  have hLen (v : ℕ) : ((List.finRange 16).filter fun i => decide (OwnerAnnulus.Sixteen.Wide.Arcs.count g i = v)).length =
      DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.level (OwnerAnnulus.Sixteen.Wide.Arcs.count g) v := by
    unfold DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.level
    have hnodup : ((List.finRange 16).filter fun i => decide (OwnerAnnulus.Sixteen.Wide.Arcs.count g i = v)).Nodup :=
      (List.nodup_finRange 16).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext i; simp
  unfold roleOkFast
  dsimp only
  have hOk4 : ((List.finRange 16).all fun i => decide ((countArr k arr)[i.val] ≤ 4)) =
      decide (∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count g i ≤ 4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq, hCnt]
    rfl
  rw [hOk4]
  by_cases h4 : ∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count g i ≤ 4
  · simp only [decide_eq_true h4, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [hFold, zero_add, zero_add, zero_add, zero_add, hLen 1, hLen 2, hLen 3, hLen 4]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun hp => ⟨h4, hp⟩, fun hp => hp.2⟩
  · simp only [decide_eq_false h4, Bool.not_false, ite_true]
    symm
    exact decide_eq_false (fun hp => h4 hp.1)

private def lexLeRot (k : ℕ) (arr : Array ℕ) (rev : Bool) (a : ℕ) : Bool :=
  let rec go (j : ℕ) : Bool :=
    if j < k then
      let idx := if rev then (a + k - j) % k else (j + k - a) % k
      let x := arr.getD j 0
      let y := arr.getD idx 0
      if x < y then true
      else if y < x then false
      else go (j + 1)
    else true
  termination_by k - j
  go 0

private def isCanonicalFast (k : ℕ) (arr : Array ℕ) : Bool :=
  let rec loopRot (a : ℕ) : Bool :=
    if a < k then
      if lexLeRot k arr false a && lexLeRot k arr true a then loopRot (a + 1) else false
    else true
  termination_by k - a
  loopRot 0

private theorem lexLeRot_of_pack_le {k : ℕ} [NeZero k] (arr : Array ℕ)
    (hcap : ∀ j : Fin k, asArr k arr j ≤ 4) (rev : Bool) (a : Fin k)
    (hle : pack (asArr k arr) ≤ normalized (asArr k arr) rev a) :
    lexLeRot k arr rev a.val = true := by
  let g := asArr k arr
  let h : Fin k → ℕ := fun j => g (oldShell rev a j)
  have hIdx (j : ℕ) (hj : j < k) :
      arr.getD (if rev then (a.val + k - j) % k else (j + k - a.val) % k) 0 = h ⟨j, hj⟩ := by
    dsimp only [h, g, asArr, oldShell]
    congr 1
    cases rev
    · have : (⟨j, hj⟩ - a : Fin k).val = (j + k - a.val) % k := by
        rw [Fin.sub_def]
        dsimp only
        have ha := a.isLt
        congr 1; omega
      exact this.symm
    · have : (a - ⟨j, hj⟩ : Fin k).val = (a.val + k - j) % k := by
        rw [Fin.sub_def]
        dsimp only
        have ha := a.isLt
        congr 1; omega
      exact this.symm
  -- If lexLeRot returns false, there is a first index j where h j < g j, which implies pack h < pack g!
  by_contra hfalse
  have hfb : lexLeRot k arr rev a.val = false := Bool.eq_false_iff.mpr hfalse
  have hDiff : ∀ (j : ℕ), j ≤ k →
      (∀ t : Fin k, t.val < j → g t = h t) →
      lexLeRot.go k arr rev a.val j = false →
      ∃ m : Fin k, (∀ t : Fin k, t.val < m.val → g t = h t) ∧ h m < g m := by
    intro j
    induction hrem : k - j generalizing j with
    | zero =>
      intro hjk _ hf
      rw [lexLeRot.go] at hf
      have : ¬j < k := by omega
      simp [this] at hf
    | succ r ih =>
      intro hjk hpre hf
      rw [lexLeRot.go] at hf
      have hj : j < k := by omega
      simp only [hj, ite_true, hIdx j hj] at hf
      have hgj : arr.getD j 0 = g ⟨j, hj⟩ := rfl
      rw [hgj] at hf
      by_cases hlt : g ⟨j, hj⟩ < h ⟨j, hj⟩
      · simp [hlt] at hf
      · by_cases hgt : h ⟨j, hj⟩ < g ⟨j, hj⟩
        · exact ⟨⟨j, hj⟩, hpre, hgt⟩
        · have heq : g ⟨j, hj⟩ = h ⟨j, hj⟩ := by omega
          simp only [hlt, hgt, ite_false] at hf
          apply ih (j + 1) (by omega) (by omega) _ hf
          intro t ht
          by_cases htj : t.val < j
          · exact hpre t htj
          · have : t = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact heq
  obtain ⟨m, hmpre, hmlt⟩ := hDiff 0 (Nat.zero_le k) (fun _ h => by omega) hfb
  -- Now show pack h < pack g using pack_eq_sum!
  have hPackLt : pack h < pack g := by
    rw [pack_eq_sum, pack_eq_sum]
    have hSplit (f : Fin k → ℕ) : (∑ t : Fin k, f t * 5 ^ (k - 1 - t.val)) =
        (∑ t : Fin k, if t.val < m.val then f t * 5 ^ (k - 1 - t.val) else 0) +
        f m * 5 ^ (k - 1 - m.val) +
        (∑ t : Fin k, if m.val < t.val then f t * 5 ^ (k - 1 - t.val) else 0) := by
      have hEach (t : Fin k) :
          f t * 5 ^ (k - 1 - t.val) =
            (if t.val < m.val then f t * 5 ^ (k - 1 - t.val) else 0) +
            (if t = m then f m * 5 ^ (k - 1 - m.val) else 0) +
            (if m.val < t.val then f t * 5 ^ (k - 1 - t.val) else 0) := by
        rcases lt_trichotomy t.val m.val with h1 | h2 | h3
        · have hne : t ≠ m := fun h => by subst h; omega
          simp [h1, hne, show ¬m.val < t.val by omega]
        · have htm : t = m := Fin.ext h2
          subst htm; simp
        · have hne : t ≠ m := fun h => by subst h; omega
          simp [h3, hne, show ¬t.val < m.val by omega]
      rw [Finset.sum_congr rfl fun t _ => hEach t, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hSplit h, hSplit g]
    have hPreEq : (∑ t : Fin k, if t.val < m.val then h t * 5 ^ (k - 1 - t.val) else 0) =
        (∑ t : Fin k, if t.val < m.val then g t * 5 ^ (k - 1 - t.val) else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rw [hmpre t ht]
      · rfl
    have hTailLt : (∑ t : Fin k, if m.val < t.val then h t * 5 ^ (k - 1 - t.val) else 0) < 5 ^ (k - 1 - m.val) := by
      have hBnd : ∀ (r : ℕ), (∑ i ∈ Finset.range r, 4 * 5 ^ i) + 1 = 5 ^ r := by
        intro r; induction r with | zero => simp | succ r ih => rw [Finset.sum_range_succ]; omega
      let R := k - 1 - m.val
      have hSumLe : (∑ t : Fin k, if m.val < t.val then h t * 5 ^ (k - 1 - t.val) else 0) ≤
          ∑ i ∈ Finset.range R, 4 * 5 ^ i := by
        have h1 : (∑ t : Fin k, if m.val < t.val then h t * 5 ^ (k - 1 - t.val) else 0) ≤
            ∑ t : Fin k, if m.val < t.val then 4 * 5 ^ (k - 1 - t.val) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact Nat.mul_le_mul_right _ (hcap (oldShell rev a t))
          · exact le_refl 0
        have h2 : (∑ t : Fin k, if m.val < t.val then 4 * 5 ^ (k - 1 - t.val) else 0) =
            ∑ i ∈ Finset.range R, 4 * 5 ^ i := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun t _ => k - 1 - t.val) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.mpr (by dsimp [R]; omega)
          · intro t1 ht1 t2 ht2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
            exact Fin.ext (by have := t1.isLt; have := t2.isLt; omega)
          · intro i hi
            have hi' : i < R := Finset.mem_range.mp hi
            refine ⟨⟨k - 1 - i, by dsimp [R] at hi'; omega⟩, ?_, by dsimp [R] at hi' ⊢; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [R] at hi' ⊢; omega
          · intro t _; rfl
        omega
      have hB := hBnd R
      dsimp only [R] at hB hSumLe
      omega
    have hDiffPow : h m * 5 ^ (k - 1 - m.val) + 5 ^ (k - 1 - m.val) ≤ g m * 5 ^ (k - 1 - m.val) := by
      have : h m + 1 ≤ g m := hmlt
      calc h m * 5 ^ (k - 1 - m.val) + 5 ^ (k - 1 - m.val)
          = (h m + 1) * 5 ^ (k - 1 - m.val) := by ring
        _ ≤ g m * 5 ^ (k - 1 - m.val) := Nat.mul_le_mul_right _ this
    omega
  exact absurd hle (not_le_of_gt hPackLt)

private theorem isCanonicalFast_of_min {k : ℕ} [NeZero k] (arr : Array ℕ)
    (hcap : ∀ j : Fin k, asArr k arr j ≤ 4)
    (hmin : ∀ b : Bool, ∀ a : Fin k, pack (asArr k arr) ≤ normalized (asArr k arr) b a) :
    isCanonicalFast k arr = true := by
  unfold isCanonicalFast
  suffices ∀ (a : ℕ), a ≤ k → isCanonicalFast.loopRot k arr a = true from this 0 (Nat.zero_le k)
  intro a
  induction hrem : k - a generalizing a with
  | zero =>
    intro _; rw [isCanonicalFast.loopRot]; simp [show ¬a < k by omega]
  | succ r ih =>
    intro hak
    rw [isCanonicalFast.loopRot]
    have ha : a < k := by omega
    simp only [ha, ite_true]
    have hf := lexLeRot_of_pack_le arr hcap false ⟨a, ha⟩ (hmin false ⟨a, ha⟩)
    have ht := lexLeRot_of_pack_le arr hcap true ⟨a, ha⟩ (hmin true ⟨a, ha⟩)
    simp only [hf, ht, Bool.and_self, ite_true]
    exact ih (a + 1) (by omega) (by omega)

private def packArr (k : ℕ) (arr : Array ℕ) : ℕ :=
  let rec go (j acc : ℕ) : ℕ :=
    if j < k then go (j + 1) (5 * acc + arr.getD j 0) else acc
  termination_by k - j
  go 0 0

private theorem packArr_eq (k : ℕ) (arr : Array ℕ) :
    packArr k arr = pack (asArr k arr) := by
  unfold packArr pack
  suffices ∀ (j acc : ℕ), j ≤ k →
      packArr.go k arr j acc =
        ((List.finRange k).drop j).foldl (fun a t => 5 * a + asArr k arr t) acc by
    simpa using this 0 0 (Nat.zero_le k)
  intro j
  induction hrem : k - j generalizing j with
  | zero =>
    intro acc hjk
    rw [packArr.go]
    have hnot : ¬j < k := by omega
    have hdrop : (List.finRange k).drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hnot, hdrop]
  | succ r ih =>
    intro acc hjk
    rw [packArr.go]
    have hj : j < k := by omega
    simp only [hj, ite_true]
    have hdrop : (List.finRange k).drop j = ⟨j, hj⟩ :: (List.finRange k).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hj])]
      simp [List.getElem_finRange]
    rw [hdrop, List.foldl_cons]
    exact ih (j + 1) (by omega) _ (by omega)

private def localTestFast (k m : ℕ) [NeZero k] [NeZero m] (codes : Array ℤ) (arr : Array ℕ) : Bool :=
  if !isCanonicalFast k arr then true
  else if !roleOkFast k arr then true
  else
    let key : ℤ := Int.ofNat (packArr k arr)
    let idx := seek codes key 32 0 codes.size
    if idx < m && codes.getD idx (-1) == key then true
    else !feasibleInt k arr

private def walkFast (k m : ℕ) [NeZero k] [NeZero m] (codes : Array ℤ) :
    ℕ → ℕ → ℕ → Array ℕ → Bool
  | 0, rem, _, arr => if rem = 0 then localTestFast k m codes arr else true
  | n + 1, rem, minV, arr =>
    let left := n + 1
    if 4 * left < rem || rem < minV * left then true
    else
      let pos := k - left
      (List.range 5).all fun v =>
        if minV ≤ v && v ≤ rem then
          let nextMin := if pos = 0 then v else minV
          walkFast k m codes n (rem - v) nextMin (arr.set! pos v)
        else true

@[no_expose] def fastComplete (k m : ℕ) [NeZero k] [NeZero m] (codes : Array ℤ) : Bool :=
  walkFast k m codes k 16 0 (Array.replicate k 0)

private theorem walkFast_sound (k m : ℕ) [NeZero k] [NeZero m] (codes : Array ℤ)
    (n rem minV : ℕ) (arr : Array ℕ) (hn : n ≤ k) (hsize : arr.size = k)
    (hwalk : walkFast k m codes n rem minV arr = true)
    (g : Fin k → ℕ)
    (hpre : ∀ j : Fin k, j.val < k - n → arr.getD j.val 0 = g j)
    (hcap : ∀ j : Fin k, g j ≤ 4)
    (hmin : ∀ j : Fin k, k - n ≤ j.val → minV ≤ g j)
    (hmin0 : n = k → ∀ j : Fin k, g 0 ≤ g j)
    (hrem : (∑ j : Fin k, if k - n ≤ j.val then g j else 0) = rem) :
    ∃ arr' : Array ℕ, arr'.size = k ∧ (∀ j : Fin k, arr'.getD j.val 0 = g j) ∧
      localTestFast k m codes arr' = true := by
  induction n generalizing rem minV arr with
  | zero =>
    have hrem0 : rem = 0 := by
      rw [← hrem]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := j.isLt
      rw [ite_eq_right (by omega)]
    subst hrem0
    unfold walkFast at hwalk
    rw [ite_eq_left rfl] at hwalk
    exact ⟨arr, hsize, fun j => hpre j (by omega), hwalk⟩
  | succ n ih =>
    have hSumBounds : minV * (n + 1) ≤ rem ∧ rem ≤ 4 * (n + 1) := by
      rw [← hrem]
      have hCount : (Finset.univ.filter fun j : Fin k => k - (n + 1) ≤ j.val).card = n + 1 := by
        have hbij : Finset.card (Finset.univ.filter fun j : Fin k => k - (n + 1) ≤ j.val) =
            Finset.card (Finset.range (n + 1)) := by
          refine Finset.card_bij (fun j _ => j.val - (k - (n + 1))) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr (by have := j.isLt; omega)
          · intro j1 hj1 j2 hj2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            exact Fin.ext (by omega)
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            refine ⟨⟨k - (n + 1) + t, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simpa using hbij
      rw [← Finset.sum_filter]
      constructor
      · calc minV * (n + 1) = ∑ _ ∈ Finset.univ.filter (fun j : Fin k => k - (n + 1) ≤ j.val), minV := by
              rw [Finset.sum_const, hCount, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun j hj => hmin j (Finset.mem_filter.mp hj).2
      · calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin k => k - (n + 1) ≤ j.val), 4 :=
              Finset.sum_le_sum fun j _ => hcap j
          _ = 4 * (n + 1) := by rw [Finset.sum_const, hCount, smul_eq_mul, mul_comm]
    unfold walkFast at hwalk
    dsimp only at hwalk
    have hnotPrune : (decide (4 * (n + 1) < rem) || decide (rem < minV * (n + 1))) = false := by
      simp [show ¬4 * (n + 1) < rem by omega, show ¬rem < minV * (n + 1) by omega]
    rw [ite_eq_right (by simp [hnotPrune])] at hwalk
    let pos := k - (n + 1)
    have hposLt : pos < k := by dsimp [pos]; omega
    let pFin : Fin k := ⟨pos, hposLt⟩
    let v0 := g pFin
    have hv0Lo : minV ≤ v0 := hmin pFin (le_refl pos)
    have hv0Hi4 : v0 ≤ 4 := hcap pFin
    have hv0Rem : v0 ≤ rem := by
      rw [← hrem]
      have hSingle := Finset.single_le_sum
        (f := fun j : Fin k => if k - (n + 1) ≤ j.val then g j else 0)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ pFin)
      simpa [pFin, pos] using hSingle
    have hNext0 := List.all_eq_true.mp hwalk v0 (List.mem_range.mpr (by omega))
    have hCondV0 : (decide (minV ≤ v0) && decide (v0 ≤ rem)) = true := by
      simp [hv0Lo, hv0Rem]
    simp only [hCondV0, ite_true] at hNext0
    let nextMin := if pos = 0 then v0 else minV
    apply ih (rem - v0) nextMin (arr.set! pos v0) (by omega) (by simp [hsize]) hNext0
    · intro j hj
      by_cases hjp : j.val = pos
      · have hEq : j = pFin := Fin.ext hjp
        subst hEq
        have hget : (arr.set! pos v0).getD pos 0 = v0 := by
          simp [Array.getD, Array.set!, hsize, hposLt]
        exact hget
      · have hlt : j.val < pos := by dsimp [pos] at hjp ⊢; omega
        have hget : (arr.set! pos v0).getD j.val 0 = arr.getD j.val 0 := by
          simp [Array.getD, Array.set!, hsize, j.isLt, Ne.symm hjp]
        rw [hget]; exact hpre j hlt
    · intro j hj
      dsimp only [nextMin]
      split_ifs with hp0
      · have hnk : n + 1 = k := by dsimp [pos] at hp0; omega
        have hpfin0 : pFin = 0 := Fin.ext hp0
        simpa [v0, hpfin0] using hmin0 hnk j
      · exact hmin j (by omega)
    · intro hnk; omega
    · have hSplit : (∑ j : Fin k, if k - (n + 1) ≤ j.val then g j else 0) =
          v0 + ∑ j : Fin k, if k - n ≤ j.val then g j else 0 := by
        have hEach (j : Fin k) :
            (if k - (n + 1) ≤ j.val then g j else 0) =
            (if j = pFin then v0 else 0) + (if k - n ≤ j.val then g j else 0) := by
          by_cases hjp : j = pFin
          · subst hjp
            simp [pFin, pos, v0, show ¬k - n ≤ k - (n + 1) by omega]
          · have hne : j.val ≠ k - (n + 1) := fun h => hjp (Fin.ext h)
            by_cases hle : k - n ≤ j.val
            · simp [hjp, hle, show k - (n + 1) ≤ j.val by omega]
            · simp [hjp, hle, show ¬k - (n + 1) ≤ j.val by omega]
        rw [Finset.sum_congr rfl fun j _ => hEach j, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega

theorem complete_of_fast (k m : ℕ) [NeZero k] [NeZero m] (codes : Array ℤ)
    (h : fastComplete k m codes = true) :
    complete k m codes = true := by
  unfold complete
  apply walk_of_all
  intro xs hlen hsum hcapList
  simp only [List.reverse_nil, List.nil_append]
  let g : Fin k → ℕ := asWord k xs
  have hgCap : ∀ j : Fin k, g j ≤ 4 := by
    intro j
    have hlt : j.val < xs.length := by omega
    have hget : g j = xs[j.val] := by simp [g, asWord, hlt]
    rw [hget]
    exact hcapList xs[j.val] (List.getElem_mem hlt)
  have hgSum : (∑ j : Fin k, g j) = 16 := by
    rw [← hsum]
    have hofFn : xs = List.ofFn g := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp [g, asWord, h1]
    conv_rhs => rw [hofFn]
    rw [List.sum_ofFn]
  -- Canonicalize g via pose g!
  let p := pose g
  obtain ⟨hpEq, hpMin⟩ := pose_spec g
  let g' : Fin k → ℕ := fun j => g (oldShell p.2.1 p.2.2 j)
  have hg'Cap : ∀ j : Fin k, g' j ≤ 4 := fun j => hgCap _
  have hg'Sum : (∑ j : Fin k, g' j) = 16 := by
    rw [← hgSum]
    exact Equiv.sum_comp (Equiv.ofBijective (oldShell p.2.1 p.2.2) (oldShell_bijective p.2.1 p.2.2)) g
  have hg'Min : ∀ b : Bool, ∀ a : Fin k, pack g' ≤ normalized g' b a := by
    intro b a
    have hComp : normalized g' b a = normalized g (xor p.2.1 b)
        (if p.2.1 then if b then a - p.2.2 else p.2.2 + a else if b then a - p.2.2 else p.2.2 + a) := by
      unfold normalized
      congr 1; funext j; exact congrArg g (oldShell_comp p.2.1 b p.2.2 a j)
    rw [hComp]
    have hPackG' : pack g' = p.1 := hpEq.symm
    rw [hPackG']
    exact hpMin _ _
  have hg'Min0 : ∀ j : Fin k, g' 0 ≤ g' j := by
    intro j
    have hRot := hg'Min false (-j)
    by_contra hlt
    have hgt : g' j < g' 0 := by omega
    have hFirst : g' (oldShell false (-j) 0) = g' j := by simp [oldShell]
    have hPackLt : normalized g' false (-j) < pack g' := by
      let h := fun t => g' (oldShell false (-j) t)
      have hh0 : h 0 = g' j := hFirst
      rw [normalized, pack_eq_sum, pack_eq_sum]
      have hkpos : 0 < k := NeZero.pos k
      let z : Fin k := ⟨0, hkpos⟩
      have hSplit (f : Fin k → ℕ) : (∑ t : Fin k, f t * 5 ^ (k - 1 - t.val)) =
          f z * 5 ^ (k - 1) + ∑ t : Fin k, if 0 < t.val then f t * 5 ^ (k - 1 - t.val) else 0 := by
        have hEach (t : Fin k) :
            f t * 5 ^ (k - 1 - t.val) =
              (if t = z then f z * 5 ^ (k - 1) else 0) +
              (if 0 < t.val then f t * 5 ^ (k - 1 - t.val) else 0) := by
          by_cases ht : t = z
          · subst ht; simp [z]
          · have hpos : 0 < t.val := by
              have hne : t.val ≠ 0 := fun h0 => ht (Fin.ext h0)
              omega
            simp [ht, hpos]
        rw [Finset.sum_congr rfl fun t _ => hEach t, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hSplit h, hSplit g']
      have hTailLt : (∑ t : Fin k, if 0 < t.val then h t * 5 ^ (k - 1 - t.val) else 0) < 5 ^ (k - 1) := by
        have hBnd : ∀ (r : ℕ), (∑ i ∈ Finset.range r, 4 * 5 ^ i) + 1 = 5 ^ r := by
          intro r; induction r with | zero => simp | succ r ih => rw [Finset.sum_range_succ]; omega
        have h1 : (∑ t : Fin k, if 0 < t.val then h t * 5 ^ (k - 1 - t.val) else 0) ≤
            ∑ t : Fin k, if 0 < t.val then 4 * 5 ^ (k - 1 - t.val) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact Nat.mul_le_mul_right _ (hg'Cap _)
          · exact le_refl 0
        have h2 : (∑ t : Fin k, if 0 < t.val then 4 * 5 ^ (k - 1 - t.val) else 0) =
            ∑ i ∈ Finset.range (k - 1), 4 * 5 ^ i := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun t _ => k - 1 - t.val) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.mpr (by omega)
          · intro t1 ht1 t2 ht2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
            exact Fin.ext (by have := t1.isLt; have := t2.isLt; omega)
          · intro i hi
            have hi' := Finset.mem_range.mp hi
            refine ⟨⟨k - 1 - i, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro t _; rfl
        have := hBnd (k - 1)
        omega
      have hDiff : h z * 5 ^ (k - 1) + 5 ^ (k - 1) ≤ g' z * 5 ^ (k - 1) := by
        have : h z + 1 ≤ g' z := by simpa [z, hh0] using hgt
        calc h z * 5 ^ (k - 1) + 5 ^ (k - 1) = (h z + 1) * 5 ^ (k - 1) := by ring
          _ ≤ g' z * 5 ^ (k - 1) := Nat.mul_le_mul_right _ this
      omega
    exact absurd hRot (not_le_of_gt hPackLt)
  -- Apply walkFast_sound to g'!
  obtain ⟨arr', _, harr'Eq, hLocalFast⟩ :=
    walkFast_sound k m codes k 16 0 (Array.replicate k 0) (le_refl k) (by simp) h g'
      (fun j hj => by omega) hg'Cap (fun _ _ => Nat.zero_le _) (fun _ => hg'Min0)
      (by simpa using hg'Sum)
  have hAsArr : asArr k arr' = g' := funext harr'Eq
  have hCanon : isCanonicalFast k arr' = true :=
    isCanonicalFast_of_min arr' (hAsArr ▸ hg'Cap) (hAsArr ▸ hg'Min)
  unfold localTestFast at hLocalFast
  simp only [hCanon, Bool.not_true, Bool.false_eq_true, ite_false] at hLocalFast
  change localTest m codes g = true
  unfold localTest
  by_cases hRole : roleOkFast k arr' = false
  · rw [roleOkFast_eq, hAsArr] at hRole
    have hRoleNot : ¬((∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count g' i ≤ 4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g') ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k) :=
      of_decide_eq_false hRole
    have hRoleNotG : ¬((∀ i, OwnerAnnulus.Sixteen.Wide.Arcs.count g i ≤ 4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (OwnerAnnulus.Sixteen.Wide.Arcs.count g) ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows k) :=
      fun hgR => hRoleNot ((dihedral_count_profile g hgSum p.2.1 p.2.2).mp hgR)
    rw [decide_eq_true hRoleNotG]; rfl
  · have hRoleT : roleOkFast k arr' = true := Bool.eq_true_of_not_eq_false hRole
    simp only [hRoleT, Bool.not_true, Bool.false_eq_true, ite_false] at hLocalFast
    let key : ℤ := Int.ofNat (packArr k arr')
    have hKeyEq : key = (p.1 : ℤ) := by
      dsimp only [key]
      rw [packArr_eq, hAsArr]
      exact congrArg Int.ofNat hpEq.symm
    let idx := seek codes key 32 0 codes.size
    by_cases hHit : (decide (idx < m) && (codes.getD idx (-1) == key)) = true
    · obtain ⟨hIdxLt, hCodeEq⟩ := Bool.and_eq_true_iff.mp hHit
      have hltM : idx < m := of_decide_eq_true hIdxLt
      have hCode : codes.getD idx (-1) = key := beq_iff_eq.mp hCodeEq
      have hFits : Fits codes g (nomination (m := m) codes g) := by
        intro j
        unfold nomination atWord
        dsimp only [p] at hKeyEq hltM hCode ⊢
        have hSeekEq : seek codes (pose g).1 32 0 codes.size = idx := by
          dsimp only [idx]; rw [hKeyEq]
        rw [hSeekEq, Nat.mod_eq_of_lt hltM]
        have hGet0 : codes.getD idx 0 = codes.getD idx (-1) := by
          unfold Array.getD
          split_ifs with hlt
          · rfl
          · exfalso
            have hneg : (-1 : ℤ) = key := by simp [Array.getD, hlt] at hCode
            have hnn : (0 : ℤ) ≤ key := Int.natCast_nonneg _
            omega
        rw [hGet0, hCode]
        have hToNat : key.toNat = pack g' := by
          dsimp only [key]
          rw [packArr_eq, hAsArr]
          rfl
        rw [hToNat, word_pack g' hg'Cap]
        exact (raw_oldShell g p.2.1 p.2.2 j).symm
      rw [decide_eq_true hFits]; simp
    · rw [ite_eq_right hHit] at hLocalFast
      have hFeasIntFalse : feasibleInt k arr' = false := by
        cases hf : feasibleInt k arr'
        · rfl
        · simp [hf] at hLocalFast
      have hFeasGFalse : OwnerAnnulus.Sixteen.Wide.Arcs.feasible g = false := by
        cases hfg : OwnerAnnulus.Sixteen.Wide.Arcs.feasible g
        · rfl
        · exfalso
          have hfg' : OwnerAnnulus.Sixteen.Wide.Arcs.feasible g' = true := dihedral_feasible g hgSum hgCap p.2.1 p.2.2 hfg
          have hfi : feasibleInt k arr' = true :=
            feasibleInt_true_of_feasible arr' (hAsArr ▸ hg'Sum) (hAsArr ▸ hfg')
          rw [hfi] at hFeasIntFalse
          cases hFeasIntFalse
      rw [hFeasGFalse]; simp

end FastCover
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover
