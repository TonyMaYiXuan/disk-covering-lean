module

public import DiskCovering.N29.Lower.B16.K10.DiskFootprint
public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.N29.Lower.B16.OuterTenBook
public import DiskCovering.N29.Lower.B16.RingChordWindow
meta import DiskCovering.N29.Lower.B16.K10.DiskFootprint
meta import DiskCovering.N29.Lower.B16.K10.HighData
meta import DiskCovering.N29.Lower.B16.OuterTenBook
meta import DiskCovering.N29.Lower.B16.RingChordWindow

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
abbrev Row := Fin 356
abbrev Chord := Fin 20
abbrev Kind := Fin 3
abbrev Shell := Fin 10
abbrev Pair := Shell × Shell
def book : Array Int := (Exact.Certificate.PackedData.decode packet).getD #[]
def rowIndex (r:Row) := (book.getD (21*r.val) 0).toNat
def witness (r:Row) (j:Chord) := (book.getD (21*r.val+1+j.val) 0).toNat
def piece (j:Chord) : Pair :=
  let a:Shell:=⟨j.val%10,by omega⟩
  (a,a+if j.val<10 then 2 else 3)
def index (x y:Shell) : Chord :=
  let z:=if y=x+2 then x.val else if x=y+2 then y.val else if y=x+3 then 10+x.val else 10+y.val
  ⟨z,by dsimp only [z];split_ifs <;> omega⟩
def pattern (k:Kind) : List Pair := ![[(0,3),(4,7)],[(7,9),(0,3),(3,6)],[(4,6),(7,9),(0,3)]] k
def side (f:Bool) (a:Shell) (t:Pair) := (oldShell f a t.1,oldShell f a t.2)
def present (i:Id) (t:Pair) : Prop := ∃ f∈source i,shellSite t.1∈f ∧ shellSite t.2∈f
instance (i:Id) (t:Pair):Decidable (present i t):=by unfold present;infer_instance
def forbidden (i:Id) : Prop:=∃ k:Kind,∃ f:Bool,∃ a:Shell,∀ e∈pattern k,present i (side f a e)
instance (i:Id):Decidable (forbidden i):=by unfold forbidden;infer_instance

def decode (c:Nat) : List O :=
  ((List.range 16).takeWhile (fun n=>1 < (c >>> (4*n)))).map (fun n=>⟨(c >>> (4*n))%16,by omega⟩)
def cycle (g:Shell→ℕ) (c:Nat) (f:Bool) (a:Shell) : List O :=
  let shifted:=(decode c).map (oldHand (offset g f a) f)
  if f then shifted.reverse else shifted
def path (g:Shell→ℕ) (x y:Shell) (start prev:O):List O→ℚ
  | []=>DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y prev start
  | j::js=>DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y prev j+path g x y start j js
def negative (g:Shell→ℕ) (x y:Shell) : List O→Bool
  | []=>false
  | j::js=>decide (path g x y j j js<0)
def word (r:Row) : Shell→ℕ := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.word 10 (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.codes.getD (rowIndex r) 0).toNat
def checked (r:Row) (f:Bool) (a:Shell) (e:Chord) : Bool :=
  let c:=witness r e
  let b:=side f a (piece e)
  c==0 || negative (raw (word r) f a) b.1 b.2 (cycle (word r) c f a)
def indexed (i:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Prop := ∃ r:Row,rowIndex r=i.val
def covers (r:Row) (f:Bool) (a:Shell) (k:Kind):Prop:=
  ∃ e∈pattern k,0<witness r (index (side f a e).1 (side f a e).2)
instance (r:Row) (f:Bool) (a:Shell) (k:Kind):Decidable (covers r f a k):=by unfold covers;infer_instance

theorem relative : ∀ (f:Bool) (a:Shell) (g:Bool) (b:Shell) (h:Bool) (c:Shell),
    ∃ (u:Bool) (w:Shell),∀ j:Shell,oldShell f a (oldShell u w j)=oldShell g b (oldShell h c j):=by native_decide
theorem pair_index : ∀ (f:Bool) (a:Shell) (k:Kind),∀ t∈pattern k,
    let s:=side f a t;let e:=piece (index s.1 s.2)
    (e.1=s.1 ∧ e.2=s.2) ∨ (e.2=s.1 ∧ e.1=s.2) := by native_decide
theorem proper : ∀ (f:Bool) (a:Shell) (k:Kind),∀ t∈pattern k,(side f a t).1≠(side f a t).2 :=by native_decide
theorem sound {g:Shell→ℕ} {x y:Shell} (phi:O→ℝ)
    (bound:∀ i j,phi j-phi i≤(DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y i j:ℝ)) (ls:List O) : negative g x y ls=false:=by
  have walk (start prev:O) (tail:List O):phi start-phi prev≤(path g x y start prev tail:ℝ):=by
    induction tail generalizing prev with
    | nil=>exact bound prev start
    | cons j js ih=>simp only [path,Rat.cast_add];linarith only [bound prev j,ih j]
  cases ls with
  | nil=>rfl
  | cons j js=>
    have b:=walk j j js
    rw [sub_self] at b
    simp only [negative,decide_eq_false_iff_not,not_lt]
    exact_mod_cast b
private def psi (s : O) (f : Bool) (i : O) : ℚ :=
  if f then -((if i = 0 then 1 else 0) + carry (s - 1) (-i)) else carry s i

private theorem oldHand_props :
    (∀ s i j : O, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap (oldHand s false i) (oldHand s false j) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j + psi s false j - psi s false i) ∧
    (∀ s i j : O, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap (oldHand s true j) (oldHand s true i) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j + psi s true j - psi s true i) ∧
    (∀ s i j : O, Residual.Bridge.Receiver.BridgeLeaf.steps (oldHand s false i) (oldHand s false j) = Residual.Bridge.Receiver.BridgeLeaf.steps i j) ∧
    (∀ s i j : O, Residual.Bridge.Receiver.BridgeLeaf.steps (oldHand s true j) (oldHand s true i) = Residual.Bridge.Receiver.BridgeLeaf.steps i j) ∧
    (∀ s i j : O, (oldHand s false j = oldHand s false i + 1) ↔ (j = i + 1)) ∧
    (∀ s i j : O, (oldHand s true i = oldHand s true j + 1) ↔ (j = i + 1)) := by
  native_decide

private theorem raw_oldShell (g : Shell → ℕ) (f : Bool) (a j : Shell) :
    raw g f a (oldShell f a j) = g j := by
  cases f <;> simp [raw, oldShell]

private theorem sum_raw (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (f : Bool) (a : Shell) :
    (∑ j : Shell, raw g f a j) = 16 := by
  have h : (fun j : Shell => raw g f a j) = fun j => g (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a f j) := by
    funext j; cases f <;> rfl
  rw [h, Equiv.sum_comp (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a f) g, hsum]

section
open Fin.NatCast

private theorem start_succ (h : Shell → ℕ) (hsum : (∑ j : Shell, h j) = 16) (u : Shell) :
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start h (u + 1) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start h u + (h u : O) := by
  have huCast : ((u.val : ℕ) : Shell) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
  unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start
  by_cases hlt : u.val + 1 < 10
  · have hv : (u + 1).val = u.val + 1 := by
      change (u.val + 1) % 10 = u.val + 1
      exact Nat.mod_eq_of_lt hlt
    rw [hv, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt, Finset.sum_range_succ, huCast, Nat.cast_add]; rfl
  · have hu9 : u.val = 9 := by have := u.isLt; omega
    have hv : (u + 1).val = 0 := by change (u.val + 1) % 10 = 0; omega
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

private theorem start_raw_false (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (a z : Shell) :
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g false a) (oldShell false a z) = offset g false a + DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z := by
  rcases z with ⟨k, hk⟩
  induction k with
  | zero =>
    change DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g false a) (oldShell false a 0) = offset g false a + DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g 0
    simp [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start, offset, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt]
  | succ k ih =>
    let u : Shell := ⟨k, by omega⟩
    have hu1 : (⟨k + 1, hk⟩ : Shell) = u + 1 := by
      apply Fin.ext; change k + 1 = (k + 1) % 10; exact (Nat.mod_eq_of_lt hk).symm
    have hsh : oldShell false a (u + 1) = oldShell false a u + 1 := by simp [oldShell]; abel
    rw [hu1, hsh, start_succ (raw g false a) (sum_raw g hsum false a), start_succ g hsum u,
      raw_oldShell, ih (by omega)]
    abel

private theorem start_raw_true (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (a z : Shell) :
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (g z : O) = offset g true a - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z := by
  rcases z with ⟨k, hk⟩
  induction k with
  | zero =>
    change DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a 0) + (g 0 : O) = offset g true a - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g 0
    simp [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start, offset, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt, raw_oldShell]
  | succ k ih =>
    let u : Shell := ⟨k, by omega⟩
    have hu1 : (⟨k + 1, hk⟩ : Shell) = u + 1 := by
      apply Fin.ext; change k + 1 = (k + 1) % 10; exact (Nat.mod_eq_of_lt hk).symm
    have hsh : oldShell true a (u + 1) + 1 = oldShell true a u := by simp [oldShell]; abel
    have hstep := start_succ (raw g true a) (sum_raw g hsum true a) (oldShell true a (u + 1))
    rw [hsh, raw_oldShell] at hstep
    have hprev := ih (by omega)
    rw [hu1, start_succ g hsum u]
    rw [hstep] at hprev
    calc DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a (u + 1)) + (g (u + 1) : O)
      _ = (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a (u + 1)) + (g (u + 1) : O) + (g u : O)) - (g u : O) := by abel
      _ = offset g true a - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g u - (g u : O) := by rw [hprev]
      _ = offset g true a - (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g u + (g u : O)) := by abel

private theorem touches_raw (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (hcap : ∀ j, g j ≤ 4)
    (f : Bool) (a z : Shell) (i : O) :
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches (raw g f a) (oldShell f a z) (oldHand (offset g f a) f i) ↔ DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches g z i := by
  unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches
  rw [raw_oldShell]
  cases f with
  | false =>
    rw [start_raw_false g hsum a z]
    simp only [oldHand, Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand, Bool.false_eq_true, ↓reduceIte]
    constructor <;> rintro ⟨k, hk, heq⟩ <;> refine ⟨k, hk, ?_⟩
    · calc i + 1 = (offset g false a + i + 1) - offset g false a := by abel
        _ = (offset g false a + DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z + (k.val : O)) - offset g false a := by rw [heq]
        _ = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z + (k.val : O) := by abel
    · calc offset g false a + i + 1 = offset g false a + (i + 1) := by abel
        _ = offset g false a + (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z + (k.val : O)) := by rw [heq]
        _ = offset g false a + DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z + (k.val : O) := by abel
  | true =>
    have hst := start_raw_true g hsum a z
    simp only [oldHand, Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand, ↓reduceIte]
    constructor
    · rintro ⟨k, hk, heq⟩
      let k' : Fin 6 := ⟨g z + 1 - k.val, by have := hcap z; omega⟩
      have hcast : (k.val : O) + (k'.val : O) = (g z : O) + 1 := by
        have hnat : k.val + k'.val = g z + 1 := by dsimp [k']; omega
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : Nat => (n : O)) hnat
      refine ⟨k', by dsimp [k']; omega, ?_⟩
      have h1 : offset g true a - i = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (k.val : O) := by
        calc offset g true a - i = offset g true a + (-i - 1) + 1 := by abel
          _ = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (k.val : O) := heq
      have hgz : (g z : O) = (k.val : O) + (k'.val : O) - 1 := eq_sub_iff_add_eq.mpr hcast.symm
      calc i + 1 = offset g true a - (offset g true a - i) + 1 := by abel
        _ = offset g true a - (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (k.val : O)) + 1 := by rw [h1]
        _ = offset g true a - (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (g z : O)) + (k'.val : O) := by
            rw [hgz]; abel
        _ = offset g true a - (offset g true a - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z) + (k'.val : O) := by rw [hst]
        _ = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z + (k'.val : O) := by abel
    · rintro ⟨k, hk, heq⟩
      let k' : Fin 6 := ⟨g z + 1 - k.val, by have := hcap z; omega⟩
      have hcast : (k.val : O) + (k'.val : O) = (g z : O) + 1 := by
        have hnat : k.val + k'.val = g z + 1 := by dsimp [k']; omega
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : Nat => (n : O)) hnat
      have hgz : (g z : O) = (k.val : O) + (k'.val : O) - 1 := eq_sub_iff_add_eq.mpr hcast.symm
      refine ⟨k', by dsimp [k']; omega, ?_⟩
      calc offset g true a + (-i - 1) + 1 = offset g true a + 1 - (i + 1) := by abel
        _ = offset g true a + 1 - (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z + (k.val : O)) := by rw [heq]
        _ = (offset g true a - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g z) - (g z : O) + (k'.val : O) := by rw [hgz]; abel
        _ = (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (g z : O)) - (g z : O) + (k'.val : O) := by rw [← hst]
        _ = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (raw g true a) (oldShell true a z) + (k'.val : O) := by abel

end

private theorem linked_oldShell (w f : Bool) (a x y : Shell) :
    linked w (oldShell f a x) (oldShell f a y) ↔ linked w x y := by
  cases w with
  | false =>
    simp only [linked, Bool.false_eq_true, ↓reduceIte, oldShell]
    cases f <;> simp
  | true =>
    cases f with
    | false =>
      simp only [linked, Bool.false_eq_true, ↓reduceIte, oldShell]
      constructor <;> rintro (h | h)
      · left; calc x + 1 = (x - a + 1) + a := by abel
          _ = (y - a) + a := by rw [h]
          _ = y := by abel
      · right; calc y + 1 = (y - a + 1) + a := by abel
          _ = (x - a) + a := by rw [h]
          _ = x := by abel
      · left; rw [← h]; abel
      · right; rw [← h]; abel
    | true =>
      simp only [linked, ↓reduceIte, oldShell]
      constructor <;> rintro (h | h)
      · right; calc y + 1 = a - (a - y) + 1 := by abel
          _ = a - (a - x + 1) + 1 := by rw [← h]
          _ = x := by abel
      · left; calc x + 1 = a - (a - x) + 1 := by abel
          _ = a - (a - y + 1) + 1 := by rw [← h]
          _ = y := by abel
      · right; rw [← h]; abel
      · left; rw [← h]; abel

private theorem oldShell_surj (f : Bool) (a u : Shell) : ∃ z : Shell, oldShell f a z = u := by
  refine ⟨if f then a - u else a + u, ?_⟩
  cases f <;> simp [oldShell]

private theorem allowed_raw (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (hcap : ∀ j, g j ≤ 4)
    (w f : Bool) (a : Shell) (i j : O) :
    let u := if f then oldHand (offset g f a) f j else oldHand (offset g f a) f i
    let v := if f then oldHand (offset g f a) f i else oldHand (offset g f a) f j
    allowed (raw g f a) w u v ↔ allowed g w i j := by
  unfold allowed
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [oldHand_props.2.2.1]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    constructor
    · rintro ⟨x', y', hx', hy', hl⟩
      obtain ⟨x, rfl⟩ := oldShell_surj false a x'
      obtain ⟨y, rfl⟩ := oldShell_surj false a y'
      exact ⟨x, y, (touches_raw g hsum hcap false a x i).mp hx',
        (touches_raw g hsum hcap false a y j).mp hy', (linked_oldShell w false a x y).mp hl⟩
    · rintro ⟨x, y, hx, hy, hl⟩
      exact ⟨oldShell false a x, oldShell false a y,
        (touches_raw g hsum hcap false a x i).mpr hx,
        (touches_raw g hsum hcap false a y j).mpr hy, (linked_oldShell w false a x y).mpr hl⟩
  | true =>
    simp only [↓reduceIte]
    rw [oldHand_props.2.2.2.1]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    have hlink_symm (x y : Shell) : linked w y x ↔ linked w x y := by
      cases w <;> simp [linked, eq_comm, or_comm]
    constructor
    · rintro ⟨x', y', hx', hy', hl⟩
      obtain ⟨y, rfl⟩ := oldShell_surj true a x'
      obtain ⟨x, rfl⟩ := oldShell_surj true a y'
      exact ⟨x, y, (touches_raw g hsum hcap true a x i).mp hy',
        (touches_raw g hsum hcap true a y j).mp hx',
        (hlink_symm x y).mp ((linked_oldShell w true a y x).mp hl)⟩
    · rintro ⟨x, y, hx, hy, hl⟩
      exact ⟨oldShell true a y, oldShell true a x,
        (touches_raw g hsum hcap true a y j).mpr hy,
        (touches_raw g hsum hcap true a x i).mpr hx,
        (linked_oldShell w true a y x).mpr ((hlink_symm x y).mpr hl)⟩

private theorem present_raw (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (hcap : ∀ j, g j ≤ 4)
    (f : Bool) (a x y : Shell) (i j : O) :
    let u := if f then oldHand (offset g f a) f j else oldHand (offset g f a) f i
    let v := if f then oldHand (offset g f a) f i else oldHand (offset g f a) f j
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present (raw g f a) (oldShell f a x) (oldShell f a y) u v ↔
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j := by
  unfold DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [oldHand_props.2.2.1, touches_raw g hsum hcap false a x i, touches_raw g hsum hcap false a y j,
      touches_raw g hsum hcap false a y i, touches_raw g hsum hcap false a x j]
  | true =>
    simp only [↓reduceIte]
    rw [oldHand_props.2.2.2.1, touches_raw g hsum hcap true a x j, touches_raw g hsum hcap true a y i,
      touches_raw g hsum hcap true a y j, touches_raw g hsum hcap true a x i]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    tauto

private theorem comb_shift {a b a' b' d : ℚ} {pa pb : Prop}
    (ha : (pa → a ≤ 2 ∧ a + d ≤ 2 ∧ a' = a + d) ∧ (¬pa → a = 2 ∧ a' = 2))
    (hb : (pb → b ≤ 2 ∧ b + d ≤ 2 ∧ b' = b + d) ∧ (¬pb → b = 2 ∧ b' = 2)) :
    ((pa ∨ pb) → min a b ≤ 2 ∧ min a b + d ≤ 2 ∧ min a' b' = min a b + d) ∧
    (¬(pa ∨ pb) → min a b = 2 ∧ min a' b' = 2) := by
  constructor
  · intro h
    by_cases hpa : pa <;> by_cases hpb : pb
    · obtain ⟨ha1, ha2, ha3⟩ := ha.1 hpa
      obtain ⟨hb1, hb2, hb3⟩ := hb.1 hpb
      refine ⟨(min_le_left _ _).trans ha1, ?_, by rw [ha3, hb3, min_add_add_right]⟩
      rw [← min_add_add_right]; exact (min_le_left _ _).trans ha2
    · obtain ⟨ha1, ha2, ha3⟩ := ha.1 hpa
      obtain ⟨hb1, hb2⟩ := hb.2 hpb
      rw [hb1, hb2, ha3, min_eq_left ha1, min_eq_left ha2]
      exact ⟨ha1, ha2, rfl⟩
    · obtain ⟨ha1, ha2⟩ := ha.2 hpa
      obtain ⟨hb1, hb2, hb3⟩ := hb.1 hpb
      rw [ha1, ha2, hb3, min_eq_right hb1, min_eq_right hb2]
      exact ⟨hb1, hb2, rfl⟩
    · exfalso; exact h.elim hpa hpb
  · intro h
    have hpa : ¬pa := fun p => h (Or.inl p)
    have hpb : ¬pb := fun p => h (Or.inr p)
    rw [(ha.2 hpa).1, (hb.2 hpb).1, (ha.2 hpa).2, (hb.2 hpb).2, min_self]
    exact ⟨rfl, rfl⟩

private theorem wrap_le_two (u v : O) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v ≤ 2 := by
  unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap; split_ifs <;> norm_num

private theorem arcCap_sub_wrap_le_two (u v : O) : arcTurnCap - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v ≤ 2 := by
  unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap; split_ifs <;> norm_num [arcTurnCap]

private theorem turnLimit_sub_wrap_le_two (w : Bool) (u v : O) :
    Residual.Bridge.Receiver.BridgeLeaf.turnLimit w - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v ≤ 2 := by
  cases w <;> unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap <;> split_ifs <;> norm_num [Residual.Bridge.Receiver.BridgeLeaf.turnLimit]

def activeEdge (g : Shell → ℕ) (x y : Shell) (i j : O) : Bool :=
  decide (j = i + 1 ∨ i = j + 1 ∨ allowed g false i j ∨ allowed g true i j ∨
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j)

private theorem initialWith_raw (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16)
    (hcap : ∀ j, g j ≤ 4) (f : Bool) (a x y : Shell) (i j : O)
    (hact : activeEdge g x y i j = true) :
    let u := if f then oldHand (offset g f a) f j else oldHand (offset g f a) f i
    let v := if f then oldHand (offset g f a) f i else oldHand (offset g f a) f j
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith (raw g f a) (oldShell f a x) (oldShell f a y) u v =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y i j + psi (offset g f a) f i - psi (offset g f a) f j := by
  dsimp only
  set s := offset g f a
  set u := if f then oldHand s f j else oldHand s f i
  set v := if f then oldHand s f i else oldHand s f j
  set d := psi s f i - psi s f j
  have hwrap_ij : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j - d := by
    cases f with
    | false => simp only [u, v, d, Bool.false_eq_true, ↓reduceIte]; rw [oldHand_props.1]; ring
    | true => simp only [u, v, d, ↓reduceIte]; rw [oldHand_props.2.1]; ring
  have hwrap_ji : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap v u = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i + d := by
    cases f with
    | false => simp only [u, v, d, Bool.false_eq_true, ↓reduceIte]; rw [oldHand_props.1]; ring
    | true => simp only [u, v, d, ↓reduceIte]; rw [oldHand_props.2.1]; ring
  have hfwd : (v = u + 1) ↔ (j = i + 1) := by
    cases f with
    | false => exact oldHand_props.2.2.2.2.1 s i j
    | true => exact oldHand_props.2.2.2.2.2 s i j
  have hbwd : (u = v + 1) ↔ (i = j + 1) := by
    cases f with
    | false => exact oldHand_props.2.2.2.2.1 s j i
    | true => exact oldHand_props.2.2.2.2.2 s j i
  have hallF : allowed (raw g f a) false u v ↔ allowed g false i j := allowed_raw g hsum hcap false f a i j
  have hallT : allowed (raw g f a) true u v ↔ allowed g true i j := allowed_raw g hsum hcap true f a i j
  have hpres : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present (raw g f a) (oldShell f a x) (oldShell f a y) u v ↔
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j := present_raw g hsum hcap f a x y i j
  have leaf (P Q : Prop) [Decidable P] [Decidable Q] (hpq : Q ↔ P) (val val' : ℚ)
      (h1 : val ≤ 2) (h2 : val' ≤ 2) (heq : val' = val + d) :
      (P → (if P then val else 2) ≤ 2 ∧ (if P then val else 2) + d ≤ 2 ∧
        (if Q then val' else 2) = (if P then val else 2) + d) ∧
      (¬P → (if P then val else 2) = 2 ∧ (if Q then val' else 2) = 2) := by
    constructor
    · intro hp; rw [ite_eq_left hp, ite_eq_left (hpq.mpr hp)]; exact ⟨h1, heq ▸ h2, heq⟩
    · intro hnp; rw [ite_eq_right hnp, ite_eq_right (fun hq => hnp (hpq.mp hq))]; exact ⟨rfl, rfl⟩
  have c1 := leaf (j = i + 1) (v = u + 1) hfwd (arcTurnCap - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j) (arcTurnCap - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v)
    (arcCap_sub_wrap_le_two i j) (arcCap_sub_wrap_le_two u v) (by rw [hwrap_ij]; ring)
  have c2 := leaf (i = j + 1) (u = v + 1) hbwd (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap v u)
    (wrap_le_two j i) (wrap_le_two v u) hwrap_ji
  have c3 := leaf (allowed g false i j) (allowed (raw g f a) false u v) hallF
    (Residual.Bridge.Receiver.BridgeLeaf.turnLimit false - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j) (Residual.Bridge.Receiver.BridgeLeaf.turnLimit false - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v)
    (turnLimit_sub_wrap_le_two false i j) (turnLimit_sub_wrap_le_two false u v) (by rw [hwrap_ij]; ring)
  have c4 := leaf (allowed g true i j) (allowed (raw g f a) true u v) hallT
    (Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j) (Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v)
    (turnLimit_sub_wrap_le_two true i j) (turnLimit_sub_wrap_le_two true u v) (by rw [hwrap_ij]; ring)
  have c5 := leaf (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j)
    (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present (raw g f a) (oldShell f a x) (oldShell f a y) u v) hpres
    (Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j) (Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v)
    (turnLimit_sub_wrap_le_two true i j) (turnLimit_sub_wrap_le_two true u v) (by rw [hwrap_ij]; ring)
  have c34 := comb_shift c3 c4
  have c234 := comb_shift c2 c34
  have c1234 := comb_shift c1 c234
  have cAll := comb_shift c1234 c5
  have hdisj : ((j = i + 1 ∨ i = j + 1 ∨ allowed g false i j ∨ allowed g true i j) ∨
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j) := by
    rcases of_decide_eq_true hact with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr h
  have hmain := (cAll.1 hdisj).2.2
  have hrewriteL : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith (raw g f a) (oldShell f a x) (oldShell f a y) u v =
      min (initial (raw g f a) u v) (if DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present (raw g f a) (oldShell f a x) (oldShell f a y) u v
        then Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap u v else 2) := by
    unfold DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith
    by_cases hp : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present (raw g f a) (oldShell f a x) (oldShell f a y) u v
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hle2 : initial (raw g f a) u v ≤ 2 := by
        by_cases h1234 : (j = i + 1 ∨ i = j + 1 ∨ allowed g false i j ∨ allowed g true i j)
        · obtain ⟨_, hle, heq⟩ := c1234.1 h1234
          change initial g i j + d ≤ 2 at hle
          change initial (raw g f a) u v = initial g i j + d at heq
          linarith
        · exact ((c1234.2 h1234).2).le
      exact (min_eq_left hle2).symm
  have hrewriteR : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y i j =
      min (initial g i j) (if DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j
        then Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2) := by
    unfold DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith
    by_cases hp : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hle2 : initial g i j ≤ 2 := by
        by_cases h1234 : (j = i + 1 ∨ i = j + 1 ∨ allowed g false i j ∨ allowed g true i j)
        · exact (c1234.1 h1234).1
        · exact ((c1234.2 h1234).1).le
      exact (min_eq_left hle2).symm
  rw [hrewriteL, hrewriteR]
  unfold initial
  rw [hmain]
  dsimp only [d]
  ring

private def walkW (W : O → O → ℚ) (start prev : O) : List O → ℚ
  | [] => W prev start
  | x :: xs => W prev x + walkW W start x xs

private def allEdges (P : O → O → Prop) (start prev : O) : List O → Prop
  | [] => P prev start
  | x :: xs => P prev x ∧ allEdges P start x xs

private theorem walkW_append (W : O → O → ℚ) (start prev y : O) (xs ys : List O) :
    walkW W start prev (xs ++ y :: ys) = walkW W y prev xs + walkW W start y ys := by
  induction xs generalizing prev with
  | nil => simp [walkW]
  | cons x xs ih => simp [walkW, ih, add_assoc]

private theorem allEdges_append {P : O → O → Prop} (start prev y : O) (xs ys : List O) :
    allEdges P start prev (xs ++ y :: ys) ↔ allEdges P y prev xs ∧ allEdges P start y ys := by
  induction xs generalizing prev with
  | nil => simp [allEdges]
  | cons x xs ih => simp [allEdges, ih, and_assoc]

private theorem walkW_map_shift {W₁ W₂ : O → O → ℚ} {h : O → O} {φ : O → ℚ}
    (start prev : O) (xs : List O)
    (hok : allEdges (fun u v => W₂ (h u) (h v) = W₁ u v + φ u - φ v) start prev xs) :
    walkW W₂ (h start) (h prev) (xs.map h) = walkW W₁ start prev xs + φ prev - φ start := by
  induction xs generalizing prev with
  | nil => exact hok
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := hok
    simp only [List.map_cons, walkW]
    rw [ih x h2, h1]; ring

private theorem walkW_reverse_shift {W₁ W₂ : O → O → ℚ} {h : O → O} {φ : O → ℚ}
    (start prev : O) (xs : List O)
    (hok : allEdges (fun u v => W₂ (h v) (h u) = W₁ u v + φ u - φ v) start prev xs) :
    walkW W₂ (h prev) (h start) (xs.reverse.map h) = walkW W₁ start prev xs + φ prev - φ start := by
  induction xs generalizing prev with
  | nil => exact hok
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := hok
    simp only [List.reverse_cons, List.map_append, List.map_singleton, walkW]
    rw [walkW_append, ih x h2]
    simp only [walkW]
    rw [h1]; ring

def cycleActive (g : Shell → ℕ) (x y : Shell) (start prev : O) : List O → Bool
  | [] => activeEdge g x y prev start
  | j :: js => activeEdge g x y prev j && cycleActive g x y start j js

private theorem allEdges_of_cycleActive {g : Shell → ℕ} {x y : Shell} {P : O → O → Prop}
    (himp : ∀ u v, activeEdge g x y u v = true → P u v) (start prev : O) (js : List O)
    (h : cycleActive g x y start prev js = true) : allEdges P start prev js := by
  induction js generalizing prev with
  | nil => exact himp prev start h
  | cons j js ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨himp prev j h1, ih j h2⟩

def activeNeg (g : Shell → ℕ) (x y : Shell) : List O → Bool
  | [] => false
  | j :: js => cycleActive g x y j j js && decide (path g x y j j js < 0)

private theorem path_eq_walkW (g : Shell → ℕ) (x y : Shell) (start prev : O) (js : List O) :
    path g x y start prev js = walkW (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y) start prev js := by
  induction js generalizing prev with
  | nil => rfl
  | cons j js ih => simp [path, walkW, ih]

theorem negative_raw (g : Shell → ℕ) (hsum : (∑ j : Shell, g j) = 16) (hcap : ∀ j, g j ≤ 4)
    (f : Bool) (a x y : Shell) (c : Nat)
    (hok : activeNeg g x y (decode c) = true) :
    negative (raw g f a) (oldShell f a x) (oldShell f a y) (cycle g c f a) = true := by
  cases hdec : decode c with
  | nil => rw [hdec] at hok; cases hok
  | cons j js =>
    rw [hdec] at hok
    obtain ⟨hact, hneg⟩ := Bool.and_eq_true_iff.mp hok
    have hlt : path g x y j j js < 0 := of_decide_eq_true hneg
    let h := oldHand (offset g f a) f
    let W₁ := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y
    let W₂ := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith (raw g f a) (oldShell f a x) (oldShell f a y)
    let φ := psi (offset g f a) f
    cases f with
    | false =>
      have hcy : cycle g c false a = h j :: js.map h := by
        simp [cycle, hdec, h]
      rw [hcy, negative, decide_eq_true_eq, path_eq_walkW]
      have hedge : allEdges (fun u v => W₂ (h u) (h v) = W₁ u v + φ u - φ v) j j js :=
        allEdges_of_cycleActive (fun u v ha => initialWith_raw g hsum hcap false a x y u v ha) j j js hact
      have hw := walkW_map_shift (W₁ := W₁) (W₂ := W₂) (h := h) (φ := φ) j j js hedge
      rw [path_eq_walkW] at hlt
      linarith
    | true =>
      have hedge : allEdges (fun u v => W₂ (h v) (h u) = W₁ u v + φ u - φ v) j j js :=
        allEdges_of_cycleActive (fun u v ha => initialWith_raw g hsum hcap true a x y u v ha) j j js hact
      rw [path_eq_walkW] at hlt
      cases hjs : js.reverse with
      | nil =>
        have hjs0 : js = [] := List.reverse_eq_nil_iff.mp hjs
        subst hjs0
        have hcy : cycle g c true a = [h j] := by simp [cycle, hdec, h]
        rw [hcy, negative, decide_eq_true_eq, path_eq_walkW]
        have h1 : W₂ (h j) (h j) = W₁ j j + φ j - φ j := hedge
        change W₂ (h j) (h j) < 0
        change W₁ j j < 0 at hlt
        linarith
      | cons last midRev =>
        have hjs_eq : js = midRev.reverse ++ [last] := by
          have := congrArg List.reverse hjs
          simpa using this
        have hcy : cycle g c true a = h last :: (midRev.map h ++ [h j]) := by
          simp [cycle, hdec, h, hjs_eq]
        rw [hcy, negative, decide_eq_true_eq, path_eq_walkW]
        rw [hjs_eq] at hedge hlt
        obtain ⟨hmid, hlast⟩ := (allEdges_append j j last midRev.reverse []).mp hedge
        have hback : W₂ (h j) (h last) = W₁ last j + φ last - φ j := hlast
        have hrev := walkW_reverse_shift (W₁ := W₁) (W₂ := W₂) (h := h) (φ := φ) last j midRev.reverse hmid
        rw [List.reverse_reverse] at hrev
        have hw2 : walkW W₂ (h last) (h last) (midRev.map h ++ [h j]) =
            walkW W₂ (h j) (h last) (midRev.map h) + W₂ (h j) (h last) := by
          simpa [walkW] using walkW_append W₂ (h last) (h last) (h j) (midRev.map h) []
        have hw1 : walkW W₁ j j (midRev.reverse ++ [last]) =
            walkW W₁ last j midRev.reverse + W₁ last j := by
          simpa [walkW] using walkW_append W₁ j j last midRev.reverse []
        linarith

def checkedBase (r : Row) (e : Chord) : Bool :=
  let g := (Vector.ofFn (word r)).get
  let c := witness r e
  let b := piece e
  c == 0 || activeNeg g b.1 b.2 (decode c)

private def stepRangeRaw (w : Bool) (i j : O) : Bool :=
  decide (Residual.Bridge.Receiver.BridgeLeaf.turnLimit w < (Residual.Bridge.Receiver.BridgeLeaf.steps i j : ℚ) * arcTurnCap ∧
    (Residual.Bridge.Receiver.BridgeLeaf.steps i j : ℚ) * arcTurnCap < 1 - Residual.Bridge.Receiver.BridgeLeaf.turnLimit w)

private def stepRangeFalseTab : Vector (Vector Bool 16) 16 :=
  Vector.ofFn fun i => Vector.ofFn fun j => stepRangeRaw false i j

private def stepRangeTrueTab : Vector (Vector Bool 16) 16 :=
  Vector.ofFn fun i => Vector.ofFn fun j => stepRangeRaw true i j

private theorem stepRangeFalseTab_get (i j : O) :
    (stepRangeFalseTab.get i).get j = stepRangeRaw false i j := by
  simp only [stepRangeFalseTab, Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem stepRangeTrueTab_get (i j : O) :
    (stepRangeTrueTab.get i).get j = stepRangeRaw true i j := by
  simp only [stepRangeTrueTab, Exact.Certificate.FiniteTable.vector_get_ofFn]

open Fin.NatCast in
private def touchVec (g : Shell → ℕ) : Vector (Vector Bool 16) 10 :=
  Vector.ofFn fun x : Shell =>
    let st := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g x
    let gx := g x
    Vector.ofFn fun i : O =>
      decide (∃ k : Fin 6, k.val ≤ gx + 1 ∧ i + 1 = st + (k.val : O))

private theorem touchVec_get (g : Shell → ℕ) (x : Shell) (i : O) :
    ((touchVec g).get x).get i = decide (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches g x i) := by
  simp only [touchVec, DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches, Exact.Certificate.FiniteTable.vector_get_ofFn]

private def allowFalseFast (tv : Vector (Vector Bool 16) 10) (i j : O) : Bool :=
  (stepRangeFalseTab.get i).get j &&
    (List.finRange 10).any fun x => (tv.get x).get i && (tv.get x).get j

private def allowTrueFast (tv : Vector (Vector Bool 16) 10) (i j : O) : Bool :=
  (stepRangeTrueTab.get i).get j &&
    (List.finRange 10).any fun x =>
      ((tv.get x).get i && (tv.get (x + 1)).get j) ||
      ((tv.get (x + 1)).get i && (tv.get x).get j)

private def presentFast (tv : Vector (Vector Bool 16) 10) (x y : Shell) (i j : O) : Bool :=
  (stepRangeTrueTab.get i).get j &&
    (((tv.get x).get i && (tv.get y).get j) || ((tv.get y).get i && (tv.get x).get j))

private theorem allowFalseFast_eq (g : Shell → ℕ) (i j : O) :
    allowFalseFast (touchVec g) i j = decide (allowed g false i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allowFalseFast, stepRangeFalseTab_get, stepRangeRaw, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and, touchVec_get,
    allowed, linked, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨⟨h1, h2⟩, x, hx, hy⟩
    exact ⟨h1, h2, x, x, hx, hy, rfl⟩
  · rintro ⟨h1, h2, x, y, hx, hy, rfl⟩
    exact ⟨⟨h1, h2⟩, x, hx, hy⟩

private theorem allowTrueFast_eq (g : Shell → ℕ) (i j : O) :
    allowTrueFast (touchVec g) i j = decide (allowed g true i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allowTrueFast, stepRangeTrueTab_get, stepRangeRaw, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
    touchVec_get, allowed, linked, ↓reduceIte]
  constructor
  · rintro ⟨⟨h1, h2⟩, x, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact ⟨h1, h2, x, x + 1, hx, hy, Or.inl rfl⟩
    · exact ⟨h1, h2, x + 1, x, hx, hy, Or.inr rfl⟩
  · rintro ⟨h1, h2, x, y, hx, hy, rfl | rfl⟩
    · exact ⟨⟨h1, h2⟩, x, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨⟨h1, h2⟩, y, Or.inr ⟨hx, hy⟩⟩

private theorem presentFast_eq (g : Shell → ℕ) (x y : Shell) (i j : O) :
    presentFast (touchVec g) x y i j = decide (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present g x y i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [presentFast, stepRangeTrueTab_get, stepRangeRaw, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, touchVec_get, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present]
  tauto

private def edgeTab (tv : Vector (Vector Bool 16) 10) : Vector (Vector (ℚ × Bool) 16) 16 :=
  Vector.ofFn fun i : O => Vector.ofFn fun j : O =>
    let af := allowFalseFast tv i j
    let at_ := allowTrueFast tv i j
    let w := min (if j = i + 1 then arcTurnCap - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2)
      (min (if i = j + 1 then DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i else 2)
        (min (if af then Residual.Bridge.Receiver.BridgeLeaf.turnLimit false - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2)
             (if at_ then Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2)))
    let act := decide (j = i + 1 ∨ i = j + 1) || af || at_
    (w, act)

private def initialWithFast (et : Vector (Vector (ℚ × Bool) 16) 16)
    (tv : Vector (Vector Bool 16) 10) (x y : Shell) (i j : O) : ℚ :=
  let base := ((et.get i).get j).1
  if presentFast tv x y i j then min base (Residual.Bridge.Receiver.BridgeLeaf.turnLimit true - DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j) else base

private def activeEdgeFast (et : Vector (Vector (ℚ × Bool) 16) 16)
    (tv : Vector (Vector Bool 16) 10) (x y : Shell) (i j : O) : Bool :=
  ((et.get i).get j).2 || presentFast tv x y i j

private theorem initialWithFast_eq (g : Shell → ℕ) (x y : Shell) (i j : O) :
    initialWithFast (edgeTab (touchVec g)) (touchVec g) x y i j =
      DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith g x y i j := by
  unfold initialWithFast edgeTab DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith initial
  simp only [Exact.Certificate.FiniteTable.vector_get_ofFn, allowFalseFast_eq, allowTrueFast_eq, presentFast_eq,
    decide_eq_true_eq]

private theorem activeEdgeFast_eq (g : Shell → ℕ) (x y : Shell) (i j : O) :
    activeEdgeFast (edgeTab (touchVec g)) (touchVec g) x y i j =
      activeEdge g x y i j := by
  apply Bool.eq_iff_iff.mpr
  unfold activeEdgeFast edgeTab activeEdge
  simp only [Exact.Certificate.FiniteTable.vector_get_ofFn, allowFalseFast_eq, allowTrueFast_eq, presentFast_eq,
    Bool.or_eq_true, decide_eq_true_eq]
  tauto

private def cycleActiveFast (et : Vector (Vector (ℚ × Bool) 16) 16)
    (tv : Vector (Vector Bool 16) 10) (x y : Shell) (start prev : O) : List O → Bool
  | [] => activeEdgeFast et tv x y prev start
  | j :: js => activeEdgeFast et tv x y prev j && cycleActiveFast et tv x y start j js

private def pathFast (et : Vector (Vector (ℚ × Bool) 16) 16)
    (tv : Vector (Vector Bool 16) 10) (x y : Shell) (start prev : O) : List O → ℚ
  | [] => initialWithFast et tv x y prev start
  | j :: js => initialWithFast et tv x y prev j + pathFast et tv x y start j js

private def activeNegFast (et : Vector (Vector (ℚ × Bool) 16) 16)
    (tv : Vector (Vector Bool 16) 10) (x y : Shell) : List O → Bool
  | [] => false
  | j :: js => cycleActiveFast et tv x y j j js && decide (pathFast et tv x y j j js < 0)

private theorem cycleActiveFast_eq (g : Shell → ℕ) (x y : Shell) (start prev : O) (js : List O) :
    cycleActiveFast (edgeTab (touchVec g)) (touchVec g) x y start prev js =
      cycleActive g x y start prev js := by
  induction js generalizing prev with
  | nil => exact activeEdgeFast_eq g x y prev start
  | cons j js ih => simp only [cycleActiveFast, cycleActive, activeEdgeFast_eq, ih]

private theorem pathFast_eq (g : Shell → ℕ) (x y : Shell) (start prev : O) (js : List O) :
    pathFast (edgeTab (touchVec g)) (touchVec g) x y start prev js =
      path g x y start prev js := by
  induction js generalizing prev with
  | nil => exact initialWithFast_eq g x y prev start
  | cons j js ih => simp only [pathFast, path, initialWithFast_eq, ih]

private theorem activeNegFast_eq (g : Shell → ℕ) (x y : Shell) (ls : List O) :
    activeNegFast (edgeTab (touchVec g)) (touchVec g) x y ls = activeNeg g x y ls := by
  cases ls with
  | nil => rfl
  | cons j js => simp only [activeNegFast, activeNeg, cycleActiveFast_eq, pathFast_eq]

@[no_expose] def checkedRowFast (r : Row) : Bool :=
  let g := (Vector.ofFn (word r)).get
  let tv := touchVec g
  let et := edgeTab tv
  (List.finRange 20).all fun e =>
    let c := witness r e
    let b := piece e
    c == 0 || activeNegFast et tv b.1 b.2 (decode c)

theorem checkedBase_of_rowFast {r : Row} (h : checkedRowFast r = true) (e : Chord) :
    checkedBase r e = true := by
  unfold checkedRowFast at h
  have he := List.all_eq_true.mp h e (List.mem_finRange e)
  dsimp only at he
  rw [activeNegFast_eq] at he
  exact he

theorem checked_of_base (r : Row)
    (hsum : (∑ j : Shell, word r j) = 16) (hcap : ∀ j, word r j ≤ 4)
    (f : Bool) (a : Shell) (e : Chord) (hok : checkedBase r e = true) :
    checked r f a e = true := by
  have hvec : (Vector.ofFn (word r)).get = word r := Exact.Certificate.FiniteTable.vector_get_ofFn (word r)
  unfold checkedBase at hok
  rw [hvec] at hok
  unfold checked
  rcases Bool.or_eq_true_iff.mp hok with hz | hneg
  · exact Bool.or_eq_true_iff.mpr (Or.inl hz)
  · exact Bool.or_eq_true_iff.mpr (Or.inr (negative_raw (word r) hsum hcap f a (piece e).1 (piece e).2 (witness r e) hneg))

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
