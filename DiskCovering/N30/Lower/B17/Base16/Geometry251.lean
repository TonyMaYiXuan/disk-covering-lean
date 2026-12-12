module

public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry027
meta import DiskCovering.N30.Lower.B17.Base16.Geometry027
public import DiskCovering.N30.Lower.B17.Base16.Geometry036
meta import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry045
meta import DiskCovering.N30.Lower.B17.Base16.Geometry045
meta import DiskCovering.N30.Lower.B17.Base16.Geometry230
public import DiskCovering.N30.Lower.B17.Base16.Geometry250
meta import DiskCovering.N30.Lower.B17.Base16.Geometry250
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers (shellMove)
open DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit (ordered)
open DiskCovering.N30.Lower.Classification (StrictModel)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Fin.NatCast

abbrev W := Fin 5685
abbrev U := Fin 220

def keys := DiskCovering.N30.Lower.B17.Base16.B16.TenAngularData.keys.decode.getD #[]
def active := DiskCovering.N30.Lower.B17.Base16.B16.TenAngularData.positive.decode.getD #[]
def bills := DiskCovering.N30.Lower.B17.Base16.B16.TenAngularData.billing.decode.getD #[]
def lands := DiskCovering.N30.Lower.B17.Base16.B16.TenAngularData.land.decode.getD #[]

def index : ℕ→ℕ→ℕ→ℕ→ℕ
  | _,0,_,_=>0
  | target,n+1,lo,hi=>
    let m:=(lo+hi)/2
    let key:=(keys[m]?.getD (-1)).toNat
    if target=key then m else if target<key then index target n lo m else index target n (m+1) hi

def key (a:W):=(keys[a.val]?.getD 0).toNat
def liveKey (a:U):=(active[a.val]?.getD 0).toNat
def seek (l:List ℕ):W:=Fin.ofNat 5685 (index (Nat.ofDigits 4 l.reverse) 15 0 5685)
def digit (xs:List ℕ) (i:I):=xs.getD i.val 0
def word (a:W):=digit (digits 10 (key a))
def live (a:U):=digit (digits 10 (liveKey a))
def adj (l:List ℕ):Prop:=∀i:I,digit l i+digit l (i+1)≤5
instance (l:List ℕ):Decidable (adj l):=by unfold adj;infer_instance

def known (l:List ℕ):=digits 10 (key (seek l))=l
instance (l:List ℕ):Decidable (known l):=by unfold known;infer_instance

@[no_expose] def fanConsistent (k : ℕ) [NeZero k] (w : List ℕ) : Bool :=
  let q := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.close (k := k) 0 w
  (List.finRange 16).all fun i => decide (0 ≤ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.bound q i i)

@[no_expose] def angularOK (l:List ℕ) : Bool :=
  if known l then true else if adj l then
    !(DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allows 10 (0 - 1) l && fanConsistent 10 l)
  else true

set_option maxRecDepth 1000000 in
theorem complete : (Leaf.Chart.domain 10 16).all angularOK=true := by native_decide

theorem invariant : ∀(a:W)(g:I)(b:Bool),known (ordered (word a) g b) := by native_decide

theorem digit_ofFn (v:I→ℕ):digit (List.ofFn v)=v := by
  funext i
  rw [digit,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

def tail (a:W):U:=Fin.ofNat 220 (lands[a.val]?.getD 220).toNat
def bill (a:W):=(bills[a.val]?.getD 0).toNat
def Cert (a:W):Prop:=
  word a=live (tail a) ∨
  match DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.rows[bill a/20]? with
  | none=>False
  | some p=>p.debit=0 ∧ digits 10 p.code=ordered (word a) (Fin.ofNat 10 (bill a/2%10)) (decide (bill a%2=1))

instance (a:W):Decidable (Cert a):=by
  unfold Cert
  cases DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.rows[bill a/20]? <;> infer_instance

theorem remainders : ∀ a:W,Cert a := by native_decide

theorem positive {m:Fin 3205} {v:I→ℕ} (h:DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.Clear m v) (got:∃a:W,v=word a) :
    ∃a:U,v=live a := by
  obtain ⟨a,rfl⟩:=got
  rcases remainders a with yes|bad
  · exact ⟨tail a,yes⟩
  · cases get:DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.rows[bill a/20]? with
    | none=>simp only [get] at bad
    | some p=>
      rw [get] at bad
      exact (h p (List.mem_of_getElem? get) (Or.inr (bad.1 ▸ Nat.zero_le _)) _ _ bad.2).elim

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

private theorem edgeFold_le (i j : ℕ) (es : List Exact.Root.IntegerDifferenceClosure.Edge) (acc : ℤ) :
    Exact.Root.IntegerDifferenceClosure.edgeFold i j es acc ≤ acc := by
  induction es generalizing acc with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [Exact.Root.IntegerDifferenceClosure.edgeFold]
    split
    · exact (ih _).trans (min_le_left _ _)
    · exact ih _

private theorem edgeFold_mem_le (es : List Exact.Root.IntegerDifferenceClosure.Edge)
    (e : Exact.Root.IntegerDifferenceClosure.Edge) (he : e ∈ es) (acc : ℤ) :
    Exact.Root.IntegerDifferenceClosure.edgeFold e.source e.target es acc ≤ e.weight := by
  induction es generalizing acc with
  | nil => cases he
  | cons x xs ih =>
    simp only [Exact.Root.IntegerDifferenceClosure.edgeFold]
    rcases List.mem_cons.mp he with rfl | ht
    · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact (edgeFold_le _ _ _ _).trans (min_le_right _ _)
    · split <;> exact ih ht _

private theorem closeFrom_le {B : ℕ} (top : ℤ) (M : Array (Array ℤ)) (i j : Fin B) :
    Exact.Root.IntegerDifferenceClosure.matrixGet top (Exact.Root.IntegerDifferenceClosure.closeFrom B top M) i j ≤
      Exact.Root.IntegerDifferenceClosure.matrixGet top M i j := by
  unfold Exact.Root.IntegerDifferenceClosure.closeFrom
  suffices h : ∀ (ks : List (Fin B)) (A : Array (Array ℤ)),
      Exact.Root.IntegerDifferenceClosure.matrixGet top (ks.foldl (Exact.Root.IntegerDifferenceClosure.relax top) A) i j ≤
        Exact.Root.IntegerDifferenceClosure.matrixGet top A i j from h _ M
  intro ks
  induction ks with
  | nil => intro A; exact le_rfl
  | cons k ks ih =>
    intro A
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    rw [Exact.Root.IntegerDifferenceClosure.relax, Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
    exact min_le_left _ _

private theorem run_le_edge (top : ℤ) (es : List Exact.Root.IntegerDifferenceClosure.Edge)
    (e : Exact.Root.IntegerDifferenceClosure.Edge) (he : e ∈ es) (hs : e.source < 16) (ht : e.target < 16) :
    Exact.Root.IntegerDifferenceClosure.matrixGet top (Exact.Root.IntegerDifferenceClosure.run (B := 16) top es) ⟨e.source, hs⟩ ⟨e.target, ht⟩ ≤ e.weight := by
  unfold Exact.Root.IntegerDifferenceClosure.run
  refine (closeFrom_le top _ ⟨e.source, hs⟩ ⟨e.target, ht⟩).trans ?_
  rw [Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  exact edgeFold_mem_le es e he _

private theorem wrap_shift : ∀ b u v : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin,
    (if b + v < b then (1 : ℤ) else 0) - (if b + u < b then 1 else 0) + (if v < u then 1 else 0) =
      (if b + v < b + u then 1 else 0) := by decide

private theorem shift_origin_zero {k : ℕ} [NeZero k] (b : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) (w : List ℕ)
    (F : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k := k) b w)
    (hraw : ∀ i j : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin,
      (1000000 : ℝ) * (F.x j - F.x i) ≤
        (Exact.Root.IntegerDifferenceClosure.matrixGet 2000000
          (Exact.Root.IntegerDifferenceClosure.run (B := 16) 2000000
            (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w)) i j : ℝ)) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allows k (0 - 1) w = true ∧
    fanConsistent k w = true := by
  let x' : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin → ℝ :=
    fun j => F.x (b + j) + (if b + j < b then (1 : ℝ) else 0)
  have hres (i : ℤ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (i + b.val) =
      b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue i := by
    apply Fin.ext
    change ((i + b.val) % 16).toNat = (b.val + (i % 16).toNat) % 16
    have hb := b.isLt; omega
  have hdiv (i : ℤ) : ((i + b.val) / 16 : ℤ) =
      i / 16 + (if b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue i < b then 1 else 0) := by
    have hb := b.isLt
    by_cases hlt : b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue i < b
    · rw [ite_eq_left hlt]
      change (b.val + (i % 16).toNat) % 16 < b.val at hlt
      omega
    · rw [ite_eq_right hlt]
      change ¬((b.val + (i % 16).toNat) % 16 < b.val) at hlt
      omega
  have hturn (i : ℤ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt x' i =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F.x (i + b.val) := by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt
    dsimp only [x']
    rw [hres, hdiv]
    by_cases hlt : b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue i < b
    · simp only [hlt, ite_true, Int.cast_add, Int.cast_one]; ring
    · simp only [hlt, ite_false, add_zero]
  let z' : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label k → DiskCovering.Point := fun
    | .pin a => F.z (.pin (b + a))
    | .owner a => F.z (.owner (b + a))
    | .shell i => F.z (.shell i)
    | .outer a => F.z (.outer a)
    | .junction i => F.z (.junction i)
  have hmap_end : ∀ a u, u ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 w a →
      ∃ a' u', u' ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends b w a' ∧ z' a = F.z a' ∧ z' u = F.z u' := by
    intro a u hu
    cases a with
    | pin p =>
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨.pin (b + p), .owner (b + p), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
      · exact ⟨.pin (b + p), .owner ((b + p) + 1), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, by simp [z', add_assoc]⟩
    | owner _ => simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends] at hu
    | shell _ => simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends] at hu
    | outer p =>
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, List.mem_cons, List.not_mem_nil, or_false, zero_add] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨.outer p, .owner (b + p), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
      · exact ⟨.outer p, .owner (b + (p + 1)), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
      · exact ⟨.outer p, .shell (DiskCovering.N30.Lower.B16.Individual.receiver w p.val : Fin k), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
    | junction i =>
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, List.mem_cons, List.not_mem_nil, or_false, zero_add] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨.junction i, .shell i, by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
      · exact ⟨.junction i, .shell (finRotate k i), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
      · exact ⟨.junction i, .owner (b + (DiskCovering.N30.Lower.B16.Individual.prefixSum w (i.val + 1) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)),
          by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl, rfl⟩
  let F' : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k := k) 0 w := {
    z := z'
    x := x'
    gaps := fun i => by
      rw [hturn, hturn, show i + 1 + (b.val : ℤ) = (i + (b.val : ℤ)) + 1 by ring]
      exact F.gaps (i + b.val)
    pins := fun i => by
      dsimp only [z']; rw [← hres, hturn]; exact F.pins (i + b.val)
    rods := fun a u hu => by
      obtain ⟨a', u', hu', ha, hb'⟩ := hmap_end a u hu
      rw [ha, hb']; exact F.rods a' u' hu'
    ties := fun a u hu v hv => by
      cases a with
      | pin p =>
        simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        have hmem : ∀ q, q = .owner p ∨ q = .owner (p + 1) →
            ∃ q', q' ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends b w (.pin (b + p)) ∧ z' q = F.z q' := by
          rintro q (rfl | rfl)
          · exact ⟨.owner (b + p), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
          · exact ⟨.owner ((b + p) + 1), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], by simp [z', add_assoc]⟩
        obtain ⟨u', hu', hzu⟩ := hmem u hu
        obtain ⟨v', hv', hzv⟩ := hmem v hv
        rw [hzu, hzv]; exact F.ties (.pin (b + p)) u' hu' v' hv'
      | owner _ => simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends] at hu
      | shell _ => simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends] at hu
      | outer p =>
        have hmem : ∀ q, q ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 w (.outer p) →
            ∃ q', q' ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends b w (.outer p) ∧ z' q = F.z q' := by
          intro q hq
          simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, List.mem_cons, List.not_mem_nil, or_false, zero_add] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨.owner (b + p), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
          · exact ⟨.owner (b + (p + 1)), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
          · exact ⟨.shell (DiskCovering.N30.Lower.B16.Individual.receiver w p.val : Fin k), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
        obtain ⟨u', hu', hzu⟩ := hmem u hu
        obtain ⟨v', hv', hzv⟩ := hmem v hv
        rw [hzu, hzv]; exact F.ties (.outer p) u' hu' v' hv'
      | junction i =>
        have hmem : ∀ q, q ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 w (.junction i) →
            ∃ q', q' ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends b w (.junction i) ∧ z' q = F.z q' := by
          intro q hq
          simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, List.mem_cons, List.not_mem_nil, or_false, zero_add] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨.shell i, by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
          · exact ⟨.shell (finRotate k i), by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
          · exact ⟨.owner (b + (DiskCovering.N30.Lower.B16.Individual.prefixSum w (i.val + 1) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)),
              by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends], rfl⟩
        obtain ⟨u', hu', hzu⟩ := hmem u hu
        obtain ⟨v', hv', hzv⟩ := hmem v hv
        rw [hzu, hzv]; exact F.ties (.junction i) u' hu' v' hv'
  }
  have hdiff (u v : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) :
      (1000000 : ℝ) * (x' v - x' u) + (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap u v : ℝ) =
      (1000000 : ℝ) * (F.x (b + v) - F.x (b + u)) + (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap (b + u) (b + v) : ℝ) := by
    have hw : ((if b + v < b then (1 : ℤ) else 0) - (if b + u < b then 1 else 0) + (if v < u then 1 else 0) : ℝ) =
        ((if b + v < b + u then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast wrap_shift b u v
    unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap
    dsimp only [x']
    split_ifs at hw ⊢ <;> push_cast at hw ⊢ <;> linarith
  have hlimit_edge (u v : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) (c : ℤ)
      (hmem : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit (b + u) (b + v) c ∈
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w) :
      (1000000 : ℝ) * x' v - (1000000 : ℝ) * x' u ≤ ((c - DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap u v : ℤ) : ℝ) := by
    have h1 := hraw (b + u) (b + v)
    have h2 : (Exact.Root.IntegerDifferenceClosure.matrixGet 2000000
        (Exact.Root.IntegerDifferenceClosure.run (B := 16) 2000000
          (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w)) (b + u) (b + v) : ℝ) ≤
        ((c - DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap (b + u) (b + v) : ℤ) : ℝ) := by
      exact_mod_cast run_le_edge 2000000 _ _ hmem (b + u).isLt (b + v).isLt
    have h3 := hdiff u v
    push_cast at h2 ⊢
    linarith
  have hturn_step : ∀ (m : ℕ) (n : ℤ),
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F'.x (n + m) -
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F'.x n ≤
        (m : ℝ) * (Classification.OwnerWindows.maxTurn : ℝ) := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      have h1 := (F'.gaps (n + m)).2
      have h2 := ih n
      have heq : n + ↑(m + 1) = n + (m : ℤ) + 1 := by push_cast; ring
      rw [heq]; push_cast; linarith
  have hraw0 : ∀ i j : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin,
      (1000000 : ℝ) * (x' j - x' i) ≤
        (Exact.Root.IntegerDifferenceClosure.matrixGet 2000000
          (Exact.Root.IntegerDifferenceClosure.run (B := 16) 2000000
            (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (0 - 1) w)) i j : ℝ) := by
    let angle : ℕ → ℝ := fun n => (1000000 : ℝ) * x' (Fin.ofNat 16 n)
    have hangle (p : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) : angle p.val = (1000000 : ℝ) * x' p := by
      dsimp only [angle]; congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt p.isLt
    have hbox : ∀ i j : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin, angle j.val - angle i.val ≤ ((2000000 : ℤ) : ℝ) := by
      intro i j
      rw [hangle, hangle]
      let m := (j - i).val
      have hm_lt : m < 16 := (j - i).isLt
      have hstep := hturn_step m (i.val : ℤ)
      have hres_i : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (i.val : ℤ) = i := by
        apply Fin.ext; change ((i.val : ℤ) % 16).toNat = i.val; have := i.isLt; omega
      have hsub : (j - i).val = if j.val < i.val then j.val + 16 - i.val else j.val - i.val :=
        (by decide : ∀ u v : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin,
          (v - u).val = if v.val < u.val then v.val + 16 - u.val else v.val - u.val) i j
      have hres_j : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((i.val : ℤ) + (m : ℤ)) = j := by
        apply Fin.ext
        change (((i.val : ℤ) + ((j - i).val : ℤ)) % 16).toNat = j.val
        have hi := i.isLt; have hj := j.isLt
        rw [hsub]; split_ifs <;> omega
      have hdiv_i : ((i.val : ℤ) / 16 : ℤ) = 0 := by have := i.isLt; omega
      have hdiv_j : (((i.val : ℤ) + (m : ℤ)) / 16 : ℤ) = if j < i then 1 else 0 := by
        have hi := i.isLt; have hj := j.isLt
        by_cases hji : j < i
        · rw [ite_eq_left hji]; change j.val < i.val at hji; dsimp only [m]; rw [hsub, ite_eq_left hji]; omega
        · rw [ite_eq_right hji]; change ¬(j.val < i.val) at hji; dsimp only [m]; rw [hsub, ite_eq_right hji]; omega
      unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt at hstep
      rw [hres_i, hres_j, hdiv_i, hdiv_j] at hstep
      have hm_le : (m : ℝ) ≤ 15 := by exact_mod_cast (by omega : m ≤ 15)
      by_cases hji : j < i <;> simp only [hji, ite_true, ite_false, Int.cast_zero, Int.cast_one, add_zero] at hstep <;>
        norm_num [Classification.OwnerWindows.maxTurn] at hstep ⊢ <;> linarith
    have hedges : ∀ e ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (0 - 1) w,
        angle e.target - angle e.source ≤ (e.weight : ℝ) := by
      intro e he
      rcases List.mem_append.mp he with hg | hr
      · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit]
          rw [hangle, hangle]
          have hmem : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit (b + a) (b + (a + 1)) 69967 ∈
              DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w := by
            rw [← add_assoc]
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨b + a, List.mem_finRange _, by simp⟩)
          exact hlimit_edge a (a + 1) 69967 hmem
        · simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.backward]
          rw [hangle, hangle]
          have hmem : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.backward (b + a) ∈
              DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨b + a, List.mem_finRange _, by simp⟩)
          have h1 := hraw (b + a + 1) (b + a)
          have h2 : (Exact.Root.IntegerDifferenceClosure.matrixGet 2000000
              (Exact.Root.IntegerDifferenceClosure.run (B := 16) 2000000
                (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w)) (b + a + 1) (b + a) : ℝ) ≤
              (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap (b + a) (b + a + 1) : ℝ) := by
            exact_mod_cast run_le_edge 2000000 _ _ hmem (b + a + 1).isLt (b + a).isLt
          have h3 := hdiff a (a + 1)
          rw [← add_assoc] at h3
          linarith
      · obtain ⟨i, hi, he'⟩ := List.mem_flatMap.mp hr
        simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows, List.mem_cons, List.not_mem_nil, or_false] at he'
        let a0 : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin :=
          (0 - 1) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w i.val : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)
        have hba : b + a0 = (b - 1) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w i.val : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) := by
          dsimp only [a0]; abel
        rcases he' with rfl | rfl
        · simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit]
          rw [hangle, hangle]
          have hmem : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit (b + a0)
              (b + (a0 + ((1 + w.getD i.val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin))) 226961 ∈
              DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w := by
            rw [show b + (a0 + ((1 + w.getD i.val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)) =
              (b + a0) + ((1 + w.getD i.val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) by abel, hba]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows]⟩)
          exact hlimit_edge a0 _ 226961 hmem
        · simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit]
          rw [hangle, hangle]
          have hmem : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit (b + a0)
              (b + (a0 + ((1 + w.getD i.val 0 + w.getD (finRotate k i).val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin))) 337280 ∈
              DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (b - 1) w := by
            rw [show b + (a0 + ((1 + w.getD i.val 0 + w.getD (finRotate k i).val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)) =
              (b + a0) + ((1 + w.getD i.val 0 + w.getD (finRotate k i).val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) by abel, hba]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows]⟩)
          exact hlimit_edge a0 _ 337280 hmem
    intro i j
    have hs := Exact.Root.IntegerDifferenceClosure.sound (B := 16) 2000000
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := k) (0 - 1) w) angle hbox hedges i j
    rw [hangle, hangle] at hs
    linarith
  refine ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    have z := hraw0 i i
    rw [sub_self, mul_zero] at z
    exact_mod_cast z
  · unfold fanConsistent
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    have init0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.initial_valid F' hraw0
    have p := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.all_from F' init0 i i
    rw [sub_self, mul_zero] at p
    exact_mod_cast p

theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) (s:I) (n:ℕ) :
    ∃a:W,DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n=word a := by
  let : NeZero P.size:=⟨by omega⟩
  let l:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full
  let base:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  let v:=fun i:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (i.cast hk.symm)
  have eq:l=List.ofFn v:=DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.original_digits M P T hk
  have digitsEq:digit l=v:=eq ▸ digit_ofFn v
  have H:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  have len:l.length=10:=by simp only [eq,List.length_ofFn]
  have total:l.sum=16:=by
    rw [eq,List.sum_ofFn]
    let e:=finCongr hk.symm
    exact (e.sum_comp (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)).trans H.word
  have low:∀d∈l,d≤3:=by
    rw [eq]
    intro d mem
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
    exact H.cap _
  have adjacent:adj l:=by
    intro i
    simp only [digitsEq]
    have next:(i+1).cast hk.symm=finRotate P.size (i.cast hk.symm):=by
      apply Fin.ext
      simp [Fin.val_add,hk]
    simpa only [v,next] using (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M P T hb hm.le (i.cast hk.symm)).neighbors
  have shape:l∈Leaf.Chart.domain 10 16:=len ▸ Leaf.Chart.mem_domain l 16 total low
  have valid:=List.all_eq_true.mp complete l shape
  have seen:known l:=by
    by_contra miss
    rw [angularOK,ite_eq_right miss,ite_eq_left adjacent] at valid
    obtain ⟨F, profile⟩ := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
    have hraw_b : ∀ i j : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin,
        (1000000 : ℝ) * (F.x j - F.x i) ≤
          (Exact.Root.IntegerDifferenceClosure.matrixGet 2000000
            (Exact.Root.IntegerDifferenceClosure.run (B := 16) 2000000
              (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := P.size) (base - 1) l)) i j : ℝ) := by
      intro i j
      rw [profile, profile]
      have h := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.matrix_bounds M P T hb hm.le i j
      simpa only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.scaled, mul_sub,
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin, base, l] using h
    obtain ⟨first, second⟩ := shift_origin_zero base l F hraw_b
    have first' : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allows 10 (0 - 1) l = true := by
      simpa only [hk] using first
    have second' : fanConsistent 10 l = true := by
      simpa only [hk] using second
    rw [first', second'] at valid
    cases valid
  let a:=seek l
  have orig:word a=v:=(congrArg digit seen).trans digitsEq
  let b:=decide (n%2=1)
  have moved:ordered (word a) s b=List.ofFn (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n):=by
    unfold ordered
    apply congrArg List.ofFn
    funext j
    rw [orig]
    by_cases rev:n%2=1 <;> simp [v,b,DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word,DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.slot,shellMove,rev]
  let r:=seek (ordered (word a) s b)
  have back:word r=DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n:=
    (congrArg digit ((invariant a s b).trans moved)).trans (digit_ofFn _)
  exact ⟨r,back.symm⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatches
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z)
open DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers (decode)
open DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit (ordered)
noncomputable section

def Clear (k:Fin 3205) (w:I→ℕ):Prop:=∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatchData.rows → p.ring.k=10 →
    (DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.permitted k p.ring.debit ∨ p.ring.debit≤DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger.debit k) →
    ∀(g:I)(b:Bool)(d:Fin 4→Z),digits 10 p.ring.code=ordered w g b →
      p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name g b d) (decode k)=false

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable (k:Fin 3205) (V:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k))

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk V.start V.action):=by
  intro p mem size paid g b chosen word
  have ck:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatchData.accepted.2 p mem
  have bounds:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Bounds p:=DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.budgetBounds ck
  have credit:PhysicalCredit M p.ring.debit:=by
    rcases paid with old|bare
    · exact DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.credit M P T hk k V p.ring.debit old
    · obtain ⟨F,a,ok,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTransfer.credit M P T hk k V
      exact ⟨F,a,ok,bare.trans le⟩
  apply DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.placed M P T hk V hm hb p size g b chosen word
  intro a back R seen deep
  cases test:p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) with
  | false=>rfl
  | true=>exact (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.physical_of_budget M hm.le hb R T.full (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) S A empty p ck
      (size.trans hk.symm) back seen (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.mount_of_matches D R p bounds.faces back deep test) credit).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatches
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles B15.PositiveCells.ShellFan
noncomputable section

def reflection (b : Bool) (i : I) := if b then i.rev else i
def ordered (w : I→ℕ) (g : I) (b : Bool) := List.ofFn (fun j:I=>w (shellMove g b j))
def deepName (swap : Bool) (j : Fin 4) : Z := if decide (j=0) = !swap then 12 else 13
def name (g : I) (b swap : Bool) (j : ℕ) : Z :=
  if h:j<12 then shell (shellMove g b ⟨j,h⟩) else deepName swap (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.deepSlot 12 j)

def Clear (k : Fin 814) (w : I→ℕ) : Prop :=
  ∀ (p : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price),p∈DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows → p.ring.k=12 →
    ∀ (g : I) (b swap : Bool),digits 12 p.ring.code=ordered w g b →
      p.matches (name g b swap) (original k)=false

theorem align : ∀ (g₀ g:I) (b₀ b:Bool),∃ (a : I) (back : Bool),∀ j:I,
    shellMove g₀ b₀ (shellMove g b j)=a+reflection back j := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)

private theorem rotate (a i : I) :
    rotateAt (a.cast hk.symm) (i.cast hk.symm)=(a+i).cast hk.symm := by
  apply Fin.ext
  simp only [rotateAt,finRotate_iterate_val,Fin.val_cast,Fin.val_add,hk]

theorem original_digits :
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full=
      List.ofFn (fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)) := by
  apply List.ext_getElem (by simp [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,hk])
  intro j left _
  have small : j<12:=by simpa [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,hk] using left
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  apply congrArg (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)
  exact Fin.ext (Nat.mod_eq_of_lt (hk.symm ▸ small))

theorem read (hm : M.diagram.m=30) (hb : M.diagram.B=16) (s g a : I) (n : ℕ) (b back : Bool)
    (sync : ∀j:I,slot s n (shellMove g b j)=a+reflection back j) :
    ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) g b=
      (let xs:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full
       if back then xs.reverse else xs) := by
  let f:=fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)
  have rotated : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full=
      List.ofFn (fun j:I=>f (a+j)) := by
    rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb),original_digits M P T hk]
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn,List.length_ofFn,Fin.val_cast]
    apply congrArg (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)
    apply Fin.ext
    simp [Fin.val_add,Nat.add_comm]
  change _=(if back then (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full).reverse else
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full)
  rw [rotated]
  have eq : ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) g b=List.ofFn (fun j:I=>f (a+reflection back j)) := by
    unfold ordered DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word
    apply congrArg List.ofFn
    exact funext (fun j=>congrArg f (sync j))
  rw [eq]
  cases back
  · rfl
  · apply List.ext_getElem (by simp)
    intro j left _
    simp only [ite_true,List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
    apply congrArg (fun i:I=>f (a+i))
    apply Fin.ext
    change 12-(j+1)=12-1-j
    omega

theorem shell_position (S : Spine D Q) (s g a : I) (n : ℕ) (b back : Bool)
    (sync : ∀j:I,slot s n (shellMove g b j)=a+reflection back j) (j : ℕ) (h : j<12) :
    let R:=Individual.CyclicPlacement.patch P (a.cast hk.symm)
    R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 12 back j))=
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n (shell (shellMove g b ⟨j,h⟩))) := by
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  let u:I:=⟨j,h⟩
  have idx : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 12 back j)=(reflection back u).cast hk.symm := by
    apply Fin.ext
    change (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 12 back j)%P.size=(reflection back u).val
    rw [hk]
    cases back
    · exact Nat.mod_eq_of_lt h
    · change (12-1-j)%12=12-(j+1)
      omega
  change P.vertex (rotateAt start (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 12 back j)))=_
  rw [idx,show rotateAt start ((reflection back u).cast hk.symm)=_ from rotate M P hk a (reflection back u),move_shell]
  rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex,dite_eq_left (show (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (slot s n (shellMove g b u))).val<12 from (slot s n (shellMove g b u)).isLt)]
  exact congrArg (fun x:I=>P.vertex (x.cast hk.symm)) (sync u).symm

include T in
/-- Every matching original marked patch is excluded on this very labelled disk
and its own receiver word, including reflected readings and either deep order. -/
theorem placed (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : Spine D Q) (k : Fin 814) (s : I) (n : ℕ)
    (actual : (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)
    (p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price) (size:p.ring.k=12) (g:I) (b swap:Bool)
    (word:digits 12 p.ring.code=ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) g b)
    (restriction:∀(a:Fin P.size)(back:Bool),let R:=Individual.CyclicPlacement.patch P a
       digits p.ring.k p.ring.code=(if back then (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full).reverse else DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full) →
       ∀d:Fin 4→Fin M.diagram.m,p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back d) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)=false) :
    p.matches (name g b swap) (original k)=false := by
  let v:=fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)
  obtain ⟨a,back,aligns⟩:=align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  let d:=fun j:Fin 4=>v (deepName swap j)
  have sync : ∀j:I,slot s n (shellMove g b j)=a+reflection back j := aligns
  have spoken:=word.trans (read M P T hk hm hb s g a n b back sync)
  have bound:=restriction start back (by simpa only [size] using spoken) d
  have labels (j:ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back d j=v (name g b swap j) := by
    rw [size]
    by_cases h:j<12
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label,ite_eq_left h,name,dite_eq_left h]
      exact shell_position M P hk S s g a n b back sync j h
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label,ite_eq_right h,name,dite_eq_right h,d]
  cases ok:p.matches (name g b swap) (original k) with
  | false => rfl
  | true =>
    have bad : p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back d) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)=true := by
      apply List.all_eq_true.mpr
      intro f used
      have h:=of_decide_eq_true (List.all_eq_true.mp ok f used)
      apply decide_eq_true
      rw [←actual]
      have placed:=Finset.mem_image_of_mem (Finset.image v) h
      simpa only [DeepPatch.Triangle.sites,Finset.image_insert,Finset.image_singleton,labels] using placed
    exact (Bool.false_ne_true (bound.symm.trans bad)).elim

include T in
theorem clear (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : Spine D Q) (k : Fin 814) (s : I) (n : ℕ)
    (actual : (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)
    (restriction : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Restrictions M P T.full) : Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  intro p mem size g b swap word
  apply placed M P T hk hm hb S k s n actual p size g b swap word
  intro a back _ matched d
  exact restriction a back p mem (size.trans hk.symm) matched d

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches
end
