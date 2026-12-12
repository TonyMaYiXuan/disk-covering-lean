module

public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry035
meta import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.Geometry044
meta import DiskCovering.N30.Lower.B17.Base16.Geometry044
public import DiskCovering.N30.Lower.B17.Base16.Geometry218
meta import DiskCovering.N30.Lower.B17.Base16.Geometry218
public import DiskCovering.N30.Lower.B17.Base16.Geometry220
meta import DiskCovering.N30.Lower.B17.Base16.Geometry220
public import DiskCovering.N30.Lower.B17.Base16.Geometry230
meta import DiskCovering.N30.Lower.B17.Base16.Geometry230
public import DiskCovering.N30.Lower.B17.Base16.Geometry234
meta import DiskCovering.N30.Lower.B17.Base16.Geometry234
public import DiskCovering.N30.Lower.B17.Base16.Geometry235
meta import DiskCovering.N30.Lower.B17.Base16.Geometry235
public import DiskCovering.N30.Lower.B17.Base16.Geometry247
meta import DiskCovering.N30.Lower.B17.Base16.Geometry247
public import DiskCovering.N30.Lower.B17.Base16.Geometry248
meta import DiskCovering.N30.Lower.B17.Base16.Geometry248
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers (shellMove)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit (ordered)
open DiskCovering.N30.Lower.Classification (StrictModel)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Fin.NatCast

abbrev W := Fin 50864
abbrev U := Fin DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.liveCount

def keys := DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.keys.decode.getD #[]
def active := DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.positive.decode.getD #[]
def bills := DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.billing.decode.getD #[]
def lands := DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.land.decode.getD #[]

def index : ℕ→ℕ→ℕ→ℕ→ℕ
  | _,0,_,_=>0
  | target,n+1,lo,hi=>
    let m:=(lo+hi)/2
    let key:=(keys[m]?.getD (-1)).toNat
    if target=key then m else if target<key then index target n lo m else index target n (m+1) hi

def key (a:W):=(keys[a.val]?.getD 0).toNat
def liveKey (a:U):=(active[a.val]?.getD 0).toNat
def seek (l:List ℕ):W:=Fin.ofNat 50864 (index (Nat.ofDigits 4 l.reverse) 18 0 50864)
def digit (xs:List ℕ) (i:I):=xs.getD i.val 0
def word (a:W):=digit (digits 11 (key a))
def live (a:U):=digit (digits 11 (liveKey a))
def adj (l:List ℕ):Prop:=∀i:I,digit l i+digit l (i+1)≤5
instance (l:List ℕ):Decidable (adj l):=by unfold adj;infer_instance

def known (l:List ℕ):=digits 11 (key (seek l))=l
instance (l:List ℕ):Decidable (known l):=by unfold known;infer_instance

@[no_expose] def fanConsistent (k : ℕ) [NeZero k] (w : List ℕ) : Bool :=
  let q := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.close (k := k) 0 w
  (List.finRange 16).all fun i => decide (0 ≤ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.bound q i i)

@[no_expose] def angularOK (l:List ℕ) : Bool :=
  if known l then true else if adj l then
    !(DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allows 11 (0 - 1) l && fanConsistent 11 l)
  else true

set_option maxRecDepth 1000000 in
theorem complete : (Leaf.Chart.domain 11 16).all angularOK=true := by native_decide

theorem invariant : ∀(a:W)(g:I)(b:Bool),known (ordered (word a) g b) := by native_decide

theorem digit_ofFn (v:I→ℕ):digit (List.ofFn v)=v := by
  funext i
  rw [digit,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

def tail (a:W):U:=Fin.ofNat DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.liveCount (lands[a.val]?.getD DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.liveCount).toNat
def bill (a:W):=(bills[a.val]?.getD 0).toNat
def row (index:ℕ):Option Row:=
  if h:index<6513 then some (entry ⟨index,h⟩) else DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows[index-6513]?

theorem listed {n:ℕ} {p:Row} (h:row n=some p) :
    (∃i:Fin 6513,p=entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.rows := by
  unfold row at h
  split at h
  · exact Or.inl ⟨_,(Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl (List.mem_of_getElem? h))

def Cert (a:W):Prop:=
  word a=live (tail a) ∨
  match row (bill a/22) with
  | none=>False
  | some p=>p.k=11 ∧ p.debit=0 ∧ digits 11 p.code=ordered (word a) (Fin.ofNat 11 (bill a/2%11)) (decide (bill a%2=1))

instance (a:W):Decidable (Cert a):=by
  unfold Cert
  cases row (bill a/22) <;> infer_instance

set_option maxRecDepth 100000 in
theorem remainders : ∀a:W,Cert a := by native_decide

theorem positive {m:Fin 2297} {v:I→ℕ} (h:DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.Joint m v) (got:∃a:W,v=word a) :
    ∃a:U,v=live a := by
  obtain ⟨a,rfl⟩:=got
  rcases remainders a with yes|bad
  · exact ⟨tail a,yes⟩
  · cases get:row (bill a/22) with
    | none=>simp only [get] at bad
    | some p=>
      rw [get] at bad
      obtain ⟨size,free,align⟩:=bad
      exact (h p (listed get) size 0 (Or.inr (Nat.zero_le _)) (by simp [free]) _ _ align).elim

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)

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
    ∃a:W,DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n=word a := by
  let : NeZero P.size:=⟨by omega⟩
  let l:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full
  let base:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  let v:=fun i:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (i.cast hk.symm)
  have eq:l=List.ofFn v:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.original_digits M P T hk
  have digitsEq:digit l=v:=eq ▸ digit_ofFn v
  have H:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  have len:l.length=11:=by simp only [eq,List.length_ofFn]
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
  have shape:l∈Leaf.Chart.domain 11 16:=len ▸ Leaf.Chart.mem_domain l 16 total low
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
    have first' : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allows 11 (0 - 1) l = true := by
      simpa only [hk] using first
    have second' : fanConsistent 11 l = true := by
      simpa only [hk] using second
    rw [first', second'] at valid
    cases valid
  let a:=seek l
  have orig:word a=v:=(congrArg digit seen).trans digitsEq
  let b:=decide ((n/6)%2=1)
  let g : I:=s+⟨(n/12)%11, Nat.mod_lt _ (by decide)⟩
  have moved:ordered (word a) g b=List.ofFn (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n):=by
    unfold ordered
    apply congrArg List.ofFn
    funext j
    rw [orig]
    by_cases rev:(n/6)%2=1 <;> simp [v,b,g,DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word,DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot,shellMove,rev]
  let r:=seek (ordered (word a) g b)
  have back:word r=DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n:=
    (congrArg digit ((invariant a g b).trans moved)).trans (digit_ofFn _)
  exact ⟨r,back.symm⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit (ordered)
open scoped BigOperators Fin.NatCast
noncomputable section

def Clear (k:Fin 2297) (v:I→ℕ):Prop:=∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows → p.ring.k=11 →
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.funded k p.ring.debit → ∀(g:I)(b:Bool)(d:Fin 4→DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.Z),
    digits 11 p.ring.code=ordered v g b → p.matches (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name g b d) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k)=false

def Split (k:Fin 2297) (v:I→ℕ):Prop:=∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows → p.ring.k=11 →
    ∀(vertices:Finset (Fin 14))(d:ℕ),DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.funded k d →
    (∀i∈vertices,∀j∈vertices,i≠j → ∀f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k,i∈f → j∉f) →
    p.ring.debit*p.ring.corePrice≤(∑i∈vertices,siteCredit (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.valence k v i))*p.ring.ownerPrice+d*p.ring.corePrice → ∀(g:I)(b:Bool)(d:Fin 4→DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.Z),
    digits 11 p.ring.code=ordered v g b → p.matches (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name g b d) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k)=false

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 2297) (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Clear m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action) := by
  have credit (d:ℕ) (h:DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.credit M P T hk m V d old
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer.credit M P T hk m V
      exact ⟨F,r,proof,area.trans le⟩
  intro p mem size paid g b chosen word
  have ck:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.accepted.2 p mem
  have bounds:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Bounds p:=DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.budgetBounds ck
  apply DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.placed M P T hk V hm hb p size g b chosen word
  intro a back R seen deep
  cases test:p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) with
  | false=>rfl
  | true=>exact (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.physical_of_budget M hm.le hb R T.full (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) S A empty p ck
      (size.trans hk.symm) back seen (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.mount_of_matches D R p bounds.faces back deep test) (credit p.ring.debit paid)).elim

theorem split (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 2297) (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (owners:DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.valence m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action))) :
    Split m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action) := by
  have credit (d:ℕ) (h:DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.credit M P T hk m V d old
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer.credit M P T hk m V
      exact ⟨F,r,proof,area.trans le⟩
  intro p mem size vertices d paid independent rate g b chosen word
  have ck:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.accepted.2 p mem
  have bounds:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Bounds p:=DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.budgetBounds ck
  apply DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.placed M P T hk V hm hb p size g b chosen word
  intro a back R seen deep
  cases test:p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) with
  | false=>rfl
  | true=>exact (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.physical_split_of_budget M hm.le hb R T.full (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) S A empty p ck
      (size.trans hk.symm) back seen (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.mount_of_matches D R p bounds.faces back deep test) _ d rate (owners vertices independent).2 (credit d paid)).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenBareTransfer
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.LimitDiagram Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Z deep)
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open scoped BigOperators Fin.NatCast Topology
noncomputable section

variable {n:ℕ} {ρ:ℝ} (G E:Diagram n ρ) (eq:shape E=shape G)

def site (z:Fin G.val.m):Fin E.val.m:=Fin.cast E.property.symm (Fin.cast G.property z)

include eq in
theorem copy (f:G.val.Face):∃g:E.val.Face,labels E g=labels G f:=by
  have mem:labels G f∈(shape G).1:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [←eq] at mem
  obtain ⟨g,_,yes⟩:=Finset.mem_image.mp mem
  exact ⟨g,yes⟩

def face (f:G.val.Face):E.val.Face:=Classical.choose (copy G E eq f)

theorem synced (f:G.val.Face):labels E (face G E eq f)=labels G f:=Classical.choose_spec (copy G E eq f)

theorem hit (f:G.val.Face) (z:Fin G.val.m):site G E z∈(face G E eq f).val ↔ z∈f.val:=by
  rw [←B15.PositiveCells.StarSamples.at_vertex E,←B15.PositiveCells.StarSamples.at_vertex G,synced]
  simp only [site,Fin.cast_cast]

include eq in
theorem freeze (k:K) (H:DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill.Frame G.val k):∃A:DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill.Frame E.val k,
    ∀i:Face,labels E (A.F i)=labels G (H.F i):=by
  let w:=fun z:Z=>site G E (H.v z)
  let f:=fun i:Face=>face G E eq (H.F i)
  have inject:Function.Injective f:=by
    intro i j same
    have e:=congrArg (labels E) same
    simp only [f,synced] at e
    exact H.F.injective (B15.PositiveCells.StarSamples.injective G e)
  have onto:Function.Surjective (site G E):=by
    intro x;exact ⟨site E G x,Fin.ext rfl⟩
  have tags (i:Face):(f i).val=(tri k i).image w:=by
    ext x
    obtain ⟨z,rfl⟩:=onto x
    rw [show site G E z∈(f i).val ↔ z∈(H.F i).val from hit G E eq _ _,H.tags]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u,iu,e⟩=>⟨u,iu,congrArg (site G E) e⟩,fun ⟨u,iu,e⟩=>⟨u,iu,Fin.ext (by simpa [w,site] using congrArg Fin.val e)⟩⟩
  have free (j:Fin 4):w (deep j)∉unitBoundaryCells E.val.center:=by
    let x:=Fin.cast G.property (H.v (deep j))
    intro member
    have e:Fin.cast E.property.symm x∈unitBoundaryCells E.val.center:=member
    obtain ⟨i,b,own⟩:=(B15.PositiveCells.StarSamples.owner_code E x).mpr e
    rw [eq] at own
    exact H.interior j (by simpa [x] using (B15.PositiveCells.StarSamples.owner_code G x).mp ⟨i,b,own⟩)
  have stars (j:Fin 4):(inc k j).image f=DiskCovering.N30.Lower.B16.StarFaceGeometry.star E.val.center (w (deep j)):=by
    ext v
    obtain ⟨g,tagsG⟩:=copy E G eq.symm v
    have rebind:face G E eq g=v:=B15.PositiveCells.StarSamples.injective E ((synced G E eq g).trans tagsG)
    rw [←rebind,DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    change _ ↔ site G E (H.v (deep j))∈(face G E eq g).val
    rw [hit,←DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star,←H.links]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,e⟩
      have v':=congrArg (labels E) e
      simp only [f,synced] at v'
      exact ⟨a,ha,B15.PositiveCells.StarSamples.injective G v'⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,congrArg (face G E eq) e⟩
  exact ⟨⟨w,⟨f,inject⟩,tags,free,stars⟩,fun i=>synced G E eq (H.F i)⟩

variable {α:ℝ} (M:StrictModel α)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable (k:K) (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k))

include T S in
theorem physical (live:0<debit k):∃A:DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill.Frame D k,
    Finset.univ.image A.F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
  have report:=verified k live
  have ids:(Finset.univ.image (tri k)).image (Finset.image S.point)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=by rw [report.1,S.originalFaces]
  have present (i:Face):(tri k i).image S.point∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=
    ids ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let F:=fun i:Face=>(⟨(tri k i).image S.point,(Finset.mem_filter.mp (present i)).1⟩:M.diagram.Face)
  have all:Finset.univ.image F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
    ext g
    rw [←T.full]
    have on : g∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root) ↔ g.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=by
      simp [DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets,g.prop]
    rw [on,←ids,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,e⟩=>⟨i,congrArg Subtype.val e⟩,fun ⟨i,e⟩=>⟨i,Subtype.ext e⟩⟩
  have count:(Finset.univ.image F).card=(Finset.univ:Finset Face).card:=by
    have sz:=T.marked.shape.faces
    rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
    rw [all,←T.full]
    have cnt:=T.marked.shape.partition
    have cut:=T.partition
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  have fi:Function.Injective F:=fun i j h=>Finset.card_image_iff.mp count (Finset.mem_univ i) (Finset.mem_univ j) h
  have stars (j:Fin 4):(inc k j).image F=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (S.point (deep j)):=by
    ext g
    rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    have h (i:Face):S.point (deep j)∈(F i).val ↔ deep j∈tri k i:=by
      change S.point (deep j)∈(tri k i).image S.point ↔ _
      rw [Finset.mem_image]
      exact ⟨fun ⟨u,hu,e⟩=>S.point.injective e ▸ hu,fun h=>⟨_,h,rfl⟩⟩
    constructor
    · intro member
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp member
      exact (h i).mpr (Finset.mem_filter.mp hi).2
    · intro member
      have inner:=at_deep D (S.inside j) member
      have belongs:g∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(core_iff D g).mp inner⟩
      obtain ⟨i,_,e⟩:=Finset.mem_image.mp (all.symm ▸ belongs)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h i).mp (e.symm ▸ member)⟩,e⟩
  exact ⟨⟨S.point,⟨F,fi⟩,fun _=>rfl,fun j=>mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside j)).1,stars⟩,all⟩

include T S in
/-- The full normalized area estimate holds on every diagram of the same
frozen trace, so its currency is the squared minimum radius in the limit. -/
theorem credit : PhysicalCredit M (debit k) := by
  by_cases live:0<debit k
  · obtain ⟨G,all⟩:=physical M P T hk k S live
    have seed:∃H:DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill.Frame (original M).val k,Finset.univ.image H.F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (original M).val.center (interiorSites (original M).val.center):=by
      rw [M.trace_initial];exact ⟨G,all⟩
    obtain ⟨H,core⟩:=seed
    let tag:=fun i:Face=>labels (original M) (H.F i)
    have sample (t:ℕ):(∑i:Face,B15.PositiveCells.StarSamples.value (points (M.trace t)) (tag i))≤
        (16*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000)*(M.trace t).val.rho^2:=by
      obtain ⟨B,bind⟩:=freeze (original M) (M.trace t) (M.frozen t) k H
      have atFace (i:Face):B15.PositiveCells.StarSamples.value (points (M.trace t)) (tag i)=
          DiskCovering.N30.Lower.B16.StarFaceGeometry.area (B.F i) (M.trace t).val.rho*(M.trace t).val.rho^2:=by
        rw [show tag i=labels (M.trace t) (B.F i) from (bind i).symm]
        exact B15.PositiveCells.StarSamples.sample_value _ _
      simp_rw [atFace];rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill.budget _ k B live) (sq_nonneg _)
    have cont:Continuous (fun p:Slot M.count→Point=>∑i:Face,B15.PositiveCells.StarSamples.value p (tag i)):=by
      fun_prop [B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
    have cap:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
      (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) sample
    have same (i:Face):B15.PositiveCells.StarSamples.value M.positions (tag i)=B15.PositiveCells.OriginalRows.originalArea M (H.F i):=by
      simp only [tag,B15.PositiveCells.StarSamples.value,labels,B15.PositiveCells.OriginalRows.originalArea,originalCenter,←M.trace_sites]
    change (∑i:Face,B15.PositiveCells.StarSamples.value M.positions (tag i))≤
      (16*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000)*(optimalRadius M.count)^2 at cap
    simp_rw [same] at cap
    apply Exists.intro _;apply Exists.intro (debit k)
    refine ⟨Payment.central _ ?_,le_rfl⟩
    rw [coreDeficit,←core,Finset.sum_image H.F.injective.injOn,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [cap]
  · have zero:debit k=0:=by omega
    rw [zero];exact credit_zero M

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenBareTransfer
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenCandidate
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Candidate.Angles Candidate.Angles.DataShards DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows DiskCovering.N30.Lower.B16.Individual Individual.OriginalPlacement
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I J)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers (shellMove decode)
open scoped Classical

def number : DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Label→Fin 30 := Sum.elim shellSlot (Fin.natAdd 26)
def relabel (g:I) (back:Bool) (q:ℕ) : Z→Fin 30 :=
  number ∘ DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.move (if back then g else -g) (if back then 1 else 0) (DiskCovering.N30.Lower.B17.Base16.B16.TenIndex.permutation q)
def bankFaces (k:Fin 3205) (g:I) (b:Bool) (q:ℕ) := (decode k).image (Finset.image (relabel g b q))

private theorem inj (g:I) (b:Bool) (q:ℕ) : Function.Injective (relabel g b q) :=
  (by decide : Function.Injective number).comp (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.move_injective _ _ _ (DiskCovering.N30.Lower.B17.Base16.B16.TenIndex.perm_injective q))
private theorem internal (g:I) (b:Bool) (q:ℕ) (j:Z) : 16≤(relabel g b q j).val :=
  (by decide : ∀j:DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Label,16≤(number j).val) _
private theorem shellSlot_eq (g:I) (b:Bool) (q:ℕ) (j:I) :
    relabel g b q (shell (shellMove g b j))=shellSlot j := by
  have turn:∀(s:I)(r:Bool)(i:I),
      DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.slot (if r then s else -s) (if r then 1 else 0) (shellMove s r i)=i:=by decide
  simp only [relabel,Function.comp_apply,DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.shell_move,turn,number,Sum.elim_inl]

def Clear (k:Fin 3205) (w:I→ℕ) : Prop := ∀(g:I)(b:Bool)(q:Fin 24),
    (DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.ordered w g b,bankFaces k g b q.val)∉sourceKeys

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable (k:Fin 3205) (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k))

private theorem inner (j:Z) : S.point j∈interiorSites M.diagram.center := by
  have all:∀j:Z,(∃i:I,j=DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.shell i) ∨ ∃d:J,j=deep d:=by decide
  rcases all j with ⟨i,rfl⟩|⟨d,rfl⟩
  · rw [S.rim_order];exact (Finset.mem_filter.mp (Separator.SmallSide.site_mem M P hk _)).1
  · exact (Finset.mem_sdiff.mp (S.inside d)).1

theorem labels (hm:M.diagram.m=30) (hb:M.diagram.B=16) (R:Data M.diagram.center Q) (back:Bool) (g:I) (b:Bool) (q:Fin 24) :
    ∃ E:Fin 30 ≃ Fin M.diagram.m,
      (∀j:Fin 16,E (boundarySite j)=M.diagram.boundary.owner (ix M R ((if back then -j else j):Fin 16).val)) ∧
      ∀z:Z,E (relabel g b q.val z)=S.point z := by
  let own:=fun (j:Fin 16)=>M.diagram.boundary.owner (ix M R ((if back then -j else j):Fin 16).val)
  let raw:Fin 16⊕Z→Fin 30:=Sum.elim boundarySite (relabel g b q.val)
  let trueSite:Fin 16⊕Z→Fin M.diagram.m:=Sum.elim own S.point
  have low (j:Fin 16) (z:Z) : boundarySite j≠relabel g b q.val z:=by
    intro eq
    have v:=congrArg Fin.val eq
    change j.val=(relabel g b q.val z).val at v
    have:=internal g b q.val z;have:=j.isLt;omega
  have ri:Function.Injective raw:=by
    rintro (i|z) (j|u) e
    · exact congrArg Sum.inl (Fin.ext (congrArg (@Fin.val 30) e))
    · exact (low i u e).elim
    · exact (low j z e.symm).elim
    · exact congrArg Sum.inr (inj g b q.val e)
  have op:Function.Injective own:=by
    intro i j eq
    have e:=M.diagram.owner_injective eq
    change ix M R ((if back then -i else i):Fin 16).val=ix M R ((if back then -j else j):Fin 16).val at e
    rw [turn M hb R,turn M hb R] at e
    have v:=add_left_cancel ((finCongr hb.symm).injective e)
    cases back
    · exact v
    · exact neg_injective v
  have apart (i:Fin 16) (j:Z) : own i≠S.point j:=fun eq=>
    mem_interiorSites.mp (inner M P hk k S j) (eq ▸ M.diagram.boundary.owner_boundary _)
  have ti:Function.Injective trueSite:=by
    rintro (i|z) (j|u) e
    · exact congrArg Sum.inl (op e)
    · exact (apart i u e).elim
    · exact (apart j z e.symm).elim
    · exact congrArg Sum.inr (S.point.injective e)
  let u:=finCongr hm.symm
  obtain ⟨t,ht⟩:=Equiv.Perm.exists_extending_pair (u ∘ raw) trueSite (u.injective.comp ri) ti
  exact ⟨u.trans t,fun j=>ht (.inl j),fun z=>ht (.inr z)⟩

include T in
/-- Every candidate comparison uses the same four original deep points,
both directions of the actual ten-shell circle and all sixteen true owners. -/
theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) : Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk S.start S.action) := by
  intro g b q
  obtain ⟨a,back,sync⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.align S.start g S.action b
  let R:=Individual.CyclicPlacement.patch P (a.cast hk.symm)
  obtain ⟨E,owner,core⟩:=labels M P hk k S hm hb R back g b q
  have shellNames (i:I) :
      E (shellSlot i)=R.vertex ((DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.reflection back i).cast hk.symm) := by
    rw [←shellSlot_eq g b q.val i,core]
    have z:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.shell_position M P hk S g a b back sync i.val i.isLt
    change R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 10 back i.val))=S.point (shell (shellMove g b i)) at z
    rw [←z]
    apply congrArg R.vertex
    apply Fin.ext
    change (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 10 back i.val)%P.size=(DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.reflection back i).val
    rw [hk]
    cases back
    · simp [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot,DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.reflection,Nat.mod_eq_of_lt i.isLt]
    · simp [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot,DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.reflection,Fin.val_rev]; omega
  have names : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).image (Finset.image E.symm)=bankFaces k g b q.val := by
    rw [←S.originalFaces,Finset.image_image]
    apply Finset.image_congr
    intro f _
    rw [Function.comp_apply,Finset.image_image]
    apply Finset.image_congr
    intro j _
    exact E.symm_apply_eq.mpr (core j).symm
  have talk:=DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.read M P T hk hm hb S.start g a S.action b back sync
  change _=(if back then (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full).reverse else DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full) at talk
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  have B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M R T.full hb hm.le (show Classification.B17Profile.Outer.SeventeenProfile.ears D≤1 by omega)
  cases back
  · let F:Frame M R hk:=⟨E,owner,shellNames⟩
    have no:=DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows.physical_key_excluded M R T.full hb hk B zero F
    change (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full,(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).image (Finset.image E.symm))∉sourceKeys at no
    change DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.ordered _ g b=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full at talk
    simpa only [names,←talk] using no
  · have sh (i:I) : E (shellSlot i)=R.vertex ((reflectIndex i).cast hk.symm) := by
      have eq:(i.rev:I)=reflectIndex i:=(by decide : ∀i:I,i.rev=reflectIndex i) i
      simpa only [DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.reflection,ite_true,eq] using shellNames i
    let F:BackwardFrame M R hk:=⟨E,owner,sh⟩
    have no:=DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows.backward_key_excluded M R T.full hb hk B zero F
    change ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full).reverse,(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).image (Finset.image E.symm))∉sourceKeys at no
    change DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.ordered _ g b=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full).reverse at talk
    simpa only [names,←talk] using no

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenCandidate
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
open scoped BigOperators Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S)

def vertex (v : Z) : Fin M.diagram.m :=
  if h : v.val<12 then site M P hk ⟨v.val,h⟩ else if v=12 then S.x else S.y

private theorem at_shell (j : I) : vertex M P hk S (shell j)=site M P hk j :=
  dite_eq_left j.isLt

private theorem left : vertex M P hk S 12=S.x := by simp [vertex]
private theorem right : vertex M P hk S 13=S.y := by simp [vertex]

private theorem lifted (A X : Finset I) (b : Band→Bool)
    (ports : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes X).image (site M P hk)={S.z,S.w}) :
    (raw A X b).image (Finset.image (vertex M P hk S))=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.table M P hk S A X b := by
  let v:=vertex M P hk S
  let pair:=fun p=>({S.x,S.y,p}:Finset (Fin M.diagram.m))
  let t:=Finset.image v
  have dds : ((DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes X).image (fun i=>({12,13,shell i}:Finset Z))).image t=
      {({S.x,S.y,S.z}:Finset _),({S.x,S.y,S.w}:Finset _)} := by
    rw [Finset.image_image, show t ∘ (fun i => ({12, 13, shell i} : Finset Z)) =
      pair ∘ site M P hk by funext i; rw [Function.comp_apply, Function.comp_apply]; dsimp only [t, v, pair]; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, left, right, at_shell], ← Finset.image_image, ports,
      Finset.image_insert, Finset.image_singleton]
  have dss : ((bands A).image (fun s=>({shell s.1,shell (s.1+s.2),if s.1∈X then 12 else 13}:Finset Z))).image t=
      (bands A).image (DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.dss M P hk S X) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro s _
    by_cases c : s.1∈X <;> simp [Function.comp_apply,t,v,DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.dss,c,left,right,at_shell]
  let E:=(bands A).biUnion (fun s=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.ears s (b s))
  have sss : (E.image (Finset.image shell)).image t=E.image (Finset.image (site M P hk)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro u _
    simp only [Function.comp_apply,t,Finset.image_image]
    apply Finset.image_congr
    intro z _;exact at_shell M P hk S z
  change (raw A X b).image t=_
  rw [raw,Finset.image_union,Finset.image_union,dds,dss,sss]; rfl

include T in
private theorem steady (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∀ b∈bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S),∀ t : I, owns b t=true →
      (t∈red M P hk S C ↔ b.1∈red M P hk S C) := by
  let role:=band M P hk S C
  have all:=all_bands M P hk S C
  have cover:=(census M P T hk S C hm hb).2.1
  intro b hb' t owned
  obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp (all.symm ▸ hb')
  rw [show (band M P hk S C f).1=(C.row f).start from rfl,
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.start_color M P T hk S C hm hb f]
  constructor
  · intro h
    obtain ⟨g,deep,own⟩:=(Finset.mem_filter.mp h).2
    have e:=Finset.card_le_one.mp (cover t).le (role g) (Finset.mem_filter.mpr ⟨member M P hk S C g,own⟩)
      (role f) (Finset.mem_filter.mpr ⟨member M P hk S C f,owned⟩)
    exact (bi M P hk S C e) ▸ deep
  · intro d
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,d,owned⟩

include T in
private theorem rooted (hm : M.diagram.m=30) (hb : M.diagram.B=16) (proper : red M P hk S C≠Finset.univ) :
    let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
    let X:=red M P hk S C
    ∃(start l:I) (bit:Bool),X=sample start l ∧
      (raw A (sample start l) (fun _=>bit)).image (Finset.image (vertex M P hk S))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
  let X:=red M P hk S C
  let B:=bands A
  have q:=(census M P T hk S C hm hb).2.2.2
  obtain ⟨flip,orig,cyclic⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.physical_table M P T hk S C hm hb
  have port:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts.ports M P T hk S C hm hb
  have rawOrig : (raw A X flip).image (Finset.image (vertex M P hk S))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q :=
    (lifted M P hk S A X flip port).trans orig.symm
  let bit:=decide (∃s∈B,s.2.val=3 ∧ flip s=true)
  have per (s : Band) (hs : s∈B) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.ears s (flip s)=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.ears s bit := by
    by_cases full : s.2=3
    · have matchBit : bit=flip s := by
        cases e:flip s
        · apply decide_eq_false
          rintro ⟨t,ht,k,on⟩
          have eq:=Finset.card_le_one.mp q s (Finset.mem_filter.mpr ⟨hs,congrArg Fin.val full⟩)
            t (Finset.mem_filter.mpr ⟨ht,k⟩)
          rw [←eq,e] at on
          contradiction
        · exact decide_eq_true ⟨s,hs,congrArg Fin.val full,e⟩
      rw [matchBit]
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.ears,ite_eq_right full]
  have uniform : raw A X flip=raw A X (fun _=>bit) := by
    have e:=Finset.biUnion_congr rfl per
    unfold raw
    rw [e]
  obtain ⟨start,begins⟩:=cyclic
  have xl : X.card<12 := by
    by_contra! big
    exact proper (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa only [Finset.card_univ,Fintype.card_fin] using big))
  let l : I:=⟨X.card,xl⟩
  have cut : X=sample start l := by
    ext i
    have h:=begins (i-start)
    rw [show start+(i-start)=i by abel] at h
    simpa only [sample,Finset.mem_filter,Finset.mem_univ,true_and,l] using h
  exact ⟨start,l,bit,cut,by rw [←cut,←uniform,rawOrig]⟩

/-- The exact remaining degree and cap restrictions of the 814-row source. -/
def Profile : Prop :=
  1≤(shellTriangles D).card ∧
    5≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x ∧ 5≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y ∧
    ((shellTriangles D).card=1 → 6≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x ∧ 6≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y)

include T C in
/-- Under the documented cap-count and degree restrictions, transport all
fourteen original faces in one common raw shell frame to a genuine source
index. This keeps the selected rotation, reflection and deep exchange. -/
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : Profile M S) :
    ∃ (id : Fin 814) (start : I) (placement : ℕ),
      (original id).image (Finset.image (fun j=>vertex M P hk S (move start placement j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
  let X:=red M P hk S C
  let B:=bands A
  have hit:=all_bands M P hk S C
  have onto : B.image Prod.fst=A := by
    rw [show B=Finset.univ.image (band M P hk S C) from hit.symm,Finset.image_image]
    exact C.starts
  have ac : A.card=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S).card := by
    rw [show A=Finset.univ.image (fun f=>(C.row f).start) from C.starts.symm,
      Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe]
  have debit:=C.count
  have num : 12-A.card=(shellTriangles D).card := by omega
  have caps:=DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.at_most_six M P T hk hm hb
  have q:= (census M P T hk S C hm hb).2.2.2
  obtain ⟨dx,dy⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts.degrees M P T hk S C hm hb
  have dx' : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=(B.filter (fun s=>s.1∈X)).card+2 := dx
  have dy' : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=(B.filter (fun s=>s.1∉X)).card+2 := dy
  obtain ⟨pos,x5,y5,one⟩:=H
  have base : baseOK A B := ⟨num.symm ▸ pos,num.symm ▸ caps,onto,q⟩
  have chooseX : X.Nonempty := by
    obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0<(B.filter (fun s=>s.1∈X)).card by omega)
    exact ⟨s.1,(Finset.mem_filter.mp hs).2⟩
  have proper : X≠Finset.univ := by
    obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0<(B.filter (fun s=>s.1∉X)).card by omega)
    exact fun e=>(Finset.mem_filter.mp hs).2 (e.symm ▸ Finset.mem_univ _)
  have phase : colorsOK A X B := by
    refine ⟨chooseX,proper,steady M P T hk S C hm hb,?_⟩
    by_cases h : 12-A.card=1
    · have h' := one (num.symm.trans h)
      simp only [ite_eq_left h];omega
    · simp only [ite_eq_right h];omega
  obtain ⟨start,l,bit,cut,originalRaw⟩:=rooted M P T hk S C hm hb proper
  have exactPhase : colorsOK A (sample start l) B := cut ▸ phase
  obtain ⟨id,e⟩:=«matches» A start l bit base exactPhase
  refine ⟨id,start,code A start l bit-1,?_⟩
  have moved:=congrArg (Finset.image (Finset.image (vertex M P hk S))) e
  rw [originalRaw,Finset.image_image] at moved
  refine Eq.trans ?_ moved
  apply Finset.image_congr
  intro s _
  simp only [Function.comp_apply,Finset.image_image]; rfl

/-- Only a four-star on the original graph, with at least four actual
shell triangles, can prevent its transport into the fourteen-face catalogue. -/
def Exception : Prop := 4≤(shellTriangles D).card ∧
  (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=4 ∨ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=4)

include T hk in
theorem profile_or_exception (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    Profile M S ∨ Exception M S := by
  have xd : S.x∈deepSites M.diagram.center := by rw [S.deep];simp
  have yd : S.y∈deepSites M.diagram.center := by rw [S.deep];simp
  have xhi:=DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.degree_le_nine D hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius) xd
  have yhi:=DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.degree_le_nine D hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius) yd
  have xlo : 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    M.diagram.normalizedCover M.diagram.prepared.private_points S.x (mem_interiorSites.mp (Finset.mem_sdiff.mp xd).1)
  have ylo : 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    M.diagram.normalizedCover M.diagram.prepared.private_points S.y (mem_interiorSites.mp (Finset.mem_sdiff.mp yd).1)
  have sum:=H.edge.degree_sum
  by_cases bare : (shellTriangles D).card=0
  · obtain ⟨B⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.chart M P T hk hm hb S H bare
    have degree:=B.leftDegree
    exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareMount.excludes M P T hk S B hm hb (by omega)).elim
  · have left : ¬(DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=4 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=9) :=
      fun h=>DiskCovering.N30.Lower.B17.Base16.B16.FourNineLedger.excludes M P T hm hb hk S.xy xd yd h.1 h.2 H.edge.commonFaces
    have right : ¬(DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=4 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=9) :=
      fun h=>DiskCovering.N30.Lower.B17.Base16.B16.FourNineLedger.excludes M P T hm hb hk S.xy.symm yd xd h.1 h.2
        (by rw [Finset.inter_comm];exact H.edge.commonFaces)
    unfold Profile Exception
    omega

include T C in
private theorem four_exclusion (hm : M.diagram.m=30) (hb : M.diagram.B=16) (exception : Exception M S) : False := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
  let X:=red M P hk S C
  let B:=bands A
  have onto : B.image Prod.fst=A := by
    rw [show B=Finset.univ.image (band M P hk S C) from (all_bands M P hk S C).symm,Finset.image_image]
    exact C.starts
  have ac : A.card=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S).card := by
    rw [show A=Finset.univ.image (fun f=>(C.row f).start) from C.starts.symm,
      Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe]
  have debit:=C.count
  have num : 12-A.card=(shellTriangles D).card := by omega
  have caps:=DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.at_most_six M P T hk hm hb
  obtain ⟨dx,dy⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts.degrees M P T hk S C hm hb
  have dx' : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=(B.filter (fun b=>b.1∈X)).card+2 := dx
  have dy' : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=(B.filter (fun b=>b.1∉X)).card+2 := dy
  have part : (B.filter (fun b=>b.1∈X)).card+(B.filter (fun b=>b.1∉X)).card=B.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _ ∈ B, 1
    · exact Finset.sum_congr rfl (fun b _ => by by_cases h : b.1 ∈ X <;> simp [h])
    · simp
  have bc : B.card=A.card := by
    rw [show B=Finset.univ.image (band M P hk S C) from (all_bands M P hk S C).symm,
      Finset.card_image_of_injective _ (bi M P hk S C),Finset.card_univ,Fintype.card_coe]
    exact ac.symm
  have yd : S.y∈deepSites M.diagram.center := by rw [S.deep];simp
  have ylo : 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    M.diagram.normalizedCover M.diagram.prepared.private_points S.y (mem_interiorSites.mp (Finset.mem_sdiff.mp yd).1)
  have proper : X≠Finset.univ := by
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(B.filter (fun b=>b.1∉X)).card by omega)
    exact fun e=>(Finset.mem_filter.mp hz).2 (e.symm ▸ Finset.mem_univ _)
  obtain ⟨start,l,bit,cut,actual⟩:=rooted M P T hk S C hm hb proper
  obtain ⟨exc,other⟩:=exception
  have bounds:=(census M P T hk S C hm hb).2.2.2
  have ok : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.fourOK A (sample start l) B := by
    rw [←cut]
    refine ⟨by omega,by omega,onto,bounds,steady M P T hk S C hm hb,?_⟩
    rcases other with h4 | h4
    · left
      exact (congrArg Finset.card (Finset.ext fun a => Finset.mem_filter.trans Finset.mem_filter.symm)).trans
        (show (B.filter (fun b => b.1 ∈ X)).card = 2 by omega)
    · right
      exact (congrArg Finset.card (Finset.ext fun a => Finset.mem_filter.trans Finset.mem_filter.symm)).trans
        (show (B.filter (fun b => b.1 ∉ X)).card = 2 by omega)
  obtain ⟨m,chart⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.chart A start l bit ok
  let d:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.origin A start l
  let swap:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.flips A start l
  have bind (u : I) (b : Bool) (j : Z) :
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount.points M P hk S u b (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.embed (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.shifted (-u) b j))=vertex M P hk S j := by
    fin_cases u <;> cases b <;> fin_cases j <;> rfl
  apply DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount.excludes M P T hk S hm hb d swap m
  rw [chart,Finset.image_image,←actual]
  apply Finset.image_congr
  intro f _
  simp only [Function.comp_apply,Finset.image_image]
  apply Finset.image_congr
  intro j _;exact bind d swap j

include T C in
private theorem nine_exclusion (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) (pf : Profile M S)
    (high : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=9 ∨ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=9) : False := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
  let X:=red M P hk S C
  let B:=bands A
  have onto : B.image Prod.fst=A := by
    rw [show B=Finset.univ.image (band M P hk S C) from (all_bands M P hk S C).symm,Finset.image_image]
    exact C.starts
  have ac : A.card=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S).card := by
    rw [show A=Finset.univ.image (fun f=>(C.row f).start) from C.starts.symm,
      Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe]
  have debit:=C.count
  have num : 12-A.card=(shellTriangles D).card := by omega
  have degreeSum:=H.edge.degree_sum
  obtain ⟨dx,dy⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts.degrees M P T hk S C hm hb
  have dx' : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=(B.filter (fun b=>b.1∈X)).card+2 := dx
  have dy' : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=(B.filter (fun b=>b.1∉X)).card+2 := dy
  have part : (B.filter (fun b=>b.1∈X)).card+(B.filter (fun b=>b.1∉X)).card=B.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _ ∈ B, 1
    · exact Finset.sum_congr rfl (fun b _ => by by_cases h : b.1 ∈ X <;> simp [h])
    · simp
  have bc : B.card=A.card := by
    rw [show B=Finset.univ.image (band M P hk S C) from (all_bands M P hk S C).symm,
      Finset.card_image_of_injective _ (bi M P hk S C),Finset.card_univ,Fintype.card_coe]
    exact ac.symm
  have yd : S.y∈deepSites M.diagram.center := by rw [S.deep];simp
  have ylo : 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    M.diagram.normalizedCover M.diagram.prepared.private_points S.y (mem_interiorSites.mp (Finset.mem_sdiff.mp yd).1)
  have proper : X≠Finset.univ := by
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(B.filter (fun b=>b.1∉X)).card by omega)
    exact fun e=>(Finset.mem_filter.mp hz).2 (e.symm ▸ Finset.mem_univ _)
  obtain ⟨start,l,bit,cut,actual⟩:=rooted M P T hk S C hm hb proper
  obtain ⟨positive,xlo,ylo',_⟩:=pf
  have bounds:=(census M P T hk S C hm hb).2.2.2
  have ok : DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.nineOK A (sample start l) B := by
    rw [←cut]
    refine ⟨by omega,by omega,onto,bounds,steady M P T hk S C hm hb,?_⟩
    rcases high with h9 | h9
    · left
      exact (congrArg Finset.card (Finset.ext fun a => Finset.mem_filter.trans Finset.mem_filter.symm)).trans
        (show (B.filter (fun b => b.1 ∈ X)).card = 7 by omega)
    · right
      exact (congrArg Finset.card (Finset.ext fun a => Finset.mem_filter.trans Finset.mem_filter.symm)).trans
        (show (B.filter (fun b => b.1 ∉ X)).card = 7 by omega)
  obtain ⟨m,chart⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.chart A start l bit ok
  let d:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.origin A start l
  let swap:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.flips A start l
  have bind (u : I) (b : Bool) (j : Z) :
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount.points M P hk S u b (DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.embed (DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.shifted (-u) b j))=vertex M P hk S j := by
    fin_cases u <;> cases b <;> fin_cases j <;> rfl
  have installed : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.orig m).image (Finset.image (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount.points M P hk S d swap))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
    rw [chart,Finset.image_image,←actual]
    apply Finset.image_congr
    intro f _
    simp only [Function.comp_apply,Finset.image_image]
    apply Finset.image_congr
    intro j _;exact bind d swap j
  obtain ⟨F⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount.frame M P T hk S hm hb d swap (DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.fset m)
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels.verified m).2.1 installed
  exact lt_asymm (DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineBill.ceiling D m F (M.diagram.rho_lt.trans radius_lt_upperRadius))
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.nine_floor M P T hm hb)

include T C in
/-- In a twelve-shell strict original diagram all deep degrees are at most
eight. The nine-degree layer pays in both possible companion-degree families. -/
theorem degrees_eight (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    ∀ z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤8 := by
  rcases profile_or_exception M P T hk S hm hb H with pf|exception
  · have no:=nine_exclusion M P T hk S C hm hb H pf
    intro z deep
    have hi:=DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.degree_le_nine D hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius) deep
    rw [S.deep,Finset.mem_insert,Finset.mem_singleton] at deep
    rcases deep with rfl|rfl <;> by_contra! large
    · exact no (Or.inl (by omega))
    · exact no (Or.inr (by omega))
  · exact (four_exclusion M P T hk S C hm hb exception).elim

include T C in
/-- Every original K12 two-deep mother has its complete fourteen-face disk
in the 814-row source catalogue. The zero-cap and four-star cases have paid
strict area contradictions on their own physical faces. -/
theorem catalogue (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    ∃ (id : Fin 814) (start : I) (placement : ℕ),
      (original id).image (Finset.image (fun j=>vertex M P hk S (move start placement j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
  rcases profile_or_exception M P T hk S hm hb H with profile|exception
  · exact physical M P T hk S C hm hb profile
  · exact (four_exclusion M P T hk S C hm hb exception).elim

theorem move_bij (s : I) (placement : ℕ) : Function.Injective (move s placement) := by
  let q:Fin 48:=⟨placement%48,Nat.mod_lt _ (by decide)⟩
  have e : move s placement=move s q.val := by
    funext j
    have a : (placement/4)%12=(q.val/4)%12 := by dsimp [q];omega
    have b : (placement/2)%2=(q.val/2)%2 := by dsimp [q];omega
    have c : placement%2=q.val%2 := by dsimp [q];omega
    simp only [move,a,b,c]
  rw [e]
  exact bounded_move_injective s q

theorem vertex_inj : Function.Injective (vertex M P hk S) := by
  let small:=fun j:I=>site M P hk j
  have si : Function.Injective small := fun a b e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have no (j:I) : small j≠S.x ∧ small j≠S.y := by
    have sh:=(Finset.mem_inter.mp (P.vertex_mem (j.cast hk.symm))).2
    have dx : S.x∈deepSites M.diagram.center := by rw [S.deep];simp
    have dy : S.y∈deepSites M.diagram.center := by rw [S.deep];simp
    exact ⟨fun e=>(Finset.mem_sdiff.mp dx).2 (e ▸ sh),fun e=>(Finset.mem_sdiff.mp dy).2 (e ▸ sh)⟩
  have tags (a : Z) (u : ¬a.val<12) : a=12 ∨ a=13 := by
    have z:=a.isLt
    rcases (show a.val=12 ∨ a.val=13 by omega) with e|e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext e)
  intro i j h
  by_cases x:i.val<12 <;> by_cases y:j.val<12
  · have eq : small ⟨i.val,x⟩=small ⟨j.val,y⟩ := by
      simpa only [vertex,dite_eq_left x,dite_eq_left y,small] using h
    exact Fin.ext (by simpa using congrArg Fin.val (si eq))
  · rcases tags j y with rfl|rfl
    · exact ((no ⟨i.val,x⟩).1 (by simpa [vertex,x,small] using h)).elim
    · exact ((no ⟨i.val,x⟩).2 (by simpa [vertex,x,small] using h)).elim
  · rcases tags i x with rfl|rfl
    · exact ((no ⟨j.val,y⟩).1 (by simpa [vertex,y,small] using h.symm)).elim
    · exact ((no ⟨j.val,y⟩).2 (by simpa [vertex,y,small] using h.symm)).elim
  · rcases tags i x with rfl|rfl <;> rcases tags j y with rfl|rfl <;>
      first | rfl | simp [vertex,S.xy,S.xy.symm] at h

include T C in
theorem catalogue_eight (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    ∃ (id : Fin 814),id∈eightRows ∧ ∃ (start : I) (placement : ℕ),
      (original id).image (Finset.image (fun j=>vertex M P hk S (move start placement j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
  obtain ⟨k,s,p,real⟩:=catalogue M P T hk S C hm hb H
  let v:=fun j=>vertex M P hk S (move s p j)
  have inj : Function.Injective v:=(vertex_inj M P hk S).comp (move_bij s p)
  have count (j:Z) (deep : v j∈deepSites M.diagram.center) : ((original k).filter (fun f=>j∈f)).card≤8 := by
    let A:=(original k).filter (fun f=>j∈f)
    let B:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (v j)
    have sub : A.image (Finset.image v)⊆B.image Subtype.val := by
      intro f hf;obtain ⟨t,mem,rfl⟩:=Finset.mem_image.mp hf
      obtain ⟨hit,inc⟩:=Finset.mem_filter.mp mem
      have c : t.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := real ▸ Finset.mem_image_of_mem _ hit
      let g:M.diagram.Face:=⟨t.image v,(Finset.mem_filter.mp c).1⟩
      exact Finset.mem_image.mpr ⟨g,(DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star _ _).mpr (Finset.mem_image_of_mem _ inc),rfl⟩
    have h:=Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (Finset.image_injective inj),Finset.card_image_of_injective _ Subtype.val_injective] at h
    have iz:=mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1
    have eq : B.card=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j) := DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card M.diagram.normalizedCover iz
    rw [eq] at h
    exact h.trans (degrees_eight M P T hk S C hm hb H (v j) deep)
  have deep (j:Z) (tag : j=12 ∨ j=13) : v j∈deepSites M.diagram.center := by
    rw [S.deep]
    rcases tag with rfl|rfl <;> by_cases flip:p%2=1 <;> simp [v,move,vertex,flip]
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,count 12 (deep _ (Or.inl rfl)),count 13 (deep _ (Or.inr rfl))⟩,s,p,real⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement
end
