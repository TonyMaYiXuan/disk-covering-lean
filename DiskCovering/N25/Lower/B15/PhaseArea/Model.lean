module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreFaces
public import DiskCovering.N25.Lower.B15.OwnerChord.Circle
public import DiskCovering.N25.Lower.Classification.B14AnnularForm
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! A single row uses the fifteen switches, their original owners and the
ten sites of the nine-shell central disk. Signed raw prices within a true
Voronoi star are allowed because every leg has the same squared length. -/

namespace DiskCovering.N25.Lower.B15.PhaseArea
open DiskCovering.Geometry.Basic (cross dot length sqNorm)

open DiskCovering.N25.Lower.Classification Classification.B14OrientedForm DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior
open scoped BigOperators

abbrev I := Fin 15
abbrev V := Fin 40
abbrev TermsV := Terms 40

def Z (i : I) : V := Fin.castAdd 25 i
def S (i : Fin 25) : V := Fin.natAdd 15 i

structure Triangle where
  a : Fin 25
  b : Fin 25
  c : Fin 25
  kind : K9.Exterior.NineExterior.Kind
  deriving DecidableEq, Inhabited

def Triangle.admits (t : Triangle) (w : Word) : Bool :=
  decide (t.a∈members w t.kind ∧ t.b∈members w t.kind ∧ t.c∈members w t.kind)

structure Face where
  t : Triangle
  u : Int
  v : Int
  w : Int
  ab : Int
  bc : Int
  ac : Int
  deriving Inhabited

abbrev U := Classification.B14AnnularForm.U
def rate (z : Int) : ℚ := (z:ℚ)/10000000000

def Face.total (f : Face) : ℚ := rate f.u+rate f.v+rate f.w

def Face.check (f : Face) : Bool := decide (0<f.total ∧
  rate f.ab*f.total≤rate f.u*rate f.v ∧ rate f.bc*f.total≤rate f.v*rate f.w ∧
  rate f.ac*f.total≤rate f.u*rate f.w)

def Face.item (f : Face) : Item 40 :=
  ⟨[(rate f.ab,.rod (S f.t.a) (S f.t.b)),(rate f.bc,.rod (S f.t.b) (S f.t.c)),
    (rate f.ac,.rod (S f.t.a) (S f.t.c))],f.total*U^2,false,1⟩

structure Shape where
  word : Array Nat
  triangles : List Triangle
  deriving DecidableEq, Inhabited

def Shape.layout (a : Shape) (i : Fin 9) := a.word.getD i.val 0

def Shape.seam (a : Shape) : Bool := (List.finRange 9).all fun i =>
  decide (fanEnd a.layout (prevShell i)=fanStart a.layout i)

def Shape.accepts (s : Shape) (w : Word) (fs : Finset (Finset Nat)) : Bool :=
  (List.finRange 9).all (fun i => decide (s.layout i=w i)) &&
    s.triangles.all (fun t => fits fs t.kind)

theorem fits_mono {f g : Finset (Finset Nat)} (sub : f⊆g) (k : K9.Exterior.NineExterior.Kind)
    (h : fits f k=true) : fits g k=true := by
  cases k with
  | isolated v => rfl
  | adjacentOwners i => rfl
  | outside j => rfl
  | unitStep j => rfl
  | physical a b c => cases h
  | central a b c =>
    obtain ⟨t,ht,good⟩ := (Finset.checkAny_eq_true _ _).mp h
    exact (Finset.checkAny_eq_true _ _).mpr ⟨t,sub ht,good⟩

theorem Shape.accepts_mono (s : Shape) (w : Word) {f g : Finset (Finset Nat)}
    (sub : f⊆g) (h : s.accepts w f=true) : s.accepts w g=true := by
  have hw := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  exact ⟨hw.1,List.all_eq_true.mpr (fun t ht => fits_mono sub t.kind (List.all_eq_true.mp hw.2 t ht))⟩

structure Entry where
  word : Array Nat
  first : Array Int
  last : Array Int
  diagonal : Array Int
  faces : List Face
  phase : List (Fin 7 × I × Int)
  origin : Int
  deriving Inhabited

def Entry.shape (e : Entry) : Shape := ⟨e.word,e.faces.map Face.t⟩

def cycle : TermsV := (List.finRange 15).map fun i => (1/2,.cross (Z i) (Z (i+1)))

def objective : TermsV := cycle++(List.finRange 15).map fun i => (1/5,.rod (Z i) (Z (i+1)))

def pcross (a : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (x y : V) : TermsV :=
  [(a.normalX/2,.rod x y),(-a.normalX/2,.norm x),(-a.normalX/2,.norm y),(-a.normalY,.cross x y)]

def swItem (e : Entry) (i : I) : Item 40 :=
  let p := rate (e.first.getD i.val 0)
  let q := rate (e.last.getD i.val 0)
  ⟨[(p,.rod (Z i) (S (out i))),(q,.rod (Z i) (S (out (nextOuter i))))],(p+q)*U^2,false,1⟩

def unitItem (e : Entry) (i : I) : Item 40 :=
  ⟨[(1,.norm (Z i))],1,true,rate (e.diagonal.getD i.val 0)⟩

def step (k : Fin 7) : I := ⟨k.val+1,by have := k.isLt; omega⟩

def phaseItem (arcs : Fin 7 → DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (p : Fin 7 × I × Int) : Item 40 :=
  ⟨pcross (arcs p.1) (Z p.2.1) (Z (p.2.1+step p.1)),-(arcs p.1).offset,false,rate p.2.2⟩

def originItem (e : Entry) : Item 40 :=
  ⟨[(1,.norm (S (inner 9)))],U^2,false,rate e.origin⟩

def items (arcs : Fin 7 → DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (e : Entry) : List (Item 40) :=
  (((List.finRange 15).map (swItem e)++(List.finRange 15).map (unitItem e))++
    e.faces.map Face.item)++(e.phase.map (phaseItem arcs)++[originItem e])

def goodSwitch (e : Entry) (i : I) : Bool :=
  decide (0≤rate (e.first.getD i.val 0)+rate (e.last.getD i.val 0))

def accepted (arcs : Fin 7 → DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (e : Entry) : Bool :=
  ((e.shape.seam && (List.finRange 15).all (goodSwitch e)) &&
    e.faces.all (fun f => f.check && f.t.admits e.shape.layout)) &&
    budgetCheck objective (items arcs e) (3567/1000)

structure Public (arcs : Fin 7 → DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) where
  shapes : List Shape
  rows : List Entry
  checked : rows.all (accepted arcs)=true
  aligned : rows.map Entry.shape=shapes

noncomputable section

theorem pcross_eval (c : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (a b : V) (z : V→Point) :
    eval z (pcross c a b)=-(c.normalX:ℝ)*dot (z a) (z b)-(c.normalY:ℝ)*cross (z a) (z b) := by
  simp only [pcross,eval,Classification.B14OrientedForm.Atom.eval,sqNorm,sqDist,dot,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
  ring

private theorem eval_map {α : Type*} (xs : List α) (f : α→ℚ×Atom 40) (z : V→Point) :
    eval z (xs.map f)=(xs.map (fun i => ((f i).1:ℝ)*(f i).2.eval z)).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases h : f i with
    | mk a b => simp [h,eval,ih]

private theorem sum_fin (f : I→ℝ) : ((List.finRange 15).map f).sum=∑ i,f i := by
  rw [←List.toFinset_finRange,←List.sum_toFinset _ (List.nodup_finRange 15)]

theorem objective_eval (z : V→Point) : eval z objective =
    ∑ i : I, (cross (z (Z i)) (z (Z (i+1)))/2+sqDist (z (Z i)) (z (Z (i+1)))/5) := by
  rw [objective,eval_append,cycle,eval_map,eval_map,sum_fin,sum_fin,Finset.sum_add_distrib]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [Classification.B14OrientedForm.Atom.eval] <;> ring

theorem Face.priced (f : Face) (ok : f.check=true) (z : V→Point) (w : Point)
    (left : sqDist w (z (S f.t.a))=sqDist w (z (S f.t.b)))
    (right : sqDist w (z (S f.t.a))=sqDist w (z (S f.t.c)))
    (bound : sqDist w (z (S f.t.a))≤(U:ℝ)^2) : Classification.B14OrientedForm.Item.Realized z f.item := by
  have h := of_decide_eq_true ok
  dsimp only [Face.total] at h
  let a : ℝ := rate f.u
  let b : ℝ := rate f.v
  let c : ℝ := rate f.w
  have H : 0<a+b+c ∧ (rate f.ab:ℝ)*(a+b+c)≤a*b ∧
      (rate f.bc:ℝ)*(a+b+c)≤b*c ∧ (rate f.ac:ℝ)*(a+b+c)≤a*c := by
    dsimp only [a,b,c]; exact_mod_cast h
  let x := z (S f.t.a)
  let y := z (S f.t.b)
  let t := z (S f.t.c)
  have hp : a*sqDist w x+b*sqDist w y+c*sqDist w t≤(a+b+c)*(U:ℝ)^2 := by
    change sqDist w x=sqDist w y at left
    change sqDist w x=sqDist w t at right
    rw [←left,←right]
    nlinarith only [mul_le_mul_of_nonneg_left bound H.1.le]
  have pairBound : a*b*sqDist x y+b*c*sqDist y t+a*c*sqDist x t≤(a+b+c)^2*(U:ℝ)^2 := by
    have hs := mul_le_mul_of_nonneg_left hp H.1.le
    simp only [sqDist] at hs ⊢
    nlinarith only [hs,sq_nonneg (a*(x.1-w.1)+b*(y.1-w.1)+c*(t.1-w.1)),
      sq_nonneg (a*(x.2-w.2)+b*(y.2-w.2)+c*(t.2-w.2))]
  have positive (x y : Point) : 0≤sqDist x y := by dsimp [sqDist]; positivity
  have h₁ := mul_le_mul_of_nonneg_right H.2.1 (positive x y)
  have h₂ := mul_le_mul_of_nonneg_right H.2.2.1 (positive y t)
  have h₃ := mul_le_mul_of_nonneg_right H.2.2.2 (positive x t)
  change (rate f.ab:ℝ)*sqDist x y+((rate f.bc:ℝ)*sqDist y t+((rate f.ac:ℝ)*sqDist x t+0))
    ≤ ((f.total*U^2:ℚ):ℝ)
  simp only [Face.total,Rat.cast_mul,Rat.cast_pow,Rat.cast_add]
  change _≤(a+b+c)*(U:ℝ)^2
  apply (mul_le_mul_iff_right₀ H.1).mp
  nlinarith only [h₁,h₂,h₃,pairBound]

end

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then some (⟨v, h⟩, c) else none

private def readKind : Exact.Certificate.CompactStream.Reader K9.Exterior.NineExterior.Kind := fun c => do
  let (tag, c) ← Exact.Certificate.CompactStream.readNat c
  match tag with
  | 0 =>
      let (v, c) ← readFin 25 c
      return (.isolated v, c)
  | 1 =>
      let (i, c) ← readFin 15 c
      return (.adjacentOwners i, c)
  | 2 =>
      let (j, c) ← readFin 9 c
      return (.outside j, c)
  | 3 =>
      let (j, c) ← readFin 9 c
      return (.unitStep j, c)
  | 4 =>
      let (a, c) ← readFin 25 c
      let (b, c) ← readFin 25 c
      let (d, c) ← readFin 25 c
      return (.physical a b d, c)
  | 5 =>
      let (a, c) ← readFin 10 c
      let (b, c) ← readFin 10 c
      let (d, c) ← readFin 10 c
      return (.central a b d, c)
  | _ => none

private def readTriangle : Exact.Certificate.CompactStream.Reader Triangle := fun c => do
  let (a, c) ← readFin 25 c
  let (b, c) ← readFin 25 c
  let (d, c) ← readFin 25 c
  let (k, c) ← readKind c
  return (⟨a, b, d, k⟩, c)

@[no_expose] def readShape : Exact.Certificate.CompactStream.Reader Shape := fun c => do
  let (word, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat 9 c
  let (tris, c) ← Exact.Certificate.CompactStream.readList readTriangle c
  return (⟨word.toArray, tris⟩, c)

private def readFaceFor (t : Triangle) : Exact.Certificate.CompactStream.Reader Face := fun c => do
  let (u, c) ← Exact.Certificate.CompactStream.readInt c
  let (v, c) ← Exact.Certificate.CompactStream.readInt c
  let (w, c) ← Exact.Certificate.CompactStream.readInt c
  let (ab, c) ← Exact.Certificate.CompactStream.readInt c
  let (bc, c) ← Exact.Certificate.CompactStream.readInt c
  let (ac, c) ← Exact.Certificate.CompactStream.readInt c
  return (⟨t, u, v, w, ab, bc, ac⟩, c)

private def readFacesFor : List Triangle → Exact.Certificate.CompactStream.Reader (List Face)
  | [], c => some ([], c)
  | t :: ts, c => do
      let (f, c) ← readFaceFor t c
      let (rest, c) ← readFacesFor ts c
      return (f :: rest, c)

private theorem readFacesFor_map_t (ts : List Triangle) (c : Exact.Certificate.CompactStream.Cursor)
    (fs : List Face) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readFacesFor ts c = some (fs, c')) :
    fs.map Face.t = ts := by
  induction ts generalizing c fs c' with
  | nil =>
      simp only [readFacesFor, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | cons t rest ih =>
      simp only [readFacesFor, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨f, c1⟩, hf, ⟨fs', c2⟩, hrest, hmk⟩
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hmk
      rw [← hmk.1, List.map_cons]
      have hft : f.t = t := by
        simp only [readFaceFor, bind, Option.bind_eq_some_iff] at hf
        rcases hf with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, heq⟩
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at heq
        rw [← heq.1]
      rw [hft, ih c1 fs' c2 hrest]

private def stdPhaseKeys : List (Fin 7 × I) :=
  ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩] : List (Fin 7)).flatMap fun k =>
    (List.finRange 15).map fun i => (k, i)

private def readPhaseFor : List (Fin 7 × I) → Exact.Certificate.CompactStream.Reader (List (Fin 7 × I × Int))
  | [], c => some ([], c)
  | (k, i) :: rest, c => do
      let (v, c) ← Exact.Certificate.CompactStream.readInt c
      let (tail, c) ← readPhaseFor rest c
      return ((k, i, v) :: tail, c)

@[no_expose] def readEntryFor (s : Shape) : Exact.Certificate.CompactStream.Reader Entry := fun c => do
  let (first, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 15 c
  let (last, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 15 c
  let (diag, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 15 c
  let (faces, c) ← readFacesFor s.triangles c
  let (phase, c) ← readPhaseFor stdPhaseKeys c
  let (origin, c) ← Exact.Certificate.CompactStream.readInt c
  return (⟨s.word, first.toArray, last.toArray, diag.toArray, faces, phase, origin⟩, c)

theorem readEntryFor_shape (s : Shape) (c : Exact.Certificate.CompactStream.Cursor)
    (e : Entry) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readEntryFor s c = some (e, c')) :
    e.shape = s := by
  simp only [readEntryFor, bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨faces, _⟩, hfaces, ⟨_, _⟩, _, ⟨_, _⟩, _, heq⟩
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at heq
  cases s with
  | mk word tris =>
      rw [← heq.1]
      simp only [Entry.shape]
      rw [readFacesFor_map_t tris _ faces _ hfaces]

private def readEntriesFor : List Shape → Exact.Certificate.CompactStream.Reader (List Entry)
  | [], c => some ([], c)
  | s :: ss, c => do
      let (e, c) ← readEntryFor s c
      let (rest, c) ← readEntriesFor ss c
      return (e :: rest, c)

private theorem readEntriesFor_map_shape (ss : List Shape) (c : Exact.Certificate.CompactStream.Cursor)
    (es : List Entry) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readEntriesFor ss c = some (es, c')) :
    es.map Entry.shape = ss := by
  induction ss generalizing c es c' with
  | nil =>
      simp only [readEntriesFor, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | cons s rest ih =>
      simp only [readEntriesFor, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨e, c1⟩, he, ⟨es', c2⟩, hrest, hmk⟩
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hmk
      rw [← hmk.1, List.map_cons, readEntryFor_shape s c e c1 he, ih c1 es' c2 hrest]

@[no_expose] def decodeShapes (p : Exact.Certificate.CompactStream.Payload) : Option (List Shape) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readShape)

@[no_expose] def decodeEntries (ss : List Shape) (p : Exact.Certificate.CompactStream.Payload) : Option (List Entry) :=
  Exact.Certificate.CompactStream.parse p (readEntriesFor ss)

@[no_expose] def checkBlock (arcs : Fin 7 → DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (count : Nat)
    (sp pp : Exact.Certificate.CompactStream.Payload) : Bool :=
  match decodeShapes sp with
  | none => false
  | some ss =>
      ss.length == count &&
      match decodeEntries ss pp with
      | none => false
      | some es => es.all (accepted arcs)

theorem decodeEntries_aligned (ss : List Shape) (p : Exact.Certificate.CompactStream.Payload) (es : List Entry)
    (h : decodeEntries ss p = some es) :
    es.map Entry.shape = ss := by
  simp only [decodeEntries, Exact.Certificate.CompactStream.parse, bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨vals, _, ⟨es', c'⟩, hread, hfin⟩
  split at hfin
  · simp only [Option.some.injEq] at hfin
    rw [← hfin]
    exact readEntriesFor_map_shape ss ⟨vals, 0⟩ es' c' hread
  · cases hfin

@[no_expose] def publishBlock (arcs : Fin 7 → DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (count : Nat)
    (sp pp : Exact.Certificate.CompactStream.Payload) (h : checkBlock arcs count sp pp = true) :
    {b : Public arcs // b.shapes = (decodeShapes sp).getD []} := by
  unfold checkBlock at h
  cases hs : decodeShapes sp with
  | none => simp [hs] at h
  | some ss =>
      simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
      cases he : decodeEntries ss pp with
      | none => simp [he] at h
      | some es =>
          simp only [he] at h
          exact ⟨⟨ss, es, h.2, decodeEntries_aligned ss pp es he⟩, rfl⟩

end DiskCovering.N25.Lower.B15.PhaseArea
