module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
public import DiskCovering.N30.Lower.B17.HighDegree.Models
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
meta import DiskCovering.N30.Lower.B17.HighDegree.Models

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph Fin.NatCast
open scoped BigOperators

abbrev Color := Fin 8

def ink (a b c : Bool) : Color :=
  ((a.toNat + 2*b.toNat + 4*c.toNat : ℕ) : Color)

def word (g : Graph) (i : Rim) : Color :=
  ink (decide (i∈g.left)) (decide (i∈g.middle)) (decide (i∈g.right))

def readGraph (c : Chords) (l : LowEdges) (w : Rim→Color) : Graph :=
  let m (j : Nat) := Finset.univ.filter (fun i : Rim=>(w i).val.testBit j)
  ⟨c,m 0,m 1,m 2,l⟩

private theorem ink_bits : ∀ a b c : Bool,
    (ink a b c).val.testBit 0=a ∧ (ink a b c).val.testBit 1=b ∧
    (ink a b c).val.testBit 2=c := by decide +kernel

theorem restore (g : Graph) : readGraph g.chords g.links (word g)=g := by
  cases g with
  | mk c a b e l =>
    dsimp only [readGraph]
    congr 1
    · ext i; simp [word,(ink_bits _ _ _).1]
    · ext i; simp [word,(ink_bits _ _ _).2.1]
    · ext i; simp [word,(ink_bits _ _ _).2.2]

theorem tint (c : Chords) (l : LowEdges) (w : Rim→Color) (i : Rim) (d : Deep) :
    (readGraph c l w).adj (.inl i) (.inr d)=(w i).val.testBit d.val := by
  fin_cases d <;> simp [readGraph,TenGraph.Graph.adj,TenGraph.Graph.mask]

def fixed (k : ℕ) : Vertex→Vertex→Bool
  | .inl i,.inr _ | .inr _,.inl i => decide (i.val<k)
  | _,_=>true

def possible (c : Chords) (l : LowEdges) : Vertex→Vertex→Bool
  | .inl i,.inl j=>rimEdge c i j
  | .inr i,.inr j=>dd l i j
  | _,_=>true

private theorem upper (c : Chords) (l : LowEdges) (w : Rim→Color) (a b : Vertex)
    (h : (readGraph c l w).adj a b=true) : possible c l a b=true := by
  rcases a with i|d <;> rcases b with j|e <;> first | exact h | rfl

private theorem same_edge (c : Chords) (l : LowEdges) (w v : Rim→Color) (k : ℕ)
    (agree : ∀i : Rim,i.val<k → w i=v i) (a b : Vertex) (bound : fixed k a b=true) :
    (readGraph c l w).adj a b=(readGraph c l v).adj a b := by
  rcases a with i|d <;> rcases b with j|e
  · rfl
  · rw [tint,tint,agree i (of_decide_eq_true bound)]
  · change (readGraph c l w).adj (.inl j) (.inr d)=(readGraph c l v).adj (.inl j) (.inr d)
    rw [tint,tint,agree j (of_decide_eq_true bound)]
  · rfl

def Ready (c : Chords) (l : LowEdges) (k : ℕ) (a b : Vertex) : Prop :=
  fixed k a b=true ∧ ∀u : Vertex,possible c l a u=true → possible c l b u=true →
    fixed k a u=true ∧ fixed k b u=true

instance (c : Chords) (l : LowEdges) (k : ℕ) (a b : Vertex) :
    Decidable (Ready c l k a b) := by unfold Ready; infer_instance

private theorem same_common (c : Chords) (l : LowEdges) (w v : Rim→Color) (k : ℕ)
    (agree : ∀i : Rim,i.val<k → w i=v i) (a b : Vertex) (h : Ready c l k a b) :
    (readGraph c l w).common a b=(readGraph c l v).common a b := by
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨first,second⟩
    obtain ⟨f,s⟩:=h.2 u (upper c l w a u first) (upper c l w b u second)
    exact ⟨(same_edge c l w v k agree a u f) ▸ first,(same_edge c l w v k agree b u s) ▸ second⟩
  · rintro ⟨first,second⟩
    obtain ⟨f,s⟩:=h.2 u (upper c l v a u first) (upper c l v b u second)
    exact ⟨(same_edge c l w v k agree a u f).symm ▸ first,(same_edge c l w v k agree b u s).symm ▸ second⟩

def tasks (c : Chords) (l : LowEdges) (k : ℕ) : Finset (Vertex×Vertex) :=
  Finset.univ.filter fun p=>possible c l p.1 p.2=true ∧ Ready c l k p.1 p.2 ∧
    ¬Ready c l (k-1) p.1 p.2

def test (g : Graph) (p : Vertex×Vertex) : Bool :=
  !(g.adj p.1 p.2) || decide (g.common p.1 p.2=if boundary p.1 p.2 then 1 else 2)

def pay (c : Chords) (l : LowEdges) (k : ℕ) (w : Rim→Color) :
    Bool := (tasks c l k).checkAll (test (readGraph c l w))

theorem pay_of_faces (g : Graph)
    (faces : ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2) (w : Rim→Color) (k : ℕ)
    (agree : ∀i : Rim,i.val<k → w i=word g i) : pay g.chords g.links k w=true := by
  apply (Finset.checkAll_eq_true _ _).mpr
  intro p hp
  obtain ⟨_,_,h,_⟩:=Finset.mem_filter.mp hp
  have edge:=same_edge g.chords g.links w (word g) k agree p.1 p.2 h.1
  have eq:=same_common g.chords g.links w (word g) k agree p.1 p.2 h
  rw [restore] at edge eq
  by_cases yes:g.adj p.1 p.2=true
  · simp [test,edge,yes,eq,faces _ _ yes]
  · simp [test,edge,Bool.eq_false_iff.mpr yes]

/-- Ten rotations, two directions, and all six orders of the three physical deep sites. -/
abbrev Mount := Fin 600
def model (p : Mount) : Fin 5 := (p.val/120:ℕ)
def rotate (p : Mount) (i : Rim) : Rim :=
  let base : Rim := (p.val/12%10:ℕ)
  if (p.val/6)%2=0 then base+i else base-i
def permute (p : Mount) (d : Deep) : Deep :=
  let start : Deep := (p.val%6/2:ℕ)
  if p.val%2=0 then start+d else start-d
def site (p : Mount) (v : ℕ) : Vertex :=
  if v<10 then .inl (rotate p (v: Rim)) else .inr (permute p ((v-10:ℕ):Deep))
def rows (p : Mount) : Finset (Finset Vertex) :=
  ((DiskCovering.N30.Lower.B17.HighDegree.models10.getD (model p).val []).map (fun f=>(f.map (site p)).toFinset)).toFinset
def mountGraph (p : Mount) : Graph :=
  let fs:=rows p
  let edge (a b : Vertex) := fs.checkAny (fun f=>decide (a∈f ∧ b∈f ∧ a≠b))
  let m (d : Deep) := Finset.univ.filter (fun i : Rim=>edge (.inl i) (.inr d))
  let l := ((if edge (.inr 0) (.inr 1) then 1 else 0)+
    (if edge (.inr 0) (.inr 2) then 2 else 0)+(if edge (.inr 1) (.inr 2) then 4 else 0):ℕ)
  ⟨Finset.univ.filter (fun c=>edge (.inl (ends c).1) (.inl (ends c).2)),m 0,m 1,m 2,(l:LowEdges)⟩

def key (g : Graph) := (((∑c∈g.chords,2^c.val)*8+g.links.val)*2^30)+
  (∑i∈g.left,2^i.val)*2^20+(∑i∈g.middle,2^i.val)*2^10+(∑i∈g.right,2^i.val)

def book : Std.HashMap Nat Mount := Std.HashMap.ofList (List.ofFn fun p : Mount=>(key (mountGraph p),p))

theorem mounted_faces : ∀p : Mount,triangles (mountGraph p)=rows p := by native_decide

def accept (g : Graph) : Bool :=
  if (∀d : Deep,6≤g.inner (.inr d)) ∧ g.chords.card+lower g=16+joins g.links ∧
    (∀a b : Vertex,g.adj a b=true → g.common a b=if boundary a b then 1 else 2) then
    match book[key g]? with
    | some p=>decide (mountGraph p=g)
    | none=>false
  else true

private theorem decoded (g : Graph) (v : Valid g) (h : accept g=true) :
    ∃p : Mount,mountGraph p=g := by
  have ok:=And.intro v.six (And.intro v.sparse v.faces)
  rw [accept,ite_eq_left ok] at h
  cases q:book[key g]? with
  | none=>simp [q] at h
  | some p=>exact ⟨p,of_decide_eq_true (by simpa only [q] using h)⟩

def setCell (w : Rim→Color) (k : ℕ) (q : Color) (i : Rim) : Color :=
  if i.val=k then q else w i

def scan (c : Chords) (l : LowEdges) (schedule : ℕ→Finset (Vertex×Vertex)) :
    ℕ→ℕ→(Rim→Color)→Bool
  | 0,_,w => accept (readGraph c l w)
  | n+1,k,w => Finset.univ.checkAll fun q : Color=>
    let next:=setCell w k q
    if (schedule (k+1)).checkAll (test (readGraph c l next)) then
      scan c l schedule n (k+1) next else true

def schedules (c : Chords) (l : LowEdges) : Array (Finset (Vertex×Vertex)) :=
  (List.ofFn (fun k : Fin 11=>tasks c l k.val)).toArray

theorem cached (c : Chords) (l : LowEdges) (k : ℕ) (bound : k<11) :
    (schedules c l).getD k ∅=tasks c l k := by
  simp [schedules,Array.getD,bound]
  interval_cases k <;> rfl

theorem search_complete (g : Graph) (v : Valid g) (n k : ℕ) (w : Rim→Color)
    (total : n+k=10) (agree : ∀i : Rim,i.val<k → w i=word g i)
    (checked : scan g.chords g.links (fun t=>(schedules g.chords g.links).getD t ∅) n k w=true) :
    ∃p : Mount,mountGraph p=g := by
  induction n generalizing k w with
  | zero =>
    have all:w=word g:=by funext i;exact agree i (by have h:=i.isLt;omega)
    rw [scan,all,restore] at checked
    exact decoded g v checked
  | succ n ih =>
    let i:Rim:=⟨k,by omega⟩
    let q:=word g i
    let next:=setCell w k q
    have more (j : Rim) (bound : j.val<k+1) : next j=word g j := by
      by_cases eq:j.val=k
      · have e:j=i:=Fin.ext (by dsimp [i]; exact eq)
        simp [next,setCell,q,e,i]
      · simp only [next,setCell,ite_eq_right eq];exact agree j (by omega)
    have paid:=pay_of_faces g v.faces next (k+1) more
    change (tasks g.chords g.links (k+1)).checkAll (test (readGraph g.chords g.links next))=true at paid
    have child:=(Finset.checkAll_eq_true _ _).mp checked q (Finset.mem_univ _)
    change (if ((schedules g.chords g.links).getD (k+1) ∅).checkAll (test (readGraph g.chords g.links next)) then
      scan g.chords g.links _ n (k+1) next else true)=true at child
    rw [cached _ _ _ (by omega),paid] at child
    exact ih (k+1) next (by omega) more (by simpa only [ite_true] using child)

@[no_expose] private def pop13 (x : Nat) : Nat :=
  (List.finRange 13).foldl (fun acc (b : Fin 13) => if x.testBit b.val then acc + 1 else acc) 0

@[no_expose] private def pop8192 : Vector Nat 8192 :=
  Vector.ofFn fun i : Fin 8192 => pop13 i.val

@[no_expose] private def vIdx : Vertex → Fin 13
  | .inl i => ⟨i.val, by omega⟩
  | .inr d => ⟨10 + d.val, by omega⟩

@[no_expose] private def vOfIdx (i : Fin 13) : Vertex :=
  if h : i.val < 10 then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 10, by omega⟩

private def vEquiv : Vertex ≃ Fin 13 where
  toFun := vIdx
  invFun := vOfIdx
  left_inv := by decide
  right_inv := by decide

private theorem foldl_add_nat_eq_sum {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem pop13_eq_sum (x : Nat) :
    pop13 x = ∑ b : Fin 13, if x.testBit b.val then 1 else 0 := by
  unfold pop13
  have h1 : (fun acc (b : Fin 13) => if x.testBit b.val then acc + 1 else acc) =
      (fun acc (b : Fin 13) => acc + if x.testBit b.val then 1 else 0) := by
    funext acc b; cases x.testBit b.val <;> rfl
  rw [h1, foldl_add_nat_eq_sum, Nat.zero_add, ← Fin.sum_univ_def]

private theorem card_filter_eq_pop13 {x : Nat} {p : Vertex → Bool}
    (hx : ∀ t : Vertex, x.testBit (vIdx t).val = p t) :
    (Finset.univ.filter fun t : Vertex => p t = true).card = pop13 x := by
  rw [Finset.card_filter, pop13_eq_sum]
  have hsum : (∑ t : Vertex, if p t = true then 1 else 0) =
      ∑ t : Vertex, (fun b : Fin 13 => if x.testBit b.val then 1 else 0) (vEquiv t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    change (if p t = true then 1 else 0) = if x.testBit (vIdx t).val then 1 else 0
    rw [hx t]
  rw [hsum]
  exact Equiv.sum_comp vEquiv (fun b : Fin 13 => if x.testBit b.val then 1 else 0)

@[no_expose] private def allVerts : List (Vertex × Nat) :=
  (List.finRange 10).map (fun i => (.inl i, i.val)) ++
  (List.finRange 3).map (fun d => (.inr d, 10 + d.val))

private theorem vIdx_allVerts (u : Vertex) (k : Nat) : (u, k) ∈ allVerts ↔ k = (vIdx u).val := by
  rcases u with i | d
  · simp only [allVerts, List.mem_append, List.mem_map, List.mem_finRange,
      Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false, false_and, exists_false, or_false,
      vIdx, true_and]
    exact ⟨fun ⟨a, ha, hb⟩ => by simp [Fin.ext_iff] at ha; omega, fun hk => ⟨i, rfl, hk.symm⟩⟩
  · simp only [allVerts, List.mem_append, List.mem_map, List.mem_finRange,
      Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, exists_false, false_or,
      vIdx, true_and]
    exact ⟨fun ⟨a, ha, hb⟩ => by simp [Fin.ext_iff] at ha; omega, fun hk => ⟨d, rfl, hk.symm⟩⟩

private theorem or_lt_1024 {a b : Nat} (ha : a < 1024) (hb : b < 1024) : (a ||| b) < 1024 :=
  Nat.or_lt_two_pow (n := 10) ha hb

private theorem or_lt_8192 {a b : Nat} (ha : a < 8192) (hb : b < 8192) : (a ||| b) < 8192 :=
  Nat.or_lt_two_pow (n := 13) ha hb

private theorem and_lt_8192 {a b : Nat} (hb : b < 8192) : (a &&& b) < 8192 :=
  Nat.and_lt_two_pow a (n := 13) hb

private theorem shift_one_lt_1024 {b : Nat} (hb : b < 10) : (1 <<< b) < 1024 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega) hb

private theorem shift_one_lt_8192 {b : Nat} (hb : b < 13) : (1 <<< b) < 8192 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega) hb

private theorem testBit_one_shift (a b : Nat) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hle : a ≤ b
    · have hne : b - a ≠ 0 := by omega
      have h0 : Nat.testBit 1 (b - a) = false := by
        cases hd : b - a with
        | zero => exact (hne hd).elim
        | succ k => simp [Nat.testBit_succ]
      simp [hle, h, h0]
    · simp [hle, h]

@[no_expose] private def rimBaseVec (c : Chords) : Vector Nat 10 :=
  Vector.ofFn fun i : Fin 10 =>
    (List.finRange 10).foldl (fun acc j => if rimEdge c i j then acc ||| (1 <<< j.val) else acc) 0

@[no_expose] private def ddMask (l : LowEdges) (d : Deep) : Nat :=
  (List.finRange 3).foldl (fun acc e => if dd l d e then acc ||| (1 <<< (10 + e.val)) else acc) 0

private theorem foldl_or_lt_1024 (l : List Rim) (p : Rim → Bool) (acc : Nat) (ha : acc < 1024) :
    l.foldl (fun a j => if p j then a ||| (1 <<< j.val) else a) acc < 1024 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons j js ih =>
    dsimp only [List.foldl]
    apply ih
    split_ifs
    · exact or_lt_1024 ha (shift_one_lt_1024 j.isLt)
    · exact ha

private theorem foldl_or_testBit_rim (l : List Rim) (hl : l.Nodup) (p : Rim → Bool)
    (acc : Nat) (j : Rim) (hacc : j ∈ l → acc.testBit j.val = false) :
    (l.foldl (fun a x => if p x then a ||| (1 <<< x.val) else a) acc).testBit j.val =
      (if j ∈ l then p j else acc.testBit j.val) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [List.nodup_cons] at hl
    by_cases hjx : j = x
    · subst hjx
      have hnot : j ∉ xs := hl.1
      rw [ih hl.2 _ (fun hm => (hnot hm).elim)]
      simp only [List.mem_cons, true_or, ↓reduceIte, hnot]
      split_ifs with hp
      · rw [Nat.testBit_or, testBit_one_shift]; simp [hp]
      · simpa [hp] using hacc (by simp)
    · have hne : x.val ≠ j.val := fun e => hjx (Fin.ext e.symm)
      have h1 : (if p x then acc ||| (1 <<< x.val) else acc).testBit j.val = acc.testBit j.val := by
        split_ifs
        · rw [Nat.testBit_or, testBit_one_shift]; simp [hne]
        · rfl
      rw [ih hl.2 _ (fun hm => by rw [h1]; exact hacc (by simp [hm]))]
      simp [List.mem_cons, hjx, h1]

private theorem rimBaseVec_lt (c : Chords) (i : Rim) : (rimBaseVec c)[i.val] < 1024 := by
  simp only [rimBaseVec, Vector.getElem_ofFn]
  exact foldl_or_lt_1024 _ _ 0 (by omega)

private theorem rimBaseVec_testBit (c : Chords) (i j : Rim) :
    ((rimBaseVec c)[i.val]).testBit j.val = rimEdge c i j := by
  simp only [rimBaseVec, Vector.getElem_ofFn]
  rw [foldl_or_testBit_rim _ (List.nodup_finRange 10) _ 0 j (fun _ => Nat.zero_testBit _)]
  simp

private theorem ddMask_lt (l : LowEdges) (d : Deep) : ddMask l d < 8192 ∧ ∀ b < 10, (ddMask l d).testBit b = false := by
  unfold ddMask
  suffices h : ∀ (xs : List Deep) (acc : Nat), acc < 8192 → (∀ b < 10, acc.testBit b = false) →
      let res := xs.foldl (fun a e => if dd l d e then a ||| (1 <<< (10 + e.val)) else a) acc
      res < 8192 ∧ ∀ b < 10, res.testBit b = false from h _ 0 (by omega) (fun _ _ => Nat.zero_testBit _)
  intro xs
  induction xs with
  | nil => intro acc ha hb; exact ⟨ha, hb⟩
  | cons e es ih =>
    intro acc ha hb
    dsimp only [List.foldl]
    apply ih
    · split_ifs
      · exact or_lt_8192 ha (shift_one_lt_8192 (by omega))
      · exact ha
    · intro b hb10
      split_ifs
      · rw [Nat.testBit_or, hb b hb10, testBit_one_shift]
        simp [show 10 + e.val ≠ b by omega]
      · exact hb b hb10

private theorem ddMask_testBit (l : LowEdges) (d e : Deep) :
    (ddMask l d).testBit (10 + e.val) = dd l d e := by
  unfold ddMask
  suffices h : ∀ (xs : List Deep) (hnd : xs.Nodup) (acc : Nat),
      (e ∈ xs → acc.testBit (10 + e.val) = false) →
      (xs.foldl (fun a x => if dd l d x then a ||| (1 <<< (10 + x.val)) else a) acc).testBit (10 + e.val) =
        (if e ∈ xs then dd l d e else acc.testBit (10 + e.val)) by
    simpa using h _ (List.nodup_finRange 3) 0 (fun _ => Nat.zero_testBit _)
  intro xs
  induction xs with
  | nil => intro _ acc _; simp
  | cons x xs ih =>
    intro hnd acc hacc
    dsimp only [List.foldl]
    rw [List.nodup_cons] at hnd
    by_cases hex : e = x
    · subst hex
      have hnot : e ∉ xs := hnd.1
      rw [ih hnd.2 _ (fun hm => (hnot hm).elim)]
      simp only [List.mem_cons, true_or, ↓reduceIte, hnot]
      split_ifs with hp
      · rw [Nat.testBit_or, testBit_one_shift]; simp [hp]
      · simpa [hp] using hacc (by simp)
    · have hne : 10 + x.val ≠ 10 + e.val := fun eq => hex (Fin.ext (by omega))
      have h1 : (if dd l d x then acc ||| (1 <<< (10 + x.val)) else acc).testBit (10 + e.val) =
          acc.testBit (10 + e.val) := by
        split_ifs
        · rw [Nat.testBit_or, testBit_one_shift]
          have hne' : ¬(x.val = e.val) := by omega
          simp [hne']
        · rfl
      rw [ih hnd.2 _ (fun hm => by rw [h1]; exact hacc (by simp [hm]))]
      simp [List.mem_cons, hex, h1]

@[inline, no_expose] private def rowMask (rimBase : Vector Nat 10) (dd0 dd1 dd2 m0 m1 m2 : Nat) (ia : Nat) : Nat :=
  if h : ia < 10 then
    rimBase[ia] ||| (if m0.testBit ia then 1024 else 0) |||
      (if m1.testBit ia then 2048 else 0) ||| (if m2.testBit ia then 4096 else 0)
  else if ia = 10 then m0 ||| dd0
  else if ia = 11 then m1 ||| dd1
  else m2 ||| dd2

private theorem bit_or_1024 (b : Bool) (n : Nat) :
    (if b then 1024 else 0 : Nat).testBit n = (b && decide (n = 10)) := by
  cases b
  · simp [Nat.zero_testBit]
  · rw [show (if true then 1024 else 0 : Nat) = 1 <<< 10 from rfl, testBit_one_shift]
    simp [eq_comm]

private theorem bit_or_2048 (b : Bool) (n : Nat) :
    (if b then 2048 else 0 : Nat).testBit n = (b && decide (n = 11)) := by
  cases b
  · simp [Nat.zero_testBit]
  · rw [show (if true then 2048 else 0 : Nat) = 1 <<< 11 from rfl, testBit_one_shift]
    simp [eq_comm]

private theorem bit_or_4096 (b : Bool) (n : Nat) :
    (if b then 4096 else 0 : Nat).testBit n = (b && decide (n = 12)) := by
  cases b
  · simp [Nat.zero_testBit]
  · rw [show (if true then 4096 else 0 : Nat) = 1 <<< 12 from rfl, testBit_one_shift]
    simp [eq_comm]

private theorem rowMask_lt {c : Chords} {l : LowEdges} {m0 m1 m2 : Nat}
    (hm0 : m0 < 1024) (hm1 : m1 < 1024) (hm2 : m2 < 1024) (ia : Nat) :
    rowMask (rimBaseVec c) (ddMask l 0) (ddMask l 1) (ddMask l 2) m0 m1 m2 ia < 8192 := by
  unfold rowMask
  by_cases h10 : ia < 10
  · simp only [h10, ↓reduceDIte]
    have hrb : (rimBaseVec c)[ia] < 1024 := rimBaseVec_lt c ⟨ia, h10⟩
    have a0 : (if m0.testBit ia then 1024 else 0) < 8192 := by split_ifs <;> omega
    have a1 : (if m1.testBit ia then 2048 else 0) < 8192 := by split_ifs <;> omega
    have a2 : (if m2.testBit ia then 4096 else 0) < 8192 := by split_ifs <;> omega
    exact or_lt_8192 (or_lt_8192 (or_lt_8192 (by omega) a0) a1) a2
  · simp only [h10, ↓reduceDIte]
    split_ifs
    · exact or_lt_8192 (by omega) (ddMask_lt l 0).1
    · exact or_lt_8192 (by omega) (ddMask_lt l 1).1
    · exact or_lt_8192 (by omega) (ddMask_lt l 2).1

private def MaskInv (k m0 m1 m2 : Nat) (w : Rim → Color) : Prop :=
  m0 < 1024 ∧ m1 < 1024 ∧ m2 < 1024 ∧
  (∀ i : Rim,
    (m0.testBit i.val = (w i).val.testBit 0 ∧
     m1.testBit i.val = (w i).val.testBit 1 ∧
     m2.testBit i.val = (w i).val.testBit 2) ∧
    (k ≤ i.val → m0.testBit i.val = false ∧ m1.testBit i.val = false ∧
      m2.testBit i.val = false ∧ w i = 0))

private theorem rowMask_testBit {c : Chords} {l : LowEdges} {k m0 m1 m2 : Nat} {w : Rim → Color}
    (hinv : MaskInv k m0 m1 m2 w) (u v : Vertex) :
    (rowMask (rimBaseVec c) (ddMask l 0) (ddMask l 1) (ddMask l 2) m0 m1 m2 (vIdx u).val).testBit (vIdx v).val =
      (readGraph c l w).adj u v := by
  have hm0 := hinv.1; have hm1 := hinv.2.1; have hm2 := hinv.2.2.1
  have hbits : ∀ d : Deep, ∀ i : Rim, (decide (i ∈ (readGraph c l w).mask d)) =
      (if d = 0 then m0.testBit i.val else if d = 1 then m1.testBit i.val else m2.testBit i.val) := by
    intro d i
    fin_cases d <;> simp [readGraph, TenGraph.Graph.mask, (hinv.2.2.2 i).1]
  rcases u with i | d <;> rcases v with j | e
  · dsimp only [rowMask, vIdx]
    simp only [i.isLt, ↓reduceDIte, readGraph, TenGraph.Graph.adj]
    have hrb := rimBaseVec_testBit c i j
    have hj10 : j.val ≠ 10 := by omega
    have hj11 : j.val ≠ 11 := by omega
    have hj12 : j.val ≠ 12 := by omega
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hrb, bit_or_1024, bit_or_2048, bit_or_4096]
    simp [hj10, hj11, hj12]
  · dsimp only [rowMask, vIdx]
    simp only [i.isLt, ↓reduceDIte, TenGraph.Graph.adj, hbits e i]
    have hrb_hi : ((rimBaseVec c)[i.val]).testBit (10 + e.val) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 10 from rimBaseVec_lt c i)
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_right 10 e.val)))
    fin_cases e <;>
      · rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hrb_hi, bit_or_1024, bit_or_2048, bit_or_4096]
        simp
  · have hnot : ¬(10 + d.val < 10) := by omega
    have hid : ((if d = 0 then m0 else if d = 1 then m1 else m2) ||| ddMask l d).testBit j.val =
        (if d = 0 then m0.testBit j.val else if d = 1 then m1.testBit j.val else m2.testBit j.val) := by
      rw [Nat.testBit_or, (ddMask_lt l d).2 j.val j.isLt, Bool.or_false]
      fin_cases d <;> rfl
    change _ = decide (j ∈ (readGraph c l w).mask d)
    rw [hbits d j]
    fin_cases d <;> simpa [rowMask, vIdx, hnot] using hid
  · have hm_hi (m : Nat) (hm : m < 1024) : m.testBit (10 + e.val) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 10 from hm)
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_right 10 e.val)))
    fin_cases d <;>
      simp [rowMask, vIdx, Nat.testBit_or, hm_hi _ hm0, hm_hi _ hm1, hm_hi _ hm2,
        ddMask_testBit, TenGraph.Graph.adj, readGraph]

private theorem maskInv_step {k m0 m1 m2 : Nat} {w : Rim → Color} (hk : k < 10)
    (hinv : MaskInv k m0 m1 m2 w) (q : Color) :
    MaskInv (k + 1)
      (if q.val.testBit 0 then m0 ||| (1 <<< k) else m0)
      (if q.val.testBit 1 then m1 ||| (1 <<< k) else m1)
      (if q.val.testBit 2 then m2 ||| (1 <<< k) else m2)
      (setCell w k q) := by
  rcases hinv with ⟨hm0, hm1, hm2, hw⟩
  have hstep (m : Nat) (hm : m < 1024) (b : Nat)
      (hmb : ∀ i : Rim, m.testBit i.val = (w i).val.testBit b ∧ (k ≤ i.val → m.testBit i.val = false ∧ w i = 0)) :
      let m' := if q.val.testBit b then m ||| (1 <<< k) else m
      m' < 1024 ∧ ∀ i : Rim,
        m'.testBit i.val = (setCell w k q i).val.testBit b ∧ (k + 1 ≤ i.val → m'.testBit i.val = false ∧ setCell w k q i = 0) := by
    refine ⟨by split_ifs; exact or_lt_1024 hm (shift_one_lt_1024 hk); exact hm, fun i => ?_⟩
    by_cases hik : i.val = k
    · have hklt : ¬(k + 1 ≤ i.val) := by omega
      refine ⟨?_, fun h => (hklt h).elim⟩
      simp only [setCell, hik, ↓reduceIte]
      split_ifs with hqb
      · rw [Nat.testBit_or, testBit_one_shift]; simp [hqb]
      · rw [← hik, (hmb i).2 (by omega) |>.1]; simp [hqb]
    · have hne : k ≠ i.val := Ne.symm hik
      have hbit : (if q.val.testBit b then m ||| (1 <<< k) else m).testBit i.val = m.testBit i.val := by
        split_ifs
        · rw [Nat.testBit_or, testBit_one_shift]; simp [hne]
        · rfl
      refine ⟨?_, fun hi => ?_⟩
      · simp only [setCell, hik, ↓reduceIte, hbit, (hmb i).1]
      · have hle : k ≤ i.val := by omega
        simp only [setCell, hik, ↓reduceIte, hbit]
        exact (hmb i).2 hle
  have s0 := hstep m0 hm0 0 fun i => ⟨(hw i).1.1, fun h => ⟨(hw i).2 h |>.1, (hw i).2 h |>.2.2.2⟩⟩
  have s1 := hstep m1 hm1 1 fun i => ⟨(hw i).1.2.1, fun h => ⟨(hw i).2 h |>.2.1, (hw i).2 h |>.2.2.2⟩⟩
  have s2 := hstep m2 hm2 2 fun i => ⟨(hw i).1.2.2, fun h => ⟨(hw i).2 h |>.2.2.1, (hw i).2 h |>.2.2.2⟩⟩
  exact ⟨s0.1, s1.1, s2.1, fun i =>
    ⟨⟨(s0.2 i).1, (s1.2 i).1, (s2.2 i).1⟩,
     fun h => ⟨(s0.2 i).2 h |>.1, (s1.2 i).2 h |>.1, (s2.2 i).2 h |>.1, (s0.2 i).2 h |>.2⟩⟩⟩

@[no_expose] private def schedVec (c : Chords) (l : LowEdges) : Vector (List (Nat × Nat × Bool)) 11 :=
  let tbl := schedules c l
  Vector.ofFn fun k : Fin 11 =>
    allVerts.flatMap fun (a, ia) =>
      allVerts.filterMap fun (b, ib) =>
        if (a, b) ∈ tbl.getD k.val ∅ then some (ia, ib, boundary a b) else none

@[inline, no_expose] private def getPop (x : Nat) : Nat :=
  if h : x < 8192 then pop8192[x] else 0

private theorem getPop_eq_pop13 {x : Nat} (hx : x < 8192) : getPop x = pop13 x := by
  simp only [getPop, hx, ↓reduceDIte, pop8192, Vector.getElem_ofFn]

private theorem schedList_eq_checkAll {c : Chords} {l : LowEdges} {k : Nat} (hk : k < 11)
    {m0 m1 m2 : Nat} {w : Rim → Color} (hinv : MaskInv k m0 m1 m2 w) :
    ((schedVec c l)[k].all fun (ia, ib, bd) =>
      let ra := rowMask (rimBaseVec c) (ddMask l 0) (ddMask l 1) (ddMask l 2) m0 m1 m2 ia
      if !(ra.testBit ib) then true
      else getPop (ra &&& rowMask (rimBaseVec c) (ddMask l 0) (ddMask l 1) (ddMask l 2) m0 m1 m2 ib) == (if bd then 1 else 2)) =
      ((schedules c l).getD k ∅).checkAll (test (readGraph c l w)) := by
  let rb := rimBaseVec c
  let d0 := ddMask l 0; let d1 := ddMask l 1; let d2 := ddMask l 2
  have hitem (a b : Vertex) :
      (let ra := rowMask rb d0 d1 d2 m0 m1 m2 (vIdx a).val
       if !(ra.testBit (vIdx b).val) then true
       else getPop (ra &&& rowMask rb d0 d1 d2 m0 m1 m2 (vIdx b).val) == (if boundary a b then 1 else 2)) =
        test (readGraph c l w) (a, b) := by
    dsimp only [test]
    have hadj := rowMask_testBit (c := c) (l := l) hinv a b
    rw [hadj]
    cases ha : (readGraph c l w).adj a b
    · simp
    · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hlt : (rowMask rb d0 d1 d2 m0 m1 m2 (vIdx a).val &&&
          rowMask rb d0 d1 d2 m0 m1 m2 (vIdx b).val) < 8192 :=
        and_lt_8192 (rowMask_lt hinv.1 hinv.2.1 hinv.2.2.1 (vIdx b).val)
      have hpop : getPop (rowMask rb d0 d1 d2 m0 m1 m2 (vIdx a).val &&&
          rowMask rb d0 d1 d2 m0 m1 m2 (vIdx b).val) =
          (readGraph c l w).common a b := by
        rw [getPop_eq_pop13 hlt]
        unfold TenGraph.Graph.common
        symm
        apply card_filter_eq_pop13
        intro t
        rw [Nat.testBit_and, rowMask_testBit hinv a t, rowMask_testBit hinv b t]
      rw [hpop]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [schedVec, Vector.getElem_ofFn, List.all_eq_true, List.mem_flatMap, List.mem_filterMap,
    Prod.exists, (Finset.checkAll_eq_true _ _)]
  constructor
  · intro h p hp
    rcases p with ⟨a, b⟩
    have h1 := h ((vIdx a).val, (vIdx b).val, boundary a b)
      ⟨a, (vIdx a).val, (vIdx_allVerts a _).mpr rfl, b, (vIdx b).val, (vIdx_allVerts b _).mpr rfl,
        by simpa [Array.getD] using hp⟩
    rw [← hitem a b]
    exact h1
  · rintro h ⟨ia, ib, bd⟩ ⟨a, _, ha, b, _, hb, hif⟩
    split_ifs at hif with hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    obtain ⟨rfl, rfl, rfl⟩ := hif
    rw [(vIdx_allVerts a _).mp ha, (vIdx_allVerts b _).mp hb]
    simp only [Array.getD] at h
    exact (hitem a b).trans (h (a, b) hp)

@[no_expose] private def scanFast (c : Chords) (l : LowEdges) (cCard jL : Nat)
    (rb : Vector Nat 10) (d0 d1 d2 : Nat) (sv : Vector (List (Nat × Nat × Bool)) 11) :
    Nat → Nat → Nat → Nat → Nat → (Rim → Color) → Bool
  | 0, _, m0, m1, m2, w =>
    let deg0 := getPop (m0 ||| d0)
    let deg1 := getPop (m1 ||| d1)
    let deg2 := getPop (m2 ||| d2)
    if 6 ≤ deg0 && 6 ≤ deg1 && 6 ≤ deg2 && cCard + deg0 + deg1 + deg2 == 16 + jL then
      accept (readGraph c l w)
    else true
  | n + 1, k, m0, m1, m2, w =>
    let bit := 1 <<< k
    let sc := if h : k + 1 < 11 then sv[k + 1] else []
    (List.finRange 8).all fun q : Color =>
      let n0 := if q.val.testBit 0 then m0 ||| bit else m0
      let n1 := if q.val.testBit 1 then m1 ||| bit else m1
      let n2 := if q.val.testBit 2 then m2 ||| bit else m2
      let pass := sc.all fun (ia, ib, bd) =>
        let ra := rowMask rb d0 d1 d2 n0 n1 n2 ia
        if !(ra.testBit ib) then true
        else getPop (ra &&& rowMask rb d0 d1 d2 n0 n1 n2 ib) == (if bd then 1 else 2)
      if pass then scanFast c l cCard jL rb d0 d1 d2 sv n (k + 1) n0 n1 n2 (setCell w k q)
      else true

private theorem finset_univ_checkAll_eq_list_all {n : Nat} (f : Fin n → Bool) :
    (Finset.univ : Finset (Fin n)).checkAll f = (List.finRange n).all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [(Finset.checkAll_eq_true _ _), Finset.mem_univ, true_implies,
    List.all_eq_true, List.mem_finRange]

private theorem scanFast_eq_scan (c : Chords) (l : LowEdges) :
    ∀ (n k m0 m1 m2 : Nat) (w : Rim → Color),
      n + k = 10 → MaskInv k m0 m1 m2 w →
      scanFast c l c.card (joins l) (rimBaseVec c) (ddMask l 0) (ddMask l 1) (ddMask l 2) (schedVec c l)
        n k m0 m1 m2 w =
      scan c l (fun t => (schedules c l).getD t ∅) n k w
  | 0, k, m0, m1, m2, w, _, hinv => by
    unfold scanFast scan
    have hd (d : Deep) : getPop ((if d = 0 then m0 else if d = 1 then m1 else m2) ||| ddMask l d) =
        (readGraph c l w).inner (.inr d) := by
      have hmd : (if d = 0 then m0 else if d = 1 then m1 else m2) < 1024 := by
        have hm0 := hinv.1; have hm1 := hinv.2.1; have hm2 := hinv.2.2.1
        split_ifs <;> omega
      have hlt : ((if d = 0 then m0 else if d = 1 then m1 else m2) ||| ddMask l d) < 8192 :=
        or_lt_8192 (by omega) (ddMask_lt l d).1
      rw [getPop_eq_pop13 hlt]
      symm
      unfold TenGraph.Graph.inner
      apply card_filter_eq_pop13
      intro t
      have hrm := rowMask_testBit (c := c) (l := l) hinv (.inr d) t
      have hnot : ¬(10 + d.val < 10) := by omega
      fin_cases d <;> simpa [rowMask, vIdx, hnot] using hrm
    have hd0 : getPop (m0 ||| ddMask l 0) = (readGraph c l w).inner (.inr 0) := hd 0
    have hd1 : getPop (m1 ||| ddMask l 1) = (readGraph c l w).inner (.inr 1) := hd 1
    have hd2 : getPop (m2 ||| ddMask l 2) = (readGraph c l w).inner (.inr 2) := hd 2
    have hlow : lower (readGraph c l w) =
        (readGraph c l w).inner (.inr 0) + (readGraph c l w).inner (.inr 1) + (readGraph c l w).inner (.inr 2) := by
      simp [lower, Fin.sum_univ_three, Nat.add_assoc]
    rw [hd0, hd1, hd2]
    dsimp only
    by_cases hcond : (6 ≤ (readGraph c l w).inner (.inr 0) &&
        6 ≤ (readGraph c l w).inner (.inr 1) &&
        6 ≤ (readGraph c l w).inner (.inr 2) &&
        c.card + (readGraph c l w).inner (.inr 0) + (readGraph c l w).inner (.inr 1) +
          (readGraph c l w).inner (.inr 2) == 16 + joins l) = true
    · rw [hcond]; rfl
    · rw [Bool.not_eq_true] at hcond
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬((∀ d : Deep, 6 ≤ (readGraph c l w).inner (.inr d)) ∧
          (readGraph c l w).chords.card + lower (readGraph c l w) = 16 + joins (readGraph c l w).links ∧
          (∀ a b : Vertex, (readGraph c l w).adj a b = true →
            (readGraph c l w).common a b = if boundary a b then 1 else 2)) := by
        rintro ⟨h6, hsp, _⟩
        have hc' : (6 ≤ (readGraph c l w).inner (.inr 0) &&
            6 ≤ (readGraph c l w).inner (.inr 1) &&
            6 ≤ (readGraph c l w).inner (.inr 2) &&
            c.card + (readGraph c l w).inner (.inr 0) + (readGraph c l w).inner (.inr 1) +
              (readGraph c l w).inner (.inr 2) == 16 + joins l) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          refine ⟨⟨⟨h6 0, h6 1⟩, h6 2⟩, ?_⟩
          have hsp' : c.card + lower (readGraph c l w) = 16 + joins l := hsp
          omega
        exact Bool.false_ne_true (hcond.symm.trans hc')
      symm
      unfold accept
      exact ite_eq_right hnot
  | n + 1, k, m0, m1, m2, w, hsum, hinv => by
    unfold scanFast scan
    have hk10 : k < 10 := by omega
    have hk11 : k + 1 < 11 := by omega
    simp only [hk11, ↓reduceDIte]
    rw [finset_univ_checkAll_eq_list_all]
    congr 1
    funext q
    let n0 := if q.val.testBit 0 then m0 ||| (1 <<< k) else m0
    let n1 := if q.val.testBit 1 then m1 ||| (1 <<< k) else m1
    let n2 := if q.val.testBit 2 then m2 ||| (1 <<< k) else m2
    have hinv' : MaskInv (k + 1) n0 n1 n2 (setCell w k q) := maskInv_step hk10 hinv q
    have hpass := schedList_eq_checkAll (c := c) (l := l) hk11 hinv'
    rw [hpass]
    by_cases hpc : ((schedules c l).getD (k + 1) ∅).checkAll (test (readGraph c l (setCell w k q))) = true
    · simp only [hpc, ↓reduceIte]
      exact scanFast_eq_scan c l n (k + 1) n0 n1 n2 (setCell w k q) (by omega) hinv'
    · rw [Bool.not_eq_true] at hpc
      simp only [hpc, Bool.false_eq_true, ↓reduceIte]

@[no_expose] private def coveredFast (c : Chords) : Bool :=
  let rb := rimBaseVec c
  let cCard := c.card
  (List.finRange 8).all fun l : LowEdges =>
    if 2 ≤ joins l then
      scanFast c l cCard (joins l) rb (ddMask l 0) (ddMask l 1) (ddMask l 2) (schedVec c l)
        10 0 0 0 0 (fun _ => 0)
    else true

def smallChords : Finset Chords := insert ∅ (Finset.univ.image fun c : Chord => {c})

def covered (c : Chords) : Bool := Finset.univ.checkAll fun l : LowEdges=>
  if 2≤joins l then
    let tbl:=schedules c l
    scan c l (fun k=>tbl.getD k ∅) 10 0 (fun _=>0) else true

private theorem coveredFast_eq_covered (c : Chords) : coveredFast c = covered c := by
  unfold coveredFast covered
  rw [finset_univ_checkAll_eq_list_all]
  refine congrArg (List.finRange 8).all (funext fun l => ?_)
  dsimp only
  split_ifs
  · exact scanFast_eq_scan c l 10 0 0 0 0 (fun _ => 0) rfl
      ⟨by omega, by omega, by omega, fun i => by simp [Nat.zero_testBit]⟩
  · rfl

private theorem all_shapes_fast :
    ((∅ :: (List.finRange 20).map fun c : Chord => ({c} : Chords)).all coveredFast) = true := by
  native_decide

theorem all_shapes : smallChords.checkAll covered=true := by
  apply (Finset.checkAll_eq_true _ _).mpr
  intro c hc
  rw [← coveredFast_eq_covered]
  have hall := List.all_eq_true.mp all_shapes_fast c
  rcases Finset.mem_insert.mp hc with rfl | hmem
  · exact hall (by simp)
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hall (by simp)

theorem complete (g : Graph) (v : Valid g) (small : g.chords.card≤1) (links : 2≤joins g.links) :
    ∃p : Mount,mountGraph p=g := by
  have listed:g.chords∈smallChords:=by
    rcases Nat.eq_zero_or_pos g.chords.card with h|h
    · exact Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp h))
    · obtain ⟨c,e⟩:=Finset.card_eq_one.mp (by omega : g.chords.card=1)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,e.symm⟩))
  have each:=(Finset.checkAll_eq_true _ _).mp all_shapes g.chords listed
  have row:=(Finset.checkAll_eq_true _ _).mp each g.links (Finset.mem_univ _)
  exact search_complete g v 10 0 (fun _=>0) rfl (fun i h=>(Nat.not_lt_zero _ h).elim)
    (by simpa only [ite_eq_left links] using row)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
theorem original_five {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=10) (three : (deepSites M.diagram.center).card=3) (hm : M.diagram.m=30)
    (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (six : ∀d : Deep,6≤(neighbors M.diagram.center (deep M three d)).card) :
    ∃p : Mount,(rows p).image (Finset.image (label M P hk three))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) := by
  obtain ⟨valid,small⟩:=high_sparse M P whole hk three hm hb six
  obtain ⟨p,h⟩:=complete _ valid small (deep_links M P hk three hm hb whole)
  exact ⟨p,by rw [←mounted_faces p,h,physical_triangles M P hk three hm hb whole]⟩

end DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch
