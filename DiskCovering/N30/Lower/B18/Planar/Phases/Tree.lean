module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Rods
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree
open Root (upperRadius upperRadiusQ)

open DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines Four.B18Actual.FourCircle
open scoped BigOperators

abbrev Context := Array Window
structure Leaf where
  lines : Array Nat
  dual : Array Int
  deriving Inhabited

inductive Tree where
  | leaf (l : Leaf)
  | fork (arc : Chord) (t : Int) (left right : Tree)
  deriving Inhabited

def choice (pool : Array Line) (l : Leaf) (a : Chord) := pool.getD (l.lines.getD a.val pool.size) default
def signed (l : Leaf) (n : Nat) : ℚ := (l.dual.getD n 0:ℚ)*(DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit:ℚ)/10^9

def threshold (pool : Array Line) (g : Chord→Nat) (ctx : Context) (l : Leaf) :=
  let c:=coefficients g (choice pool l) (fun i : Fin ctx.size => ctx[i]) (fun i=>signed l i.val)
  (((List.finRange 18).map c).mergeSort (fun a b=>decide (a≤b))).getD 14 0

def leafOK (pool : Array Line) (g : Chord→Nat) (M : Matrix) (ctx : Context) (l : Leaf) :=
  let q:=choice pool l
  decide (l.lines.size=153 ∧ l.dual.size=ctx.size) &&
    (List.finRange 153).all (fun a=>g a==0 || decide (l.lines.getD a.val pool.size<pool.size ∧
      (q a).lo≤lower M a ∧ upper M a≤(q a).hi)) &&
    decide ((DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit:ℚ)*upperRadiusQ^2<
      DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines.floor g q (fun i : Fin ctx.size => ctx[i]) (fun i=>signed l i.val) (threshold pool g ctx l))

def check (pool : Array Line) (g : Chord→Nat) : Tree→Matrix→Context→Bool
  | .leaf l,M,ctx=>leafOK pool g M ctx l
  | .fork a t left right,M,ctx=>
    let l:Window:=⟨a,lower M a,t⟩
    let h:Window:=⟨a,t,upper M a⟩
    check pool g left (add M l) (ctx.push l) && check pool g right (add M h) (ctx.push h)

def natural (t : String) := (t.splitOn " ").map (fun s=>s.toNat?.getD 0)
def integer (t : String) := if t.isEmpty then [] else (t.splitOn " ").map (fun s=>s.toInt?.getD 0)
def leaf (lines dual : String) : Tree := .leaf ⟨(natural lines).toArray,(integer dual).toArray⟩

noncomputable section
def Supported (q : Line) := ∀t : ℝ,(tick q.lo:ℝ)≤t → t≤(tick q.hi:ℝ) →
    (m q:ℝ)*t+(b q:ℝ)≤Energy.Graph.RoundedSchurAngles.energy 1 t

theorem at_leaf (pool : Array Line) (known : ∀i : Fin pool.size,Supported pool[i]) (g : Chord→Nat)
    (M : Matrix) (ctx : Context) (l : Leaf) (pass : leafOK pool g M ctx l=true)
    (x : Fin 18→ℝ) (ok : valid x M) (within : ∀i : Fin ctx.size,holds x ctx[i])
    (nonneg : ∀i,0≤gaps x i) (cap : ∀i,gaps x i≤(Four.B18Actual.FourAngle.gapCap:ℝ)) :
    (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a) := by
  obtain ⟨left,fee⟩:=Bool.and_eq_true_iff.mp pass
  have arcs:=(Bool.and_eq_true_iff.mp left).2
  let q:=choice pool l
  have sound (a : Chord) (nonzero : 0<g a) :
      (m (q a):ℝ)*time x a+(b (q a):ℝ)≤Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
    have checked:=List.all_eq_true.mp arcs a (List.mem_finRange a)
    have live : g a≠0:=Nat.ne_of_gt nonzero
    simp only [show (g a==0)=false by simp [live],Bool.false_or] at checked
    obtain ⟨idx,lo,hi⟩:=of_decide_eq_true checked
    have line : Supported (q a):=by
      let k : Fin pool.size := ⟨l.lines.getD a.val pool.size, idx⟩
      have s := known k
      have hget : pool.getD k.val default = pool[k] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem k.isLt]; rfl
      change Supported (pool.getD k.val default)
      rw [hget]; exact s
    obtain ⟨h1,h2⟩:=window x M ok a
    dsimp only at h1 h2
    have loR : ((q a).lo : ℝ)≤(lower M a:ℝ):=by exact_mod_cast lo
    have hiR : (upper M a:ℝ)≤((q a).hi:ℝ):=by exact_mod_cast hi
    apply line
    · dsimp [tick];push_cast;linarith only [h1,loR]
    · dsimp [tick];push_cast;linarith only [h2,hiR]
  have positive : (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<
      (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines.floor g q (fun i : Fin ctx.size => ctx[i]) (fun i=>signed l i.val) (threshold pool g ctx l):ℝ):= by
    unfold upperRadius; exact_mod_cast (of_decide_eq_true fee)
  exact positive.trans_le (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines.lower g q _ _ _ x within nonneg cap sound)

theorem context_push (ctx : Context) (x : Fin 18→ℝ) (s : Window) (h : holds x s)
    (prev : ∀i : Fin ctx.size,holds x ctx[i]) (i : Fin (ctx.push s).size) : holds x (ctx.push s)[i] := by
  by_cases old : i.val<ctx.size
  · change holds x (ctx.push s)[i.val]
    rw [Array.getElem_push_lt old]
    exact prev ⟨i.val,old⟩
  · have last : i.val=ctx.size:=by have hi:=i.isLt;simp at hi;omega
    change holds x (ctx.push s)[i.val]
    simp [Array.getElem_push,last,h]

theorem sound (pool : Array Line) (known : ∀i : Fin pool.size,Supported pool[i]) (g : Chord→Nat)
    (tree : Tree) (M : Matrix) (ctx : Context) (pass : check pool g tree M ctx=true)
    (x : Fin 18→ℝ) (ok : valid x M) (within : ∀i : Fin ctx.size,holds x ctx[i])
    (nonneg : ∀i,0≤gaps x i) (cap : ∀i,gaps x i≤(Four.B18Actual.FourAngle.gapCap:ℝ)) :
    (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a) := by
  induction tree generalizing M ctx with
  | leaf l=>exact at_leaf pool known g M ctx l pass x ok within nonneg cap
  | fork a t left right ih ih'=>
    obtain ⟨one,two⟩:=Bool.and_eq_true_iff.mp pass
    rcases cut_cases x M ok a t with real|real
    · exact ih _ _ one (add_sound x M ok _ real) (context_push ctx x _ real within)
    · exact ih' _ _ two (add_sound x M ok _ real) (context_push ctx x _ real within)

end

structure Network where
  rows : List (List Nat)
  weights : List Nat
  tree : Tree

def paid (pool : Array Line) (v : Network) :=
  let es:=DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.original v.rows v.weights
  let tbl:=DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.conductTable es
  decide (K9.Shell.Unequal.B18Actual.NineUnequal.coeff es≤DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit) &&
    check pool (fun a => tbl.getD a.val 0) v.tree start #[]

noncomputable section

theorem excludes (pool : Array Line) (known : ∀i : Fin pool.size,Supported pool[i]) (v : Network)
    (pass : paid pool v=true) {r : ℝ} (F : Lenses.B18Actual.LensWindows.Frame r v.rows) (zero : 0≤r) (cap : r≤upperRadius) : False := by
  obtain ⟨sum,tree⟩:=Bool.and_eq_true_iff.mp pass
  have upper:=DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.energy F v.weights (of_decide_eq_true sum) zero cap
  have ceiling (i : Fin 18) : gaps F.phase i≤(Four.B18Actual.FourAngle.gapCap:ℝ):=(F.maximum i).trans (by
    norm_num [Four.B18Actual.FourAngle.gapCap,Classification.OwnerWindows.maxTurn])
  have lower:=sound pool known _ v.tree _ _ tree F.phase (start_sound F.phase F.positive F.maximum)
    (fun i=>Fin.elim0 i) F.positive ceiling
  exact (not_lt_of_ge upper) lower

end

def readTreeCS : Nat → Exact.Certificate.CompactStream.Reader Tree
  | 0 => fun _ => none
  | fuel + 1 => fun c => do
    let (tag, c) ← Exact.Certificate.CompactStream.readNat c
    if tag == 0 then
      let (lines, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat c
      let (dual, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt c
      return (.leaf ⟨lines, dual⟩, c)
    else
      let (a, c) ← Exact.Certificate.CompactStream.readNat c
      let (t, c) ← Exact.Certificate.CompactStream.readInt c
      let (l, c) ← readTreeCS fuel c
      let (r, c) ← readTreeCS fuel c
      return (.fork (Fin.ofNat 153 a) t l r, c)

def decodeTreeCS (p : Exact.Certificate.CompactStream.Payload) : Tree :=
  (Exact.Certificate.CompactStream.parse p (readTreeCS (p.size + 1))).getD (.leaf ⟨#[], #[]⟩)

end DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree
