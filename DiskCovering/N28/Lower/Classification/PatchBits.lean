module

public import DiskCovering.N28.Lower.Classification.PatchSearch
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The bit masks estimate which edge has the fewest available third vertices.
The correctness proof checks the chosen edge's actual incidence deficit,
and checks each new original triangle explicitly on the three affected edges. -/

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast
open scoped BigOperators

variable {v : Nat}
abbrev Tile (v : Nat) := Finset (Fin v)
def code (f : (Tile v)) := ∑ i ∈ f, Nat.choose i.val ((f.filter (fun j => j < i)).card + 1)
def bit (f : (Tile v)) := (1:Nat) <<< code f
def blocks (l : List (Tile v)) := l.foldl (fun m f=>m ||| bit f) 0

structure Cell (v : Nat) where
  edge : (Tile v)
  flag : Nat
  options : List (Tile v)
  flags : Nat
  cap : Nat
structure Step (v : Nat) where
  face : (Tile v)
  flag : Nat
  borders : List (Cell v)
structure Rim (v : Nat) where
  cell : (Cell v)
  steps : List (Step v)
structure Plan (v : Nat) where
  all : List (Step v)
  rim : List (Rim v)
  waiting : Nat
  free : Nat
  triangular : Bool

def incidenceSet (s : Space (Tile v) (Tile v)) (f : Tile v) :=
  s.edges.toFinset.filter fun e=>s.incident e f=true

def build (s : Space (Tile v) (Tile v)) : (Plan v) :=
  let cells:=s.edges.map fun e=>
    let l:=s.faces.filter (s.incident e)
    Cell.mk e (bit e) l (blocks l) (s.cap e)
  let steps:=s.faces.map fun f=>Step.mk f (bit f) (cells.filter (fun c=>s.incident c.edge f))
  let rim:=cells.map fun c=>Rim.mk c (steps.filter (fun v=>s.incident c.edge v.face))
  ⟨steps,rim,blocks ((cells.filter (fun c=>s.rim c.edge)).map Cell.edge),blocks s.faces,
    s.faces.all (fun f=>decide ((incidenceSet s f).card≤3))⟩

structure Hint where
  wait : Nat
  free : Nat
def clear (x cut : Nat) := x ^^^ (x &&& cut)
def after (h : Hint) (s : (Step v)) : Hint :=
  s.borders.foldl (fun out c=>
    let t:=c.flag
    ⟨out.wait ^^^ t,if out.wait &&& t != 0 then clear out.free c.flags else out.free⟩)
    ⟨h.wait,clear h.free s.flag⟩
def pop : Nat→Nat→Nat
  | 0,_ => 0
  | n+1,m => if m=0 then 0 else 1+pop n (m &&& (m-1))
def pick (p : (Plan v)) (h : Hint) : Option (Rim v) :=
  let result:=p.rim.foldl (fun (best : Option (Rim v)×Nat) c=>
    if best.2=0 ∨ h.wait &&& c.cell.flag=0 then best else
    let n:=pop 11 (h.free &&& c.cell.flags)
    if n<best.2 then (some c,n) else best) (none,12)
  result.1

def active (s : Space (Tile v) (Tile v)) (X : Finset (Tile v)) (e : (Tile v)) :=
  (s.rim e || decide (0<(s.atEdge X e).card)) && decide ((s.atEdge X e).card<s.cap e)
def legal (s : Space (Tile v) (Tile v)) (X : Finset (Tile v)) (m : (Step v)) :=
  decide (m.face∉X) && s.allowed (insert m.face X) &&
    m.borders.all (fun c=>decide ((s.atEdge X c.edge).card<c.cap))
def grow (s : Space (Tile v) (Tile v)) (p : (Plan v)) (h : Hint) (X : Finset (Tile v)) :=
  match pick p h with
  | some c => if active s X c.cell.edge then c.steps else p.all
  | none => p.all

/-- Each remaining triangular face can pay at most three distinct open edges.
The masks merely suggest which edges to inspect.  Before a subtree is
discarded, their actual incidences and their distinct count are checked. -/
def suspects (p : Plan v) (h : Hint) (n : Nat) :=
  (((p.rim.filter fun r=>h.wait &&& r.cell.flag != 0).take (3*n+1)).map
    (fun r=>r.cell.edge))

def shortage (s : Space (Tile v) (Tile v)) (p : Plan v) (h : Hint)
    (Y : Finset (Tile v)) (n : Nat) : Bool :=
  if n>4 || !p.triangular || pop (3*n+1) h.wait ≤ 3*n then false else
    let l:=suspects p h n
    decide (3*n<l.toFinset.card) && l.all (active s Y)

private theorem paid (s : Space (Tile v) (Tile v)) {X Y : Finset (Tile v)} {n : Nat}
    (R : s.Represents X) (sub : Y⊆X) (eqn : Y.card+n=X.card) (h : Hint) :
    shortage s (build s) h Y n=false := by
  unfold shortage
  split
  · rfl
  · rename_i payable
    have degree : (build s).triangular=true := by
      cases eq : (build s).triangular with
      | false => exact False.elim (payable (by simp [eq]))
      | true => rfl
    let l:=suspects (build s) h n
    by_contra bad
    change ¬ (decide (3*n<l.toFinset.card) && l.all (active s Y))=false at bad
    have both : (decide (3*n<l.toFinset.card) && l.all (active s Y))=true := by
      cases eq : (decide (3*n<l.toFinset.card) && l.all (active s Y)) with
      | false => exact False.elim (bad eq)
      | true => rfl
    obtain ⟨excess,openEdges⟩:=Bool.and_eq_true_iff.mp both
    have available {e : Tile v} (mem : e∈l.toFinset) : e∈s.edges := by
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mem)
      obtain ⟨cell,hc,rfl⟩:=List.mem_map.mp (List.mem_filter.mp (List.mem_of_mem_take hr)).1
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp hc
      exact he
    have covered : l.toFinset⊆(X \ Y).biUnion (incidenceSet s) := by
      intro e mem
      have he:=available mem
      obtain ⟨met,below⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp openEdges e (List.mem_toFinset.mp mem))
      have smaller : s.atEdge Y e⊆s.atEdge X e := by
        intro f hf
        obtain ⟨inY,hit⟩:=Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨sub inY,hit⟩
      have full:=R.exact_count e he ((Bool.or_eq_true_iff.mp met).imp id
        (fun hit=>(of_decide_eq_true hit).trans_le (Finset.card_le_card smaller)))
      have lt : (s.atEdge Y e).card<(s.atEdge X e).card := by
        rw [full]
        exact of_decide_eq_true below
      obtain ⟨f,hf,missing⟩:=Finset.exists_mem_notMem_of_card_lt_card lt
      obtain ⟨inX,hit⟩:=Finset.mem_filter.mp hf
      exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_sdiff.mpr ⟨inX,fun hy=>
        missing (Finset.mem_filter.mpr ⟨hy,hit⟩)⟩,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hit⟩⟩
    have cost:=Finset.card_biUnion_le_card_mul (X \ Y) (incidenceSet s) 3
      (fun f hf=>of_decide_eq_true (List.all_eq_true.mp degree f (R.listed f (Finset.mem_sdiff.mp hf).1)))
    have bound:=(Finset.card_le_card covered).trans cost
    rw [Finset.card_sdiff_of_subset sub] at bound
    have := of_decide_eq_true excess
    omega

def run (s : Space (Tile v) (Tile v)) (p : (Plan v)) (finish : Finset (Tile v)→Bool) :
    Nat→Finset (Tile v)→Hint→Bool
  | 0,X,h => shortage s p h X 0 || finish X
  | n+1,X,h => shortage s p h X (n+1) || (grow s p h X).all (fun m=>!legal s X m || run s p finish n (insert m.face X) (after h m))

private theorem picked (p : (Plan v)) (h : Hint) {r : (Rim v)} (eq : pick p h=some r) : r∈p.rim := by
  let upd:=fun (best : Option (Rim v)×Nat) (c : (Rim v))=>
    if best.2=0 ∨ h.wait &&& c.cell.flag=0 then best else
    let n:=pop 11 (h.free &&& c.cell.flags)
    if n<best.2 then (some c,n) else best
  have one (l : List (Rim v)) (seed : Option (Rim v)×Nat) (hm : (l.foldl upd seed).1=some r) : r∈l ∨ seed.1=some r := by
    induction l generalizing seed with
    | nil => exact Or.inr hm
    | cons c l ih =>
      rcases ih (upd seed c) hm with hh|new
      · exact Or.inl (List.mem_cons_of_mem _ hh)
      · dsimp [upd] at new
        split at new
        · exact Or.inr new
        · split at new
          · exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj new).symm))
          · exact Or.inr new
  exact (one p.rim (none,12) eq).resolve_right (by simp)

private theorem data (s : Space (Tile v) (Tile v)) (m : (Step v)) (hm : m∈(build s).all) :
    (∀ c∈m.borders,c.edge∈s.edges ∧ s.incident c.edge m.face=true ∧ c.cap=s.cap c.edge) := by
  obtain ⟨f,_,rfl⟩:=List.mem_map.mp hm
  intro c hc
  obtain ⟨hc,inc⟩:=List.mem_filter.mp hc
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hc
  exact ⟨he,inc,rfl⟩

private theorem honest (s : Space (Tile v) (Tile v)) {X Y : Finset (Tile v)} (R : s.Represents X) (hY : Y⊆X)
    {m : (Step v)} (hm : m∈(build s).all) (mem : m.face∈X) (ne : m.face∉Y) : legal s Y m=true := by
  simp only [legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨ne,R.allowed _ (Finset.insert_subset_iff.mpr ⟨mem,hY⟩)⟩,fun c hc=>?_⟩
  obtain ⟨edge,inc,cap⟩:=data s m hm c hc
  rw [cap]
  have sub : s.atEdge Y c.edge⊆s.atEdge X c.edge := by
    intro f hf; obtain ⟨mem,hi⟩:=Finset.mem_filter.mp hf; exact Finset.mem_filter.mpr ⟨hY mem,hi⟩
  have full : m.face ∈ s.atEdge X c.edge := Finset.mem_filter.mpr ⟨mem, inc⟩
  have strict : s.atEdge Y c.edge⊂s.atEdge X c.edge:=Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun eq => ne (Finset.mem_filter.mp (eq.symm ▸ full)).1⟩
  exact (Finset.card_lt_card strict).trans_le (R.limit _ edge)

private theorem next (s : Space (Tile v) (Tile v)) {X Y : Finset (Tile v)} (R : s.Represents X) (hY : Y⊆X)
    (less : Y.card<X.card) (hint : Hint) :
    ∃ m∈grow s (build s) hint Y,m∈(build s).all ∧ m.face∈X ∧ m.face∉Y := by
  let P:=build s
  have free {f : (Tile v)} (hf : f∈X) : ∃ m∈P.all,m.face=f := by
    apply Exists.intro _
    exact ⟨List.mem_map.mpr ⟨f,R.listed f hf,rfl⟩,rfl⟩
  have fallback : ∃ m∈P.all,m∈P.all ∧ m.face∈X ∧ m.face∉Y := by
    obtain ⟨f,hf,hn⟩:=Finset.exists_mem_notMem_of_card_lt_card less
    obtain ⟨m,hm,rfl⟩:=free hf
    exact ⟨m,hm,hm,hf,hn⟩
  change ∃ m ∈ grow s P hint Y, m ∈ P.all ∧ m.face ∈ X ∧ m.face ∉ Y
  cases pickEq : pick P hint with
  | none => simpa only [grow,pickEq] using fallback
  | some c =>
    by_cases use : active s Y c.cell.edge=true
    · have rc:=picked P hint pickEq
      obtain ⟨cell,hc,eq⟩:=List.mem_map.mp rc
      obtain rfl:=eq
      obtain ⟨e,he,eq⟩:=List.mem_map.mp hc
      obtain rfl:=eq
      obtain ⟨met,below⟩:=Bool.and_eq_true_iff.mp use
      have sub : s.atEdge Y e⊆s.atEdge X e:=by intro q h; obtain ⟨a,b⟩:=Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hY a,b⟩
      have exactC:=R.exact_count e he ((Bool.or_eq_true_iff.mp met).imp id
        (fun present=>(of_decide_eq_true present).trans_le (Finset.card_le_card sub)))
      have lt : (s.atEdge Y e).card<(s.atEdge X e).card:=by rw [exactC]; exact of_decide_eq_true below
      obtain ⟨f,hf,absent⟩:=Finset.exists_mem_notMem_of_card_lt_card lt
      obtain ⟨inX,touches⟩:=Finset.mem_filter.mp hf
      obtain ⟨m,hm,rfl⟩:=free inX
      refine ⟨m,?_,hm,inX,fun h=>absent (Finset.mem_filter.mpr ⟨h,touches⟩)⟩
      simp only [grow,pickEq,use,ite_true]
      exact List.mem_filter.mpr ⟨hm,touches⟩
    · simpa only [grow,pickEq,use,Bool.false_eq_true,ite_false] using fallback

theorem sound (s : Space (Tile v) (Tile v)) {X : Finset (Tile v)} (R : s.Represents X) (finish : Finset (Tile v)→Bool)
    (h : run s (build s) finish X.card ∅ ⟨(build s).waiting,(build s).free⟩=true) : finish X=true := by
  have aux (n : Nat) (Y : Finset (Tile v)) (hint : Hint) (hy : Y⊆X) (count : Y.card+n=X.card)
      (checked : run s (build s) finish n Y hint=true) : finish X=true := by
    induction n generalizing Y hint with
    | zero =>
      rw [run,paid s R hy count hint,Bool.false_or] at checked
      obtain rfl:=Finset.eq_of_subset_of_card_le hy (by omega)
      exact checked
    | succ n ih =>
      rw [run,paid s R hy count hint,Bool.false_or] at checked
      obtain ⟨m,hm,orig,hx,hn⟩:=next s R hy (by omega) hint
      have leg:=honest s R hy orig hx hn
      have good:=List.all_eq_true.mp checked m hm
      rw [leg,Bool.not_true,Bool.false_or] at good
      exact ih _ _ (Finset.insert_subset_iff.mpr ⟨hx,hy⟩) (by rw [Finset.card_insert_of_notMem hn]; omega) good
  exact aux _ _ _ (Finset.empty_subset _) (by simp) h

end DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast
