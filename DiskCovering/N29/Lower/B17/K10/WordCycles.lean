module

public import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral
public import DiskCovering.N29.Lower.B17.ChordWalk
public import DiskCovering.N29.Lower.B17.ChordCycleData
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles
open Geometry.Basic (cross length length_vsub_swap length_vsub_triangle sqNorm vsub)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix B17Unit22.ChordWalk
open Exact.Root.IntegerDifferenceClosure
open scoped Classical

abbrev Rods := Finset (Nat × Nat)

def spread (es : Rods) (seen : Finset Nat) : Finset Nat :=
  (seen ∪ (es.filter (fun e=>e.1∈seen)).image Prod.snd) ∪
    (es.filter (fun e=>e.2∈seen)).image Prod.fst

def reach (es : Rods) (start : Nat) : Nat → Finset Nat
  | 0=>{start}
  | n+1=>spread es (reach es start n)

theorem reach_bound {p : Nat→Point} {r : ℝ} {es : Rods} (hr : 0≤r)
    (rods : ∀ e∈es,length (vsub (p e.1) (p e.2))≤r) (start : Nat) :
    ∀ n,∀ j∈reach es start n,length (vsub (p start) (p j))≤(n:ℝ)*r := by
  intro n
  induction n with
  | zero=>
    intro j h;obtain rfl:=Finset.mem_singleton.mp h
    simp [vsub,length,sqNorm]
  | succ n ih=>
    intro j h
    rcases Finset.mem_union.mp h with old|back
    · rcases Finset.mem_union.mp old with already|forward
      · have b:=ih j already;push_cast;linarith only [hr,b]
      · obtain ⟨e,m,rfl⟩:=Finset.mem_image.mp forward
        obtain ⟨used,atSource⟩:=Finset.mem_filter.mp m
        have tri:=length_vsub_triangle (p start) (p e.1) (p e.2)
        have a:=ih _ atSource;have b:=rods e used;push_cast;linarith only [tri,a,b]
    · obtain ⟨e,m,rfl⟩:=Finset.mem_image.mp back
      obtain ⟨used,atEnd⟩:=Finset.mem_filter.mp m
      have tri:=length_vsub_triangle (p start) (p e.2) (p e.1)
      have a:=ih _ atEnd;have b:=rods e used
      rw [length_vsub_swap (p e.1) (p e.2)] at b
      push_cast;linarith only [tri,a,b]

/-- The finite raw graph is counted only once per identified source anchor. -/
def cache (es : Rods) : Array (Array (Finset Nat)) :=
  Array.ofFn fun i : Fin 17=>
    let a:=reach es i.val 4
    let b:=spread es (spread es a)
    let c:=spread es (spread es b)
    #[a,b,c]

structure Move where
  start : Fin 17
  span : Nat
  path : Nat
  deriving Inhabited

def Move.stop (v : Move) : Nat := (v.start.val+v.span)%17
def numerator : Nat→Int
  | 2=>71151
  | 4=>146205
  | 6=>231570
  | _=>346988

def Move.valid (table : Array (Array (Finset Nat))) (v : Move) : Bool :=
  if v.path=2 then decide (v.span=1)
  else admissible v.span v.path && decide (v.stop∈(table.getD v.start.val #[]).getD (v.path/2-2) ∅)

def candidates : List Move := (List.finRange 17).flatMap fun i=>(List.range 8).flatMap fun d=>
  [2,4,6,8].map fun n=>⟨i,d+1,n⟩

def Move.edge (v : Move) : Exact.Root.IntegerDifferenceClosure.Edge :=
  ⟨v.start.val,v.stop,numerator v.path-1000000*((v.start.val+v.span)/17:Int)⟩

def edges (es : Rods) :=
  let table:=cache es
  (candidates.filter (Move.valid table)).map Move.edge

def result (s : Central.Classification.SeventeenCentral.SourceRods.Word) : Bool :=
  let m:=run (B:=17) 2000000 (edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s)))
  (List.finRange 17).any fun i=>decide (matrixGet 2000000 m i i<0)

def fits (table : Array (Array (Finset Nat))) : List (Nat × Nat) → Nat → Bool
  | [],_=>true
  | (d,k)::xs,start=>Move.valid table ⟨Fin.ofNat 17 start,d,k⟩ && fits table xs (start+d)

def auditSeed (xs : List (Nat × Nat)) :=
  decide (0<spanTotal xs ∧ spanTotal xs%17=0 ∧ costTotal xs<((spanTotal xs/17:Nat):ℚ))

def declared (table : Array (Array (Finset Nat))) (xs : List (Nat × Nat)) :=
  auditSeed xs && (List.finRange 17).any (fun i=>fits table xs i.val)

def named (s : Central.Classification.SeventeenCentral.SourceRods.Word) :=
  let table:=cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s))
  B17Unit22.ChordData.seeds.toList.any fun xs=>declared table xs || declared table xs.reverse


noncomputable section
attribute [local irreducible] cache in
set_option maxHeartbeats 450000 in
theorem move_bound {p : Nat→Point} {u : Nat→ℝ} {r : ℝ} {es : Rods} (L : Lift p u)
    (hr : 0≤r) (hu : r≤(upperBound:ℝ)) (rods : ∀ e∈es,length (vsub (p e.1) (p e.2))≤r)
    (v : Move) (allowed : v.valid (cache es)=true) :
    u (v.start.val+v.span)-u v.start.val≤(numerator v.path:ℝ)/1000000 := by
  by_cases two:v.path=2
  · have span:v.span=1:=of_decide_eq_true (by simpa [Move.valid,two] using allowed)
    rw [span,two];have g:=(L.gap v.start.val).2;norm_num [turnCap,numerator] at g ⊢;linarith only [g]
  · unfold Move.valid at allowed
    rw [ite_eq_right two] at allowed
    obtain ⟨s,reachOk⟩:=Bool.and_eq_true_iff.mp allowed
    obtain ⟨len,non,half,short⟩:=of_decide_eq_true s
    have row : (cache es).getD v.start.val #[] =
        #[reach es v.start.val 4, reach es v.start.val 6, reach es v.start.val 8] := by
      rw [cache,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left v.start.isLt,Option.getD_some]
      rfl
    have hit : v.stop∈((cache es).getD v.start.val #[]).getD (v.path/2-2) ∅ :=
      of_decide_eq_true reachOk
    rw [row] at hit
    have placed : v.stop∈reach es v.start.val v.path := by
      rcases len with n|n|n <;> simpa [n] using hit
    have budget:=reach_bound hr rods v.start.val v.path _ placed
    have iReduce : v.start.val%17=v.start.val:=Nat.mod_eq_of_lt v.start.isLt
    change length (vsub (p v.start.val) (p ((v.start.val+v.span)%17)))≤_ at budget
    have legs : length (vsub (Geometry.UnitDiskVoronoi.boundaryPoint (u v.start.val))
        (Geometry.UnitDiskVoronoi.boundaryPoint (u (v.start.val+v.span))))≤(v.path:ℝ)*r:=by
      rw [←L.point,←L.point,iReduce];exact budget
    have domain:=lift_span L v.start.val v.span
    have strict:(v.span:ℝ)*(turnCap:ℝ)<1-(cost v.path:ℝ):=by exact_mod_cast short
    have ge:(0:ℝ)≤cost v.path:=by exact_mod_cast non
    have le : (cost v.path:ℝ)≤1/2 := by
      have cast := (Rat.cast_le (K:=ℝ)).mpr half
      push_cast at cast
      exact cast
    have far:=Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length v.path _ _ r _ _ ge le hu domain.1
      (by linarith [domain.2]) (lt_of_le_of_lt domain.2 strict) legs (sine_margin len)
    rcases len with n|n|n <;> simpa [n,numerator,cost] using far.le

theorem shift_turns {p : Nat→Point} {u : Nat→ℝ} (L : Lift p u) (i : Nat) (k : Nat) :
    u (i+17*k)=u i+(k:ℝ) := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Nat.mul_succ,←Nat.add_assoc,L.period,ih]
    push_cast;ring

attribute [local irreducible] cache in
set_option maxHeartbeats 450000 in
theorem fits_bound {p : Nat→Point} {u : Nat→ℝ} {r : ℝ} {es : Rods} (L : Lift p u)
    (hr : 0≤r) (hu : r≤(upperBound:ℝ)) (rods : ∀ e∈es,length (vsub (p e.1) (p e.2))≤r)
    (xs : List (Nat×Nat)) (start : Nat) (h : fits (cache es) xs start=true) :
    u (start+spanTotal xs)-u start≤(costTotal xs:ℝ) := by
  induction xs generalizing start with
  | nil=>simp [spanTotal,costTotal]
  | cons pair xs ih=>
    obtain ⟨d,k⟩:=pair
    obtain ⟨ok,rest⟩:=Bool.and_eq_true_iff.mp h
    let v : Move:=⟨Fin.ofNat 17 start,d,k⟩
    have head:=move_bound L hr hu rods v ok
    change u (start%17+d)-u (start%17)≤(numerator k:ℝ)/1000000 at head
    have many:=shift_turns L (start%17+d) (start/17)
    have first:=shift_turns L (start%17) (start/17)
    have split:start%17+17*(start/17)=start:=Nat.mod_add_div start 17
    rw [split] at first
    rw [show start%17+d+17*(start/17)=start+d by omega] at many
    have tail:=ih (start+d) rest
    have fee : (numerator k:ℝ)/1000000=(cost k:ℝ):=by
      by_cases two:k=2
      · norm_num [two,numerator,cost]
      · have next : v.valid (cache es)=true := ok
        unfold Move.valid at next
        have different : v.path≠2 := two
        rw [ite_eq_right different] at next
        have adm : admissible d k=true := (Bool.and_eq_true_iff.mp next).1
        rcases (of_decide_eq_true adm).1 with hh|hh|hh <;> norm_num [hh,numerator,cost]
    rw [fee] at head
    simp only [spanTotal,List.map_cons,List.sum_cons,←Nat.add_assoc,
      costTotal,Rat.cast_add] at tail ⊢
    linarith only [head,first,many,tail]

theorem no_named {p : Nat→Point} {g : Fin 17→ℝ} {r : ℝ} {s : Central.Classification.SeventeenCentral.SourceRods.Word}
    (winds : PhysicalGaps p g) (hr : 0≤r) (hu : r≤(upperBound:ℝ))
    (paid : ∀ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s),length (vsub (p e.1) (p e.2))≤r) :
    named s=false := by
  obtain ⟨u,L⟩:=lift_of_gaps winds
  let table:=cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s))
  have lost (xs : List (Nat×Nat)) : declared table xs=false:=by
    cases h:declared table xs with
    | false=>rfl
    | true=>
      obtain ⟨ok,yes⟩:=Bool.and_eq_true_iff.mp h
      obtain ⟨_,div,price⟩:=of_decide_eq_true ok
      obtain ⟨i,_,path⟩:=List.any_eq_true.mp yes
      have upper:=fits_bound L hr hu paid xs i.val path
      have turn:=shift_turns L i.val (spanTotal xs/17)
      rw [show 17*(spanTotal xs/17)=spanTotal xs by omega] at turn
      have cash : (costTotal xs:ℝ)<((spanTotal xs/17:Nat):ℝ):=by exact_mod_cast price
      linarith only [upper,turn,cash]
  cases h:named s with
  | false=>rfl
  | true=>
    obtain ⟨xs,_,ok⟩:=List.any_eq_true.mp h
    change declared table xs || declared table xs.reverse=true at ok
    simp [lost] at ok


theorem edge_bound {p : Nat→Point} {u : Nat→ℝ} {r : ℝ} {es : Rods} (L : Lift p u)
    (hr : 0≤r) (hu : r≤(upperBound:ℝ)) (paid : ∀ e∈es,length (vsub (p e.1) (p e.2))≤r)
    (e : Exact.Root.IntegerDifferenceClosure.Edge) (hit : e∈edges es) : 1000000*u e.target-1000000*u e.source≤(e.weight:ℝ):=by
    obtain ⟨v,mem,rfl⟩:=List.mem_map.mp hit
    obtain ⟨source,ok⟩:=List.mem_filter.mp mem
    have bd:=move_bound L hr hu paid v ok
    obtain ⟨i,_,d⟩:=List.mem_flatMap.mp source
    obtain ⟨k,kr,h⟩:=List.mem_flatMap.mp d
    obtain ⟨n,_,eq⟩:=List.mem_map.mp h
    subst v
    have short:=List.mem_range.mp kr
    let a:=i.val+(k+1)
    have small:a<34:=by dsimp [a];have bi:=i.isLt;omega
    have period : u a=u (a%17)+((a/17:Nat):ℝ):=by
      by_cases cross:a<17
      · rw [Nat.mod_eq_of_lt cross,Nat.div_eq_of_lt cross];simp
      · have eq:a%17+17=a:=by omega
        have div:a/17=1:=by omega
        have step := L.period (a%17)
        rw [eq] at step
        simpa only [div,Nat.cast_one] using step
    change u a-u i.val≤(numerator n:ℝ)/1000000 at bd
    change 1000000*u (a%17)-1000000*u i.val≤((numerator n-1000000*((a/17:Nat):Int):Int):ℝ)
    rw [period] at bd
    norm_num only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    linarith only [bd]

theorem no_cycle {p : Nat→Point} {g : Fin 17→ℝ} {r : ℝ} {s : Central.Classification.SeventeenCentral.SourceRods.Word}
    (winds : PhysicalGaps p g) (hr : 0≤r) (hu : r≤(upperBound:ℝ))
    (paid : ∀ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s),length (vsub (p e.1) (p e.2))≤r) :
    result s=false := by
  obtain ⟨u,L⟩:=lift_of_gaps winds
  let scaled:=fun i=>1000000*u i
  have top (i j : Fin 17) : scaled j.val-scaled i.val≤(2000000:Int):=by
    have lo:=(lift_span L 0 i.val).1
    have hi:=(lift_span L 0 j.val).2
    have n: (j.val:ℝ)≤17:=by exact_mod_cast j.isLt.le
    simp only [zero_add] at lo hi
    norm_num [scaled,turnCap] at hi ⊢
    linarith only [lo,hi,n]
  let es:=Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s)
  have payments (e : Exact.Root.IntegerDifferenceClosure.Edge) (hit : e∈edges es) : scaled e.target-scaled e.source≤(e.weight:ℝ):=
    edge_bound L hr hu paid e hit
  have closed:=Exact.Root.IntegerDifferenceClosure.sound (B:=17) 2000000 (edges es) scaled top payments
  cases yes:result s with
  | false=>rfl
  | true=>
    obtain ⟨i,_,bad⟩:=List.any_eq_true.mp yes
    have bound:=closed i i
    rw [sub_self] at bound
    have wrong : (matrixGet 2000000 (run (B:=17) 2000000 (edges es)) i i:ℝ)<0:=by
      exact_mod_cast of_decide_eq_true bad
    exact (not_lt_of_ge bound wrong).elim
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles
