module

public import DiskCovering.N30.Lower.B18.K10.Marked.Cases
public import DiskCovering.N30.Lower.B18.K10.Marked.Bill
public import DiskCovering.N30.Lower.B18.K10.Marked.Angle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedWords
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Ears.B18Actual.TenEarCenterGate DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels
open scoped BigOperators

/-- A word in the measured 414/1935 cut classes, with the actual skipped offset. -/
def accepted (wide : Bool) (w : Cut) := match w.steps with
  | 0::tail=>decide (tail.length=9 ∧ (∀d∈tail,d=1 ∨ d=2 ∨ d=3) ∧ (0::tail).sum=18 ∧
      (0::tail).count 3≤(if wide then 3 else 2) ∧ w.ear<10 ∧ w.offset<(0::tail).getD w.ear 0-1) && DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.near wide w
  | _=>false

theorem enters (wide : Bool) (w : Cut) (ok : accepted wide w=true) : w∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide:=by
  cases w with
  | mk list ear off=>
    cases list with
    | nil=>simp [accepted] at ok
    | cons a tail=>
      cases a with
      | succ a=>simp [accepted] at ok
      | zero=>
        obtain ⟨basic,near⟩:=Bool.and_eq_true_iff.mp ok
        obtain ⟨len,letters,mass,triples,place,offset⟩:=of_decide_eq_true basic
        exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word_of_original wide tail len letters mass triples ear off place offset near

abbrev benefit:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedAngle.benefit

abbrev Detail := List Nat × Nat × Nat
def cmpOptDetail : Option Detail → Option Detail → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2 b.2.2)

structure Profile where
  zeros : List (Fin 10)
  gain : Nat
  score : Nat
  narrow : Bool
  broad : Bool
  tail : Option Detail
  deriving DecidableEq, Inhabited

instance : Ord Profile where
  compare a b :=
    compare a.zeros b.zeros |>.then (compare a.gain b.gain) |>.then (compare a.score b.score)
      |>.then (compare a.narrow b.narrow) |>.then (compare a.broad b.broad) |>.then (cmpOptDetail a.tail b.tail)

def zeroList (W : Word) := (List.finRange 10).filter (fun s=>W.width s==0)
theorem zero_iff (W : Word) (s : Fin 10) : s∈zeroList W ↔ W.width s=0:=by simp [zeroList]

def both (r : Fans.B18Actual.FanChart.Ring) (wide : Bool) := match zeroList (Fans.B18Actual.FanChart.word r),r.ear with
  | [s],some (i,k)=>[false,true].all (fun rev=>accepted wide (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.reading (Fans.B18Actual.FanChart.word r) s rev (Fin.ofNat 10 i) k))
  | _,_=>false

def describe (r : Fans.B18Actual.FanChart.Ring) : Profile:=
  let W:=Fans.B18Actual.FanChart.word r
  let Z:=zeroList W
  let score:=Degrees.B18Actual.TenDegreeScore.score W
  let last:=if Z.length=2 ∧ score≤8010 then r.ear.map (fun (i,k)=>(r.steps,i,k)) else none
  ⟨Z,DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedAngle.read r,score,both r false,both r true,last⟩

def compressed {α : Type} [DecidableEq α] (xs : List α) : List α :=
  xs.foldr (fun a acc=>if acc.head?=some a then acc else a::acc) []

theorem present {α : Type} [DecidableEq α] {v : α} {xs : List α} (used : v∈xs) : v∈compressed xs:=by
  induction xs with
  | nil=>simp at used
  | cons a rest ih=>
    change v∈(if (compressed rest).head?=some a then compressed rest else a::compressed rest)
    split
    next same=>
      rcases List.mem_cons.mp used with eq|old
      · subst v
        cases h:compressed rest with
        | nil=>simp [h] at same
        | cons x tail=>simp [h] at same;subst x;simp
      · exact ih old
    next _=>
      rcases List.mem_cons.mp used with eq|old
      · simp [eq]
      · exact List.mem_cons_of_mem _ (ih old)

/-- Compress after each owner width. This bounds the working list by the
number of distinct physical price profiles and the largest fixed-width group. -/
def block (p : List Nat) := ((Scalar.B18Actual.TenScalarDomain.tags p).filterMap (fun t=>t.map fun (i,k)=>describe ⟨p,some (i,k)⟩))
def combine (a b : List Profile) := compressed ((a++b).mergeSort (fun x y=>compare x y != .gt))
theorem in_combine (x : Profile) (a b : List Profile) (h : x∈a ∨ x∈b) : x∈combine a b:=
  present ((List.mergeSort_perm _ _).mem_iff.mpr (List.mem_append.mpr h))

/-- Subdivide the outer grammar by the first four physical widths before merging
equivalent angular and price profiles. No input keys are stored in the module. -/
def gather : Nat→Nat→List Nat→List Profile
  | 0,k,p=>if k=0 ∧ 0∈p then block p else []
  | n+1,k,p=>if 3*(n+1)<k then [] else
    (List.range (min 3 k+1)).foldl (fun acc d=>combine acc (gather n (k-d) (p++[d]))) []
theorem accum {α : Type} (value : Profile) (xs : List α) (f : α→List Profile) (acc : List Profile)
    (h : value∈acc ∨ ∃x∈xs,value∈f x) : value∈xs.foldl (fun list d=>combine list (f d)) acc:=by
  induction xs generalizing acc with
  | nil=>simpa using h
  | cons a rest ih=>
    apply ih
    rcases h with old|⟨u,on,hp⟩
    · exact Or.inl (in_combine _ _ _ (Or.inl old))
    · rcases List.mem_cons.mp on with rfl|tail
      · exact Or.inl (in_combine _ _ _ (Or.inr hp))
      · exact Or.inr ⟨u,tail,hp⟩

theorem sum_le (p : List Nat) (small : ∀d∈p,d≤3) : p.sum≤3*p.length:=by
  induction p with
  | nil=>simp
  | cons d ds ih=>
    have h:=small d (by simp)
    have t:=ih (fun i k=>small i (List.mem_cons_of_mem _ k))
    simp only [List.sum_cons,List.length_cons];omega

theorem gather_mem (outside rest : List Nat) (k : Nat) (mass : rest.sum=k)
    (small : ∀d∈rest,d≤3) (z : 0∈outside++rest) (i j : Nat)
    (slot : some (i,j)∈Scalar.B18Actual.TenScalarDomain.tags (outside++rest)) :
    describe ⟨outside++rest,some (i,j)⟩∈gather rest.length k outside:=by
  induction rest generalizing outside k with
  | nil=>
    have h:k=0:=by simpa using mass.symm
    subst k
    simp only [List.append_nil,List.length_nil,List.sum_nil] at *
    rw [gather.eq_1,ite_eq_left ⟨rfl,z⟩]
    exact List.mem_filterMap.mpr ⟨some (i,j),slot,rfl⟩
  | cons d ds ih=>
    have left:=small d (by simp)
    have sub:=sum_le (d::ds) small
    rw [mass] at sub
    have room : ¬3*(ds.length+1)<k:=by simp only [List.length_cons] at sub;omega
    have add:=mass
    simp only [List.sum_cons] at add
    rw [List.length_cons,gather.eq_2,ite_eq_right room]
    apply accum _ _ _ _ (Or.inr ?_)
    refine ⟨d,List.mem_range.mpr (by omega),?_⟩
    have eq:(outside++[d])++ds=outside++d::ds:=by simp
    simpa only [eq] using ih (outside++[d]) (k-d) (by omega) (fun v h=>small v (List.mem_cons_of_mem _ h))
      (by simpa only [eq] using z) (by simpa only [eq] using slot)

end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedWords
