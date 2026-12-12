module

public import DiskCovering.N30.Lower.B18.K9.Shell.Chart
public import DiskCovering.N30.Lower.B18.K10.FaceMap
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.SparseStars

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource
open scoped Fin.NatCast

structure Input where
  digits : List Nat
  mark : Nat
  offset : Nat
  deriving Inhabited, DecidableEq

structure Price where
  shift : Fin 9
  back : Bool
  weights : Array Nat
  diagonal : Array Int
  deriving Inhabited

def width (k : Input) (i : Fin 9) := k.digits.getD i.val 0
def cut (k : Input) := neutral k.mark k.offset
def physicalRows (k : Input) := sourceFor 2 3 (cut k) (width k)
def ports (i : Nat) := i=0 ∨ i=2 ∨ i=5
instance (i : Nat) : Decidable (ports i) := by unfold ports;infer_instance

def admissible (k : Input) := Id.run do
  let w:=k.digits
  let threes:=w.count 3
  let fours:=w.count 4
  if w.length != 9 || w.sum != 18 || !w.all (fun v=>decide (v≤4)) || threes+fours==0 || 1<fours then return false
  let ear:=k.mark-1
  let atEar:=w.getD ear 0
  if k.mark != 0 && (9<k.mark || atEar<k.offset+2) then return false
  let ordinaryZero:=(List.range 9).all (fun i=>decide (w.getD i 0≠0 ∨ ports i))
  if fours==1 then return threes==0 && ordinaryZero && (k.mark==0 || atEar==4)
  if k.mark != 0 then return ordinaryZero && decide (threes-(if atEar=3 then 1 else 0)≤3)
  if ordinaryZero then return decide (threes≤6)
  return w.count 0==1 && ([6,7,8]:List Nat).any (fun i=>w.getD i 0==0) &&
    threes==2 && w.count 1==0

def tails : Nat → Nat → List (List Nat)
  | 0,s=>if s=0 then [[]] else []
  | k+1,s=>(List.range 5).flatMap (fun j=>
      if j≤s ∧ s-j≤4*k then (tails k (s-j)).map (j::·) else [])

def tags (w : List Nat) : List Input :=
  ⟨w,0,0⟩ :: (List.range 9).flatMap (fun i=>
    (List.range (w.getD i 0-1)).map (fun h=>⟨w,i+1,h⟩))

def rawMembers (a b : Fin 5) : List Input :=
  (tails 7 (18-a.val-b.val)).flatMap (fun t=>tags (a.val::b.val::t))

def members (a b : Fin 5) : List Input := (rawMembers a b).filter admissible

private theorem sum_small (p : List Nat) (small : ∀j∈p,j≤4) : p.sum≤4*p.length := by
  induction p with
  | nil=>simp
  | cons a p ih=>
    have tail:=ih (fun j m=>small j (List.mem_cons_of_mem _ m))
    have head:=small a (by simp)
    simp only [List.sum_cons,List.length_cons];omega

theorem tail_mem (p : List Nat) (small : ∀j∈p,j≤4) : p∈tails p.length p.sum := by
  induction p with
  | nil=>simp [tails]
  | cons a t ih=>
    have sh:=small a (by simp)
    have rest:=fun j m=>small j (List.mem_cons_of_mem _ m)
    simp only [List.sum_cons,List.length_cons,tails]
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    have sums:=sum_small t rest
    simp only [Nat.add_sub_cancel_left,show a≤a+t.sum by omega,show t.sum≤4*t.length from sums,
      and_self,ite_true]
    exact List.mem_map.mpr ⟨t,ih rest,rfl⟩

theorem raw_member (k : Input) (size : k.digits.length=9) (sum : k.digits.sum=18)
    (max : ∀j∈k.digits,j≤4) (mark : k.mark≤9)
    (slot : k.mark=0 → k.offset=0)
    (fit : k.mark≠0 → k.offset+2≤k.digits.getD (k.mark-1) 0)
    : ∃ a b,k∈rawMembers a b := by
  obtain ⟨w,e,h⟩:=k
  dsimp only at size sum max mark slot fit
  rcases w with _|⟨a,w⟩
  · simp at size
  rcases w with _|⟨b,t⟩
  · simp at size
  have ha:=max a (by simp)
  have hb:=max b (by simp)
  refine ⟨⟨a,by omega⟩,⟨b,by omega⟩,?_⟩
  apply List.mem_flatMap.mpr
  have n : t.length=7:=by simp at size;omega
  have s : t.sum=18-a-b:=by simp at sum;omega
  have tt:=tail_mem t (fun j m=>max j (by simp [m]))
  rw [n,s] at tt
  refine ⟨t,tt,?_⟩
  by_cases none : e=0
  · have off:=slot none;subst e;subst h;exact List.mem_cons_self
  · have legal:=fit none
    have index : e-1<9:=by omega
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨e-1,List.mem_range.mpr index,List.mem_map.mpr ⟨h,List.mem_range.mpr (by dsimp;omega),?_⟩⟩
    simp [show e-1+1=e by omega]

theorem original_member (k : Input) (size : k.digits.length=9) (sum : k.digits.sum=18)
    (max : ∀j∈k.digits,j≤4) (mark : k.mark≤9)
    (slot : k.mark=0 → k.offset=0)
    (fit : k.mark≠0 → k.offset+2≤k.digits.getD (k.mark-1) 0)
    (pass : admissible k=true) : ∃ a b,k∈members a b := by
  obtain ⟨a,b,actual⟩:=raw_member k size sum max mark slot fit
  exact ⟨a,b,List.mem_filter.mpr ⟨actual,pass⟩⟩

def atFrame (p : Price) (i : Fin 9) : Fin 9 := if p.back then p.shift-i else p.shift+i
def unframe (p : Price) (i : Fin 9) : Fin 9 := if p.back then p.shift-i else i-p.shift
def turned (k : Input) (p : Price) : Fin 9→Nat := width k ∘ unframe p

def frameCut (k : Input) (p : Price) : Binding :=
  if k.mark=0 then ⟨p.shift.val,p.back,0,0⟩ else
    let i:=Fin.ofNat 9 (k.mark-1)
    ⟨p.shift.val,p.back,(atFrame p i).val+1,if p.back then width k i-2-k.offset else k.offset⟩

def named (o : Fin 18) (back : Bool) (i : Fin 18) : Fin 18 := if back then o-i else o+i

def takeRods (k : Input) (p : Price) : List Nat × Array Int := Id.run do
  let fw:=turned k p
  let base : Fin 18:=(«prefix» fw (p.shift.val+if p.back then 1 else 0) : Nat)
  let pin : Fin 18→Fin 18:=named (if p.back then base-1 else base) p.back
  let site := fun v : Nat=>
    if v<36 then own (named base p.back (Fin.ofNat 18 (v-18))).val
    else if v<45 then rim (atFrame p (Fin.ofNat 9 (v-36))) else v
  let frame:=(sourceFor 2 3 (frameCut k p) fw).toArray
  let keys:=frame.map List.toFinset
  let ps:=(List.finRange 18).flatMap (fun j=>[0,1].map (fun c=>
    p.weights.getD (2*(pin j).val+(if p.back then 1-c else c)) 0))
  let fs:=(physicalRows k).flatMap (fun f=>
    let names:=f.map site
    let r:=keys.toList.idxOf names.toFinset
    let row:=frame.getD r []
    names.map (fun v=>p.weights.getD (36+3*r+row.idxOf v) 0))
  return (ps++fs,Array.ofFn (fun j : Fin 18=>p.diagonal.getD (pin j).val 0))

/-- The transport only proposes coefficients. Every price is attached by position to
an actual original leg, then certified on that very original list. -/
def scale : Nat := 2^30
def charges (k : Input) (weights : List Nat) : List Classification.UnifiedKernels.SparseStars.Edge :=
  ((wireRows (physicalRows k)).zip weights).filterMap (fun x=>
    if x.2=0 then none else some (x.1.1,x.1.2,x.2*(scale/1024)))

end DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
