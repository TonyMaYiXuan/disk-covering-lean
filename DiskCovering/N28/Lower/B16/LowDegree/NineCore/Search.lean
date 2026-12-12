module

public import DiskCovering.N28.Lower.B16.LowDegree.PaidPorts
public import DiskCovering.N28.Lower.B18.SingleDeep.Ears

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.NineCore
open Geometry.Basic (length)
open DiskCovering.N28.Lower.B16.LowDegree.LocalPort DiskCovering.N28.Lower.Energy.Area.Network
open B18.SingleDeep.Links (maskOf neighbor_maskOf neighbor)
abbrev Shell := Fin 9
abbrev Deep := Fin 3
abbrev Bits := Fin 8
def bit (m : Bits) (c : Deep) := m.val.testBit c.val
def encode (f : Deep→Bool) : Bits := Fin.ofNat 8 ((if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0))
theorem bit_encode (f : Deep→Bool) (c : Deep) : bit (encode f) c=f c := by
  fin_cases c <;> cases a : f 0 <;> cases b : f 1 <;> cases e : f 2 <;> simp [bit,encode,a,b,e] <;> decide +kernel
def around (i j : Shell) := decide (i+1=j ∨ j+1=i)
def ss (ear : Fin 512) (i j : Shell) : Bool := around i j ||
  (decide (i+2=j) && neighbor ear i) || (decide (j+2=i) && neighbor ear j)
def ds (dd : Bits) (c b : Deep) : Bool :=
  if c=b then false else bit dd (if c=0 ∨ b=0 then (if c=1 ∨ b=1 then 0 else 1) else 2)
def neighbors (ear : Fin 512) (i : Shell) := (List.finRange 9).filter (ss ear i)
def allCount {n : Nat} (f : Fin n →Bool) := (Finset.univ.filter fun i=>f i=true).card
def code (e : Fin 512) (dd : Bits) (m : List Bits) :=
  ((m.foldr (fun i n=>i.val+8*n) 0)*8+dd.val)*512+e.val

structure Graph where
  ear : Fin 512
  deep : Bits
  masks : List Bits
  deriving DecidableEq

def Graph.number (g : Graph) := code g.ear g.deep g.masks

structure Spec where
  word : List Nat
  free : List Shell
  bans : List (Port 9)

inductive Op where
  | meet (other total : Nat)
  | spoke (c : Deep) (dd : Bits)
  | fan
structure Rule where
  slots : List Shell
  op : Op

def Op.test : Op→List Bits→Bool
  | .meet a n,[x,y] => decide (a+allCount (fun c:Deep=>bit x c && bit y c)=n)
  | .spoke c d,x::xs => !(bit x c) || decide (xs.countP (fun m=>bit m c) +
      allCount (fun b:Deep=>bit x b && ds d c b)=2)
  | .fan,xs => decide (∀ c:Deep,!(xs.all (fun m=>bit m c))=true)
  | _,_ => false

def Rule.test (r : Rule) (m : Shell→Bits) := r.op.test (r.slots.map m)
def Rule.time (r : Rule) := r.slots.foldl (fun n i=>max n (i.val+1)) 0
private theorem time_mem (r : Rule) {i : Shell} (hi : i∈r.slots) : i.val<r.time := by
  have mono (l : List Shell) (n : Nat) : n≤l.foldl (fun n i=>max n (i.val+1)) n := by
    induction l generalizing n with
    | nil => exact le_rfl
    | cons a l ih => exact (Nat.le_max_left _ _).trans (ih _)
  have inc (l : List Shell) (n : Nat) (hm : i∈l) : i.val<l.foldl (fun n i=>max n (i.val+1)) n := by
    induction l generalizing n with
    | nil => contradiction
    | cons a l ih =>
      rcases List.mem_cons.mp hm with eq|h
      · subst a; exact (Nat.lt_succ_self _).trans_le ((Nat.le_max_right _ _).trans (mono _ _))
      · exact ih _ h
  exact inc _ 0 hi

def meet (e : Fin 512) (i j : Shell) : Rule :=
  ⟨[i,j],.meet (allCount (fun x:Shell=>ss e i x && ss e j x)) (if around i j then 1 else 2)⟩
def spoke (e : Fin 512) (d : Bits) (i : Shell) (c : Deep) : Rule :=
  ⟨i::neighbors e i,.spoke c d⟩
def ban (p : Port 9) : Rule := ⟨p.steps++p.steps.map (·+1),.fan⟩
def rules (s : Spec) (e : Fin 512) (d : Bits) :=
  ((List.finRange 9).flatMap (fun i => ((neighbors e i).filter (i<·)).map (meet e i)))++
  ((List.finRange 9).flatMap (fun i => (List.finRange 3).map (spoke e d i)))++
  (s.bans.filter (fun p=>p.kind != 0)).map ban

def masks (m : List Bits) (i : Shell) : Bits := m.getD i.val 0
def states (R : List Rule) : Nat→List (List Bits)
  | 0 => [[]]
  | t+1 =>
    let here:=R.filter (fun r=>r.time==t+1)
    (states R t).flatMap fun m => (List.finRange 8).filterMap (fun b=>
      let v:=m++[b]
      if here.all (fun r=>r.test (masks v)) then some v else none)

private theorem take_model (m : Shell→Bits) (t : Nat) (i : Shell) (hi : i.val<t) :
    masks ((List.ofFn m).take t) i=m i := by
  have hlt : i.val<((List.ofFn m).take t).length := by simp only [List.length_take,List.length_ofFn]; omega
  rw [masks,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt,Option.getD_some,List.getElem_take,List.getElem_ofFn]

theorem states_complete (m : Shell→Bits) (R : List Rule) (h : ∀ r∈R,r.test m=true) :
    List.ofFn m∈states R 9 := by
  have mem (t : Nat) (ht : t≤9) : (List.ofFn m).take t∈states R t := by
    induction t with
    | zero => simp [states]
    | succ t ih =>
      have lt : t<9 := by omega
      let i : Shell:=⟨t,lt⟩
      let l:=List.ofFn m
      let v:=(l.take t)++[m i]
      have eq : v=l.take (t+1) := by
        have index : t < l.length := by simpa only [l,List.length_ofFn] using lt
        change l.take t ++ [m i] = l.take (t+1)
        rw [List.take_succ_eq_append_getElem index]
        have item : l[t] = m i := List.getElem_ofFn index
        rw [item]
      refine List.mem_flatMap.mpr ⟨l.take t,ih (by omega),List.mem_filterMap.mpr ⟨m i,List.mem_finRange _,?_⟩⟩
      have pass : (R.filter (fun r => r.time==t+1)).all (fun r=>r.test (masks v))=true := by
        apply List.all_eq_true.mpr
        rintro r hr
        obtain ⟨hr,htime⟩:=List.mem_filter.mp hr
        have map : r.slots.map (masks v)=r.slots.map m := by
          apply List.map_congr_left
          intro j hj
          rw [eq]
          exact take_model m _ _ ((beq_iff_eq.mp htime) ▸ time_mem r hj)
        simpa only [Rule.test,map] using h r hr
      change (if (R.filter (fun r => r.time==t+1)).all (fun r=>r.test (masks v)) then some v else none) =
        some (l.take (t+1))
      rw [ite_eq_left pass, eq]
  simpa using mem 9 le_rfl

def shallow (e : Fin 512) (w : List Nat) (m : Shell→Bits) (i : Shell) :=
  (neighbors e i).length+allCount (bit (m i))+1+w.getD i.val 0
def deepDegree (dd : Bits) (m : Shell→Bits) (c : Deep) :=
  allCount (fun i:Shell=>bit (m i) c)+allCount (ds dd c)
def finalTest (s : Spec) (e : Fin 512) (d : Bits) (m : Shell→Bits) := decide
  ((∀ c:Deep,4≤deepDegree d m c) ∧
   ((∃ c:Deep,deepDegree d m c<6) ∨ ∃ i:Shell,shallow e s.word m i<6) ∧
   ∀ a b:Deep,ds d a b=true →
     allCount (fun i:Shell=>bit (m i) a && bit (m i) b)+allCount (fun c:Deep=>ds d a c && ds d b c)=2)
def cuts (s : Spec) := (List.finRange 512).filter fun e => decide (∀ i:Shell,neighbor e i=true → i∈s.free)
def leaves (s : Spec) := (cuts s).flatMap (fun e => (List.finRange 8).flatMap (fun d =>
  ((states (rules s e d) 9).filter (fun v=>finalTest s e d (masks v))).map (fun v => Graph.mk e d v)))
theorem complete (s : Spec) (e : Fin 512) (d : Bits) (m : Shell→Bits)
    (hc : ∀ i,neighbor e i=true → i∈s.free) (hr : ∀ r∈rules s e d,r.test m=true)
    (hf : finalTest s e d m=true) : Graph.mk e d (List.ofFn m)∈leaves s := by
  have read : masks (List.ofFn m)=m := by funext i; simpa using take_model m 9 i i.isLt
  exact List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hc⟩,
    List.mem_flatMap.mpr ⟨d,List.mem_finRange _,List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨states_complete _ _ hr,by simpa only [read] using hf⟩,rfl⟩⟩⟩

end DiskCovering.N28.Lower.B16.LowDegree.NineCore
