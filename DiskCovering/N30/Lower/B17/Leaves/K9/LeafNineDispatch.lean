module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourPatterns
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineLongPatterns
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEarPatterns
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourPatterns
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineLongPatterns
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEarPatterns

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns

def flip (n m : ℕ) := (List.range (n-1)).foldl (fun v j=>v+(if m.testBit j then 2^(n-2-j) else 0)) 0

def backwards (w : Word) : Word :=
  ⟨w.body.reverse,(w.body.zip w.ears).reverse.map (fun (n,b)=>flip n b)⟩

structure Pick where
  start : ℕ
  width : ℕ
  mask : ℕ
  slot : ℕ
  deriving Inhabited,DecidableEq

def Pick.fan (p : Pick) : Fan:=(p.start,p.width,p.mask)

def offer (k : ℕ) (w : Word) : List Pick :=
  let m:=(role k).sum
  let entries:=w.body.zipIdx.map (fun (n,i)=>(⟨m+(w.body.take i).sum,n,w.ears.getD i 0,i⟩ : Pick))
  let th:=entries.filter (fun p=>p.width==3 && p.mask==0)
  let marked:=entries.find? (fun p=>p.mask != 0)
  match entries.find? (fun p=>p.width==4) with
  | some f=>if marked.isSome then [f] else if let some t:=th.head? then [f,t] else []
  | none=>
    if let some p:=marked then
      let off:=(List.range 4).find? (fun j=>p.mask.testBit j)
      let cut:Pick:=⟨p.start+off.getD 0,2,1,p.slot⟩
      if k != 0 then [cut] else if let some t:=th.head? then [cut,t] else []
    else if k==3 && !th.isEmpty then th.take 1
    else let need:=if k=0 then 3 else 2
         if need≤th.length then th.take need else []

def reflectPick (last k : ℕ) (p : Pick) : Pick:=
  ⟨17+(role k).sum-p.start-p.width,p.width,flip p.width p.mask,last-p.slot⟩

def opposite := reflectPick 7

def canonical (p : List Pick) : List Pick:=
  if p.all (fun e=>e.width==(p.headD default).width && e.mask==(p.headD default).mask)
  then p.mergeSort (fun a b=>decide (a.start≤b.start)) else p

def patch (k : ℕ) (ps : List Pick) : Pattern:=
  ⟨k,ps.map Pick.fan,k==0 && ps.any (fun p=>p.width==4 && p.mask==2)⟩

def bank := four++long++ear

def admissible (k : ℕ) (w : Word) (ps : List Pick) : Bool:=
  decide ((ps.map Pick.slot).Nodup) && ps.all (fun p=>
    let base:=(role k).sum+(w.body.take p.slot).sum
    let n:=w.body.getD p.slot 0
    let b:=w.ears.getD p.slot 0
    let off:=p.start-base
    decide (p.slot<8 ∧ base≤p.start ∧ off+p.width≤n) &&
      (off==0 || !(b.testBit (off-1))) && !(p.mask.testBit (p.width-1)) &&
      (List.range p.width).all (fun d=>b.testBit (off+d)==p.mask.testBit d))

def searchAt (last k : ℕ) (w : Word) : Option (Bool×List Pick):=
  let ps:=offer k w
  let left:=canonical ps
  if ps.isEmpty then none else if patch k left∈bank then some (false,left)
  else if k=0 ∨ k=2 then some (true,canonical (ps.map (reflectPick last k))) else none

def search := searchAt 7

def check (k : ℕ) (w : Word) : Bool:=
  if w.ears∈masks k w.body then true else
    match search k w with
    | none=>false
    | some (rev,ps)=> decide (patch k ps∈bank ∧ (rev=true → k=0 ∨ k=2)) &&
      admissible k (if rev then backwards w else w) ps

def maskChoices (slots k : ℕ) (body : List ℕ) : List (List ℕ):=
  let z:=List.replicate slots 0
  let n:=count 4 body
  if 1<n ∨ (n>0 ∧ (role k).sum≠2) then [] else
    z::body.zipIdx.flatMap (fun (g,i)=>
      if 0<n ∧ g≠4 then [] else (List.range (g-1)).map (fun j=>z.set i (2^j)))

def rawMasks := maskChoices 8

def checks (k : ℕ) : Bool:=
  (digits 8 (17-(role k).sum)).all (fun b=>(rawMasks k b).all (fun m=>check k ⟨b,m⟩))

set_option maxRecDepth 200000 in
private theorem covered : ∀k : Fin 4,checks k=true:=by native_decide

theorem route (k : Fin 4) (w : Word) (lengths : w.body∈digits 8 (17-(role k).sum))
    (ears : w.ears∈rawMasks k w.body) : w.ears∈masks k w.body ∨
    ∃(rev : Bool) (ps : List Pick),patch k ps∈bank ∧ (rev=true→k.val=0 ∨ k.val=2) ∧
      admissible k (if rev then backwards w else w) ps=true:=by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (covered k) w.body lengths) w.ears ears
  change check k w=true at h
  by_cases ring:w.ears∈masks k w.body
  · exact Or.inl ring
  · right
    rw [check,ite_eq_right ring] at h
    cases eq:search k w with
    | none=>simp [eq] at h
    | some p=>
      obtain ⟨rev,ps⟩:=p
      rw [eq] at h
      obtain ⟨first,last⟩:=Bool.and_eq_true_iff.mp h
      exact ⟨rev,ps,(of_decide_eq_true first).1,(of_decide_eq_true first).2,last⟩

def orientationCheck (k : ℕ) (w : Word) :=
  let v:=backwards w
  decide (v.body.length=8 ∧ v.body.sum=w.body.sum ∧ v.ears∈rawMasks k v.body ∧ backwards v=w ∧
    (v.ears∈masks k v.body ↔ w.ears∈masks k w.body))

set_option maxRecDepth 200000 in
private theorem orientable : ∀k : Fin 4,(digits 8 (17-(role k).sum)).all (fun b=>
    (rawMasks k b).all (fun m=>orientationCheck k ⟨b,m⟩))=true:=by native_decide

theorem orientation (k : Fin 4) (w : Word) (d : w.body∈digits 8 (17-(role k).sum))
    (m : w.ears∈rawMasks k w.body) :
    (backwards w).body.length=8 ∧ (backwards w).body.sum=w.body.sum ∧
    (backwards w).ears∈rawMasks k (backwards w).body ∧ backwards (backwards w)=w ∧
      ((backwards w).ears∈masks k (backwards w).body ↔ w.ears∈masks k w.body) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (orientable k) w.body d) w.ears m)

theorem price {s : Pattern} (paid : s∈bank) : ∃p,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.check s p=true:=by
  rcases List.mem_append.mp paid with before|after
  · rcases List.mem_append.mp before with f|l
    · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourPatterns.paid f
    · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineLongPatterns.paid l
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEarPatterns.paid after

end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch
