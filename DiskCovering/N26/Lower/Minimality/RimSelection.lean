module

public import DiskCovering.N26.Lower.B14.Catalog
meta import DiskCovering.N26.Lower.B14.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.RimSelection
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Residual Residual.FanTopology Residual.WindowWords

inductive Role where
  | ordinary (shell slot : ℕ)
  | join (shell : ℕ)
  | inward (shell : ℕ)
  deriving DecidableEq, Inhabited

def step (w : List ℕ) (i : ℕ) := w[i%w.length]?.getD 0

def «prefix» (w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => «prefix» w j+step w j

def valid (w : List ℕ) (inner : ℕ) : Role → Prop
  | .ordinary i j => i<w.length ∧ j<step w i
  | .join i => i<w.length
  | .inward i => i<w.length ∧ i=inner

instance (w : List ℕ) (inner : ℕ) (t : Role) : Decidable (valid w inner t) := by
  cases t <;> unfold valid <;> infer_instance

/-- An inward face carries the address following the last real shell site.
This is an address for its actual third vertex, even when that site occurs
elsewhere on the rim. -/
def triangle (w : List ℕ) : Role → Face
  | .ordinary i j =>
    let a := «prefix» w i+j
    ⟨a%14,(a+1)%14,14+i⟩
  | .join i => ⟨«prefix» w (i+1)%14,14+((i+1)%w.length),14+i⟩
  | .inward i => ⟨14+i,14+((i+1)%w.length),14+w.length⟩

def sides {α : Type*} (rev : Bool) (site : ℕ → α) (t : Face) : List (α × α) :=
  [(site t.a,site t.b),(site t.b,site t.c),(site t.c,site t.a)].map (orientPair rev)

def physicalShell (k start : ℕ) (rev : Bool) (i : ℕ) : ℕ :=
  if rev then k-1-(start+i)%k else (start+i)%k

def idx14 (i : ℕ) : Fin 14 := ⟨i%14,by omega⟩

def placedOwner (s : Fin 14) (rev : Bool) (i : Fin 14) : Fin 14 :=
  idx14 (if rev then s.val+14-i.val else s.val+i.val)

def undoOwner (s : Fin 14) (rev : Bool) (i : Fin 14) : Fin 14 :=
  idx14 (if rev then s.val+14-i.val else i.val+14-s.val)

private theorem inverse_left : ∀ (s : Fin 14) (rev : Bool) (i : Fin 14),
    undoOwner s rev (placedOwner s rev i)=i := by native_decide

private theorem inverse_right : ∀ (s : Fin 14) (rev : Bool) (i : Fin 14),
    placedOwner s rev (undoOwner s rev i)=i := by native_decide

def placedEquiv (s : Fin 14) (rev : Bool) : Fin 14 ≃ Fin 14 :=
  ⟨placedOwner s rev,undoOwner s rev,by exact inverse_left s rev,by exact inverse_right s rev⟩

theorem owner_shift : ∀ (s : Fin 14) (rev : Bool), if rev then
    ∀ i,finRotate 14 (placedOwner s rev (finRotate 14 i))=placedOwner s rev i
    else ∀ i,placedOwner s rev (finRotate 14 i)=finRotate 14 (placedOwner s rev i) := by native_decide

structure Placement where
  reverse : Bool
  start : ℕ

def Placement.offset (p : Placement) (w : List ℕ) : Fin 14 :=
  idx14 («prefix» w (physicalShell w.length p.start p.reverse 0 + (if p.reverse then 1 else 0)))

def Placement.inner (p : Placement) (w : List ℕ) (key : Key) : ℕ :=
  match key.usage with
  | .inward e => physicalShell w.length p.start p.reverse (if p.reverse then e+1 else e)
  | _ => 0

def Placement.rename (p : Placement) (w : List ℕ) (key : Key) (a : ℕ) : ℕ :=
  if a<14 then (placedOwner (p.offset w) p.reverse (idx14 a)).val else
  if a<14+key.word.length then 14+physicalShell w.length p.start p.reverse (a-14) else 14+w.length

def Placement.role (p : Placement) (w : List ℕ) (key : Key) (f : Face) : Role :=
  let atSite := p.rename w key
  if f.a≥14 then .inward (p.inner w key) else
  if f.b≥14 then .join (atSite (if p.reverse then f.b else f.c)-14) else
    let i := atSite f.c-14
    let o := atSite (if p.reverse then f.b else f.a)
    .ordinary i ((o+14-(«prefix» w i)%14)%14)

def ready (w : List ℕ) (job : Job) (p : Placement) : Bool :=
  let role := p.role w job.key
  decide (job.faces.map role).Nodup &&
    job.faces.all (fun f => decide (valid w (p.inner w job.key) (role f) ∧
      (sides p.reverse (p.rename w job.key) f).Perm (sides false id (triangle w (role f)))))

def available (w : List ℕ) (job : Job) : Bool :=
  (List.range w.length).any fun start => [false,true].any fun rev =>
    matchAt job.key w rev start && ready w job ⟨rev,start⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all9 : (words 9 14).all (fun w => B14.Residual.windows.any (available w))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all10 : (words 10 14).all (fun w => B14.Residual.windows.any (available w))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all11 : (words 11 14).all (fun w => B14.Residual.windows.any (available w))=true := by native_decide

/-- This enumerator checks not just a word match, but the actual ordered
triangle addresses and injectivity of the physical face identifiers. -/
theorem choose (w : List ℕ) (size : 9≤w.length ∧ w.length≤11) (total : w.sum=14)
    (small : ∀ a∈w,a≤2) : ∃ job∈B14.Residual.windows, ∃ p,ready w job p=true := by
  have mem := words_complete w small
  rw [total] at mem
  have len : w.length=9 ∨ w.length=10 ∨ w.length=11 := by omega
  have cover : B14.Residual.windows.any (available w)=true := by
    rcases len with h|h|h
    · exact List.all_eq_true.mp all9 w (h ▸ mem)
    · exact List.all_eq_true.mp all10 w (h ▸ mem)
    · exact List.all_eq_true.mp all11 w (h ▸ mem)
  obtain ⟨job,hj,ok⟩ := List.any_eq_true.mp cover
  obtain ⟨start,_,ok⟩ := List.any_eq_true.mp ok
  obtain ⟨rev,_,hh⟩ := List.any_eq_true.mp ok
  exact ⟨job,hj,⟨rev,start⟩,(Bool.and_eq_true_iff.mp hh).2⟩

end DiskCovering.N26.Lower.Minimality.RimSelection
