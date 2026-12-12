module

public import DiskCovering.N30.Lower.B15.HighDeep.Catalog
meta import DiskCovering.N30.Lower.B15.HighDeep.Models
meta import DiskCovering.N30.Lower.B15.HighDeep.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.Seeds
open Geometry.Basic (length)

abbrev Faces := List (List ℕ)

/-- One original deep outer-boundary walk. A zero-length fan keeps the
same end port in both consecutive DDS triangles. -/
def collar (n : ℕ) (walk fans : List ℕ) (inside : Faces) : Faces :=
  let strip:=((walk.zip fans).zipIdx).flatMap fun p=>
    let off:=(fans.take p.2).sum
    (List.range p.1.2).map (fun j=>[n+p.1.1,(off+j)%n,(off+j+1)%n])
  let bridges:=walk.zipIdx.map fun p=>[n+p.1,(fans.take (p.2+1)).sum%n,
    n+walk.getD ((p.2+1)%walk.length) 0]
  strip++bridges++inside.map (List.map (fun i=>n+i))

def baseFans : List ℕ := [2,3,2,3]

def seed (s : Fin 16) : Faces :=
  if s.val<2 then collar 11 [0,1,2,0,3] [s.val,3,3,1-s.val,4] [[0,1,2]]
  else if s.val<6 then collar 11 [0,1,2,3]
    (baseFans.zipIdx.map (fun p=>p.1+if p.2=s.val-2 then 1 else 0)) [[0,1,2],[0,2,3]]
  else
    let e:=s.val-6
    let lift (x : ℕ):=if x≤e then x else x+1
    (collar 10 [0,1,2,3] baseFans [[0,1,2],[0,2,3]]).map (List.map lift)++
      [[lift e,e+1,lift ((e+1)%10)]]

def turn (j : Fin 22) (v : ℕ) : ℕ :=
  if v<11 then (j.val%11+(if j.val<11 then v else 11-v))%11 else v

def boundFaces (s : Fin 16) (j : Fin 22) : Faces := (seed s).map (List.map (turn j))

def receipt (s : Fin 16) (j : Fin 22) := shellReceipts[22*s.val+j.val]?.getD 0
def perm (c : ℕ) (i : Fin 4) : Fin 4 := ⟨(c/4^i.val)%4,Nat.mod_lt _ (by decide)⟩
def name (c : ℕ) (x : ℕ) : ℕ := if x<11 then x else 11+(perm c (Fin.ofNat 4 (x-11))).val

def rowsOK (s : Fin 16) (j : Fin 22) (c : ℕ) (rows : Faces) : Bool :=
  decide (c/256<99 ∧ Function.Injective (perm c)) &&
    rows.all (fun f=>decide (f.length=3) && f.all (fun i=>decide (i<15)) &&
      (boundFaces s j).any (fun t=>decide ((f.map (name c)).Perm t)))

def check (s : Fin 16) (j : Fin 22) : Bool :=
  let c:=receipt s j
  (models[c/256]?).any (rowsOK s j c)

/- Each check here is a three-label incidence comparison. Both Gram
certificates for a binding come from the single numbered original row. -/
set_option maxRecDepth 20000 in
theorem accepted : ∀ s j,check s j=true := by native_decide

theorem binding (s : Fin 16) (j : Fin 22) :
    ∃ (i : Fin 99) (p : Fin 4 ↪ Fin 4),∀ f∈(entry i).physical.faces,
      f.length=3 ∧ (∀ x∈f,x<15) ∧ ∃ t∈boundFaces s j,
        (f.map (fun x=>if x<11 then x else 11+(p (Fin.ofNat 4 (x-11))).val)).Perm t := by
  let c:=receipt s j
  have ok : (models[c/256]?).any (rowsOK s j c)=true:=accepted s j
  cases e : models[c/256]? with
  | none => rw [e] at ok;cases ok
  | some rows =>
    rw [e] at ok
    change rowsOK s j c rows=true at ok
    obtain ⟨h,good⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨small,inj⟩:=of_decide_eq_true h
    let i : Fin 99:=⟨c/256,small⟩
    have idn : (entry i).physical.faces=rows:=Option.some.inj ((entry_faces i).symm.trans e)
    refine ⟨i,⟨perm c,inj⟩,?_⟩
    intro f hf
    have row:=List.all_eq_true.mp good f (idn ▸ hf)
    obtain ⟨all,turns⟩:=Bool.and_eq_true_iff.mp row
    obtain ⟨len,bounds⟩:=Bool.and_eq_true_iff.mp all
    obtain ⟨t,ht,match_t⟩:=List.any_eq_true.mp turns
    exact ⟨of_decide_eq_true len,fun x hx=>of_decide_eq_true (List.all_eq_true.mp bounds x hx),
      t,ht,of_decide_eq_true match_t⟩

end DiskCovering.N30.Lower.B15.HighDeep.Seeds
