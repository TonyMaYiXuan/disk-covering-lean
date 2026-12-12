module

public import DiskCovering.N24.Lower.B14.LeafLayoutData
public import DiskCovering.N24.Lower.B14.LeafFaceCharge
meta import DiskCovering.N24.Lower.B14.LeafLayoutData
meta import DiskCovering.N24.Lower.B14.LeafFaceCharge

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafBill
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafLayouts

-- Read each route's exact term list once for all its profiles and payments.
private def termRows : Vector (List CapacityTerm) 40 := Vector.ofFn DiskCovering.N24.Lower.B14.LeafRoutes.terms

private def termsAt (g : Fin 40) : List CapacityTerm := termRows.get g

@[local csimp] private theorem termsAt_eq : DiskCovering.N24.Lower.B14.LeafRoutes.terms = termsAt :=
  (DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn DiskCovering.N24.Lower.B14.LeafRoutes.terms).symm

/-- A face reference keeps the prices in their original order. Its stored
face code orders the labels separately for lookup in the physical mesh. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def Triple.id (t : Triple) := tri t.a t.b t.c

def labels (k : ℕ) : Finset (Fin 24) :=
  {siteLabel (k/576),siteLabel (k/24%24),siteLabel (k%24)}

def Triple.valid (t : Triple) := decide (t.a<24 ∧ t.b<24 ∧ t.c<24 ∧ t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c ∧
  labels t.id={siteLabel t.a,siteLabel t.b,siteLabel t.c})

def role (v : ℕ) := if v < 14 then 10 else v-14

structure Payment where
  t : CapacityTerm
  primary : Triple
  owner : Option ℕ

def Payment.faces (p : Payment) : List ℕ :=
  p.primary.id::(p.owner.toList.map fun e=>tri p.primary.a p.primary.b e)

def Payment.valid (p : Payment) : Bool :=
  let f := p.primary
  f.valid && decide (role f.a=p.t.a.val ∧ role f.b=p.t.b.val ∧ role f.c=p.t.c.val) &&
    match p.owner with
    | none => !p.t.paired
    | some e => p.t.paired && decide (14≤f.a ∧ f.a<22 ∧ 14≤f.b ∧ f.b<22 ∧ e<14) && (Triple.mk f.a f.b e).valid

def payment (g : Fin 40) (sig left : ℕ) (j : Fin (DiskCovering.N24.Lower.B14.LeafRoutes.terms g).length) : Payment :=
  let q := (DiskCovering.N24.Lower.B14.LeafRoutes.terms g).get j
  let a := q.a.val
  let b := q.b.val
  let c := q.c.val
  let root := DiskCovering.N24.Lower.B14.LeafRoutes.root g
  let endSlot := if (a+1)%8=b then b else a
  let guard := (prefixAt root sig endSlot)%14
  let bridge := (prefixAt root sig root+left+(if j.val+1=(DiskCovering.N24.Lower.B14.LeafRoutes.terms g).length then fan sig 9 else 0))%14
  let v := if c=10 then (if b=9 then bridge else guard) else 14+c
  ⟨q,⟨14+a,14+b,v⟩,if q.paired then some guard else none⟩

def middle (root sig left : ℕ) : List Triple :=
  (List.range 8).flatMap fun j=>
    let start := prefixAt root sig j
    (List.range (widthAt root sig j)).map fun h=>
      ⟨(start+h)%14,(start+h+1)%14,if j=root ∧ left≤h ∧ h<left+fan sig 9 then 23 else 14+j⟩

def noEar (g : Fin 40) (sig left : ℕ) : Bool :=
  let pay := List.ofFn (payment g sig left)
  let ms := middle (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left
  let fs := pay.flatMap Payment.faces ++ ms.map Triple.id
  pay.all Payment.valid && ms.all (fun f=>f.valid && decide (f.a<14 ∧ f.b=(f.a+1)%14 ∧ 14≤f.c ∧ f.c<24 ∧ f.c≠22)) &&
  decide (fs.length=32 ∧ fs.Nodup ∧ (fs.map labels).Nodup) &&
  (fs.mergeSort (·≤·)==((DiskCovering.N24.Lower.B14.LeafLayouts.core g++strips (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left).mergeSort (·≤·))) &&
  ((ms.map Triple.a).mergeSort (·≤·)==List.range 14) &&
  (List.range 10).all (fun j=>decide ((ms.filter (fun f=>f.c==14+j)).length=fan sig j))

/-- Verify the disjoint face partition against the actual numerical word;
each capacity term occurs exactly once before the fourteen ordinary SOO faces. -/
private theorem checked : (List.finRange 40).all (fun g=>decide (DiskCovering.N24.Lower.B14.LeafRoutes.ear g≠0) ||
    (DiskCovering.N24.Lower.B14.LeafDomain.keys (DiskCovering.N24.Lower.B14.LeafRoutes.root g) 0).all (fun sig=>
      (List.range (fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)+1)).all (noEar g sig)))=true := by native_decide

theorem matched (g : Fin 40) (ear : DiskCovering.N24.Lower.B14.LeafRoutes.ear g=0) {sig left : ℕ}
    (legal : sig∈DiskCovering.N24.Lower.B14.LeafDomain.keys (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g)) (split : left≤fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)) :
    noEar g sig left=true := by
  have h := List.all_eq_true.mp checked g (List.mem_finRange _)
  rw [ear] at legal
  simp only [ear,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h sig legal) left (List.mem_range.mpr (by omega))

end DiskCovering.N24.Lower.B14.LeafBill
