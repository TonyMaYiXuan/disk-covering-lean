module

public import DiskCovering.N24.Lower.B15.Rings.Prices.Catalog
public import DiskCovering.Exact.Root.BoundedCompositions
public import DiskCovering.N24.Lower.B15.SharpPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.Geometry.Basic (length)
open Exact.Certificate.CompactStream DiskCovering.Exact.Root.BoundedCompositions

open scoped BigOperators

abbrev Word := Fin 8 → ℕ
def digits (base : ℕ) (word : Word) := Nat.ofDigits base (List.ofFn word)
def number (t y : Word) := digits 5 t * 6561 + digits 3 y

def site8 (a : Fin 16) (i : Fin 8) : Fin 8 :=
  ⟨(a.val%8+(if a.val<8 then i.val else 8-i.val))%8,by omega⟩
def moved (a : Fin 16) (w : Word) := w ∘ site8 a

def inventory := (DiskCovering.Exact.Certificate.IndexedBlocks.flattenCheckedLists Batch.check Prices.blocks)
def batch (g : Fin 39) (p : ℕ) := inventory.val.find? fun b=>
  b.group==g && b.rows[0]?.any (fun k => decide (k/2048≤p)) &&
    (b.rows.back?).any (fun k => decide (p≤k/2048))
def selection (g : Fin 39) (p : ℕ) := (batch g p).bind (fun b=>b.selection p)

theorem choice_sound (g : Fin 39) (p code : ℕ) (hit : selection g p=some ⟨p,some code⟩) :
    validCode code=true ∧ strict g p code := by
  unfold selection at hit
  cases e : batch g p with
  | none => simp [e] at hit
  | some b =>
    have belongs:=List.mem_of_find?_eq_some e
    have key:=List.find?_some e
    have eq : b.group=g := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp key).1).1
    rw [←eq]
    exact b.selection_sound (List.all_eq_true.mp inventory.property b belongs) _ _
      (by simpa [e] using hit)

def coreIds : List (Fin 39) := [16,17,18,19,20,23,25,26,31,32,33,34,35,36,37,38]

/-- The actual annular zero fan needs at least two central faces. The
remaining conditions use the cyclic intervals in the guard word itself. -/
def allowed (g : Fin 39) (t y : Word) : Bool :=
  let ix:=List.finRange 8
  let width:=fun j=>t j+y j
  let positive:=ix.filter (fun j=>0<t j)
  let starts:=fun (j : Fin 8)=>((ix.take j.val).map width).sum
  let ends:=fun j=>(starts j+width j)%15
  decide (6≤positive.length) &&
  ix.all (fun j=>decide (y j≤t j ∧ width j≤4)) &&
  ix.all (fun j=>if t j=0 then decide (2≤((List.range 8).filter (fun k=>
      (Circle.CoreCatalogue.masks.getD (8*g.val+k) 0).toNat.testBit j.val)).length) else true) &&
  positive.all (fun j=>if width j=4 then positive.all fun k=>
    if j=k then true else decide (width k<4 ∧ (width k=3 →
      ends j=starts k%15 ∨ ends k=starts j%15))
    else true)

structure Shadow where
  group : Fin 39
  rows : Array ℕ
  deriving Inhabited

def readShadow : Reader Shadow := fun r=>do
  let (g,r) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 39 r
  let (ds,r) ← readArray readNat r
  let (_,rows) := ds.foldl (fun (a : ℕ×Array ℕ) d=>
    let k:=a.1+d/16
    (k,a.2.push (k*16+d%16))) (0,#[])
  return (⟨g,rows⟩,r)

def suggested (ss : List Shadow) (g : Fin 39) (p : ℕ) : Fin 16 :=
  let found := ss.findSome? fun s=>
    if s.group=g then s.rows.binSearch (p*16) (fun x y=>decide (x/16<y/16)) else none
  ⟨(found.getD 0)%16,Nat.mod_lt _ (by decide)⟩

def preserves (g : Fin 39) (a : Fin 16) :=
  decide (Circle.CoreCatalogue.pattern g a=Circle.CoreCatalogue.pattern g 0)

def routed (ss : List Shadow) (g : Fin 39) (t y : Word) :=
  let a:=suggested ss g (number t y)
  let p:=number (moved a t) (moved a y)
  preserves g a && (selection g p).isSome

def verifyDomain (ss : List Shadow) (g : Fin 39) (ears : Fin 3) :=
  checkAllWords 4 8 (15-ears.val) (fun t=>checkAllWords 2 8 ears.val (fun y=>
    if allowed g t y then routed ss g t y else true))

theorem route_of_checked {ss : List Shadow} {g : Fin 39} {t y : Word} {e : Fin 3}
    (valid : verifyDomain ss g e=true)
    (tf : ∀ j,t j≤4) (ts : ∑ j,t j=15-e.val) (yf : ∀ j,y j≤2) (ys : ∑ j,y j=e.val)
    (physical : allowed g t y=true) :
    ∃ (a : Fin 16) (v : Selection),Circle.CoreCatalogue.pattern g a=Circle.CoreCatalogue.pattern g 0 ∧
      selection g (number (moved a t) (moved a y))=some v := by
  unfold verifyDomain at valid
  rw [checkAllWords_eq] at valid
  have raw := valid t ((mem_words ..).mpr ⟨tf,ts⟩)
  rw [checkAllWords_eq] at raw
  have hit := raw y ((mem_words ..).mpr ⟨yf,ys⟩)
  rw [ite_eq_left physical] at hit
  unfold routed at hit
  obtain ⟨keep,existsRow⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨row,bind⟩:=Option.isSome_iff_exists.mp existsRow
  exact ⟨_,row,of_decide_eq_true keep,bind⟩

end DiskCovering.N24.Lower.B15.Rings
