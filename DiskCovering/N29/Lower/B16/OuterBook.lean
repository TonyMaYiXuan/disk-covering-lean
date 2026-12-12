module

public import DiskCovering.N29.Lower.B16.OuterWordFaces
public import DiskCovering.N29.Lower.B16.OuterPose
public import Lean.Data.Json

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book
open Lean OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide Leaf.Classification.SixteenLeaf.Trace.RunBook
variable {k : ℕ} [NeZero k]
structure Source where
  indices : Array ℤ
  fees : Array (Array ℕ)
  deriving Inhabited

def read (name:String) (count templates:ℕ) (text:String) : Option Source := do
  let obj←(Json.parse text).toOption
  let schema←(obj.getObjVal? "schema" >>= Json.getStr?).toOption
  guard (schema==name)
  let raw←(obj.getObjVal? "indices" >>= Json.getArr?).toOption
  let indices←raw.mapM (fun j=>j.getInt?.toOption)
  let rows←(obj.getObjVal? "weights" >>= Json.getArr?).toOption
  let fees←rows.mapM (fun row=>do
    let a←row.getArr?.toOption
    a.mapM (fun w=>w.getNat?.toOption))
  guard (indices.size==count && fees.size==templates)
  return ⟨indices,fees⟩

def tariff (B:Source) (addr:ℕ) := B.indices.getD addr (-2)
def fees (B:Source) (addr:ℕ) := B.fees.getD (tariff B addr).toNat #[]
def network (g:Fin k→ℕ) (w:Array ℕ) : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (k+16) (k+16):=
  ⟨originalFaces g,fun t=>ownerSite t,fun e=>w.getD e.val 0⟩
def ownedRows (g : Fin k → ℕ) : List (Finset (Fin (k+16))) :=
  (List.finRange k).flatMap fun j =>
    shellRow g j :: (((List.finRange 4).filter fun t => t.val < g j).map
      fun t => ownerRow g j t.val)

private theorem ownedRows_iff (g : Fin k → ℕ) (row : Finset (Fin (k+16))) :
    row ∈ ownedRows g ↔ Owns g row := by
  simp only [ownedRows, Owns, List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq, eq_comm (a := row)]

def alignedCheck (g : Fin k → ℕ) (N : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (k+16) (k+16))
    (f : Bool) (a : Fin k) : Bool :=
  let rows := ownedRows (raw g f a)
  let move : Vector (Fin (k+16)) (k+16) := Vector.ofFn (oldSite g f a)
  decide (∀ i, N.owners i = ownerSite i) &&
    (List.finRange (k+16)).all fun t => decide ((Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (N.faces.get t)).image move.get ∈ rows)

attribute [local irreducible] ownedRows oldSite raw in
theorem alignedCheck_iff (g : Fin k → ℕ) (N : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (k+16) (k+16))
    (f : Bool) (a : Fin k) : alignedCheck g N f a = true ↔ Aligned g N f a := by
  have read : (Vector.ofFn (oldSite g f a)).get = oldSite g f a :=
    Exact.Certificate.FiniteTable.vector_get_ofFn (oldSite g f a)
  unfold alignedCheck Aligned
  dsimp only
  constructor
  · intro ok
    obtain ⟨owners, rows⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨of_decide_eq_true owners, ?_⟩
    intro t
    have entry := of_decide_eq_true (List.all_eq_true.mp rows t (List.mem_finRange t))
    rw [read] at entry
    exact (ownedRows_iff _ _).mp entry
  · intro aligned
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true aligned.1, List.all_eq_true.mpr ?_⟩
    intro t _
    apply decide_eq_true
    rw [read]
    exact (ownedRows_iff _ _).mpr (aligned.2 t)

def checked (B:Source) (g:Fin k→ℕ) (addr:ℕ) : Bool :=
  if 0≤tariff B addr then
    let w:=fees B addr
    let net := network g w
    (decide (w.size=3*(k+16)+32) && decide (∀ f a,alignedCheck g net f a=true)) && Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked net
  else decide (tariff B addr= -1)

theorem excludes (B:Source) (g:Fin k→ℕ) (i:ℕ) (src:0≤tariff B i) (ok:checked B g i=true)
    {r:ℝ} (hr:0≤r) (cap:r≤(Root.cap:ℝ)) {h:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn h r) (f:Bool) (a:Fin k) : h≠raw g f a := by
  rw [checked,ite_eq_left src] at ok
  obtain ⟨first,paid⟩:=Bool.and_eq_true_iff.mp ok
  intro same
  have directions : ∀ f a, alignedCheck g (network g (fees B i)) f a = true := of_decide_eq_true (Bool.and_eq_true_iff.mp first).2
  exact exclude hr cap g C (network g (fees B i)) paid f a ((alignedCheck_iff _ _ _ _).mp (directions f a)) same
def rowSlice {n : ℕ} (row : Fin n → Bool) (block : ℕ) : Bool :=
  (List.range 128).all fun offset =>
    if h : 128*block+offset < n then row ⟨128*block+offset,h⟩ else true

theorem rows_of_slices {n b : ℕ} (row : Fin n → Bool) (size : n ≤ 128*b)
    (checkedBlocks : ∀ block : Fin b, rowSlice row block.val = true) :
    ∀ i, row i = true := by
  intro i
  have bound : i.val/128 < b := by omega
  have covers := List.all_eq_true.mp (checkedBlocks ⟨i.val/128,bound⟩)
    (i.val%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have idx : 128*(i.val/128)+i.val%128 = i.val := by omega
  simpa only [idx, i.isLt, dite_true, Fin.eta] using covers

end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book
