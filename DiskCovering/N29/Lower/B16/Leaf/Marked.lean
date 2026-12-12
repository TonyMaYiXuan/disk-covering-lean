module

public import DiskCovering.N29.Lower.B16.Leaf.Energy
public import DiskCovering.N29.Lower.Residual.DeepFans

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def embedSite (i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site) : Fin 29 := ⟨if i.val<9 then i.val else i.val+3,by split <;> omega⟩
def sh (i : Fin 9) := embedSite (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell i))
def dep (i : Fin 3) : Fin 29 := ⟨9+i.val,by omega⟩
def kind (i : Fin 29) : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site ⊕ Fin 3 :=
  if h : 9≤ i.val ∧ i.val<12 then .inr ⟨i.val-9,by omega⟩
  else .inl ⟨if i.val<9 then i.val else i.val-3,by split <;> omega⟩
theorem kind_site : ∀ i,kind (embedSite i)=.inl i := by decide
theorem kind_deep : ∀ i,kind (dep i)=.inr i := by decide

def sector (p : Fin 3) (j : Fin 9) := Residual.Receiver.SpokeWalk.thirdSector (j-(p.val:Fin 9))
def seam (p h : Fin 3) : Fin 9 := ((p.val+3*h.val:ℕ):Fin 9)
def central (p : Fin 3) (j : Fin 13) : Triple 29 :=
  if v : j.val<9 then
    let k : Fin 9 := ⟨j.val,v⟩
    (sh k,sh (k+1),dep (sector p k))
  else if w : j.val<12 then
    let h : Fin 3 := ⟨j.val-9,by omega⟩
    (sh (seam p h),dep h,dep (h+2))
  else (dep 0,dep 1,dep 2)

def outerRows (g : Run→ℕ) : List (Triple 26) :=
  (List.finRange 11).flatMap fun j =>
    (List.range (g j)).map (fun k =>
      let u := ((startAt g j+k:ℕ):Slot)
      (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer u,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (u+1))) ++
    [(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk (j+1)),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer ((startAt g j+g j:ℕ):Slot))]
def extTable (g : Run→ℕ) : Vector (Triple 26) 27 :=
  let a := (outerRows g).toArray
  Vector.ofFn (fun j => a.getD j.val (0,0,0))
def embedTriple (t : Triple 26) : Triple 29 := (embedSite t.1,embedSite t.2.1,embedSite t.2.2)
def markedFaces (g : Run→ℕ) (p : Fin 3) : Vector (Triple 29) 40 :=
  Vector.ofFn fun j => if h : j.val<13 then central p ⟨j.val,h⟩
    else embedTriple ((extTable g).get ⟨j.val-13,by omega⟩)
@[no_expose] private def decodedMarkedBlocks : Array (Array ℤ) :=
  markedBlocks.map (fun p => (Exact.Certificate.PackedData.decode p).getD #[])

def markedPrice (a : Fin 16) (j : Leg 40) : ℕ := weights markedBlocks a.val 152 j

@[no_expose] def markedPriceFast (a : Fin 16) (j : Leg 40) : ℕ :=
  ((decodedMarkedBlocks.getD (a.val / 16) #[]).getD (152 * (a.val % 16) + j.val) 0).toNat

@[csimp] theorem markedPrice_eq_fast : markedPrice = markedPriceFast := by
  funext a j
  unfold markedPrice markedPriceFast weights decodedMarkedBlocks
  rcases h : markedBlocks[a.val / 16]? with _ | p
  · have hlt : ¬(a.val / 16 < markedBlocks.size) := by
      intro hlt; rw [Array.getElem?_eq_getElem hlt] at h; cases h
    have hget : (markedBlocks.map (fun p => (Exact.Certificate.PackedData.decode p).getD #[])).getD (a.val / 16) #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hlt), Option.getD_none]
    simp [hget]
  · have hlt : a.val / 16 < markedBlocks.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
    have hget : (markedBlocks.map (fun p => (Exact.Certificate.PackedData.decode p).getD #[])).getD (a.val / 16) #[] = (Exact.Certificate.PackedData.decode p).getD #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, h]; rfl
    simp [hget]

def markedNet (a : Fin 16) (p : Fin 3) : Network 29 40 where
  faces := markedFaces (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord (markedSources.get a)) p
  owners := embedSite ∘ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer
  price := markedPrice a

def markedCheck (a : Fin 16) (p : Fin 3) :=
  let i := markedSources.get a
  let g := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i
  decide (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i=(-1) ∧ (outerRows g).length=27 ∧
    ∀ j,row ((extTable g).get j)∈centers g) && checked (markedNet a p)

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
