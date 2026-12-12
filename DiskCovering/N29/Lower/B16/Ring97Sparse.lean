module

public import DiskCovering.N29.Lower.B16.Ring97SparseData
meta import DiskCovering.N29.Lower.B16.Ring97SparseData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Sparse97
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
open Leaf.Classification.SixteenLeaf.Trace.RunBook hiding oldOwner oldHand oldSite
open scoped Classical BigOperators

def s (j:Fin 10):Fin 28:=⟨j.val,by omega⟩
def own (j:O):Fin 28:=⟨12+j.val,by omega⟩
def up (j:Fin 26):Fin 28:=⟨if j.val<10 then j.val else j.val+2,by split <;> omega⟩
def net : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 28 29:=⟨rows,own,prices.get⟩
def exterior : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 26 26:=⟨Outer.Book.originalFaces runs.get,fun j=>ownerSite j,fun _=>0⟩
def patch (i:Fin 3):Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Triple 28:=![(s 3,s 4,10),(s 6,10,11),(s 8,s 9,11)] i
theorem source :
   (∀ i,(∃ t,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (rows.get i)=(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (exterior.faces.get t)).image up) ∨
     ∃ j,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (rows.get i)=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (patch j)) ∧ ∀ f a,Aligned runs.get exterior f a:=by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem budget : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked net=true:=by native_decide

theorem ends : ∀ (a:O) (f:Bool) (i:O),oldOwner a f i=(if f then oldHand a f i+1 else oldHand a f i) ∧
    oldOwner a f (i+1)=(if f then oldHand a f i else oldHand a f i+1):=by native_decide

variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}

def Forbidden (D:PhysicalDiagram d m r) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10):Prop:=
  ∀ f a,(∀ j,W.g ((finCongr sz).symm j)=raw runs.get f a j) →
    let b:=fun j:Fin 10=>v (W.perm ((finCongr sz).symm (oldShell f a j)))
    ¬∃ x y:Fin n,({b 3,b 4,x}:Finset (Fin n))∈D.labels.1 ∧ ({b 6,x,y}:Finset (Fin n))∈D.labels.1 ∧
      ({b 8,b 9,y}:Finset (Fin n))∈D.labels.1

theorem original (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10):Forbidden D W sz:=by
  subst k
  intro f a hs
  have word:W.g=raw runs.get f a:=funext hs
  let b:=fun j:Fin 10=>v (W.perm (oldShell f a j))
  change ¬∃ x y:Fin n,({b 3,b 4,x}:Finset (Fin n))∈D.labels.1 ∧ ({b 6,x,y}:Finset (Fin n))∈D.labels.1 ∧
    ({b 8,b 9,y}:Finset (Fin n))∈D.labels.1
  rintro ⟨x,y,first,middle,last⟩
  let shift:=offset runs.get f a
  let label:=fun z:Fin 28=>if h:z.val<10 then b ⟨z.val,h⟩ else if z.val=10 then x else y
  let center:=fun z:Fin 28=>if z.val<12 then d (label z) else
    W.drawing.outer (oldOwner shift f ⟨z.val-12,by omega⟩)
  have real (j:Fin 3):(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (patch j)).image label∈D.labels.1:=by
    fin_cases j
    · simpa [patch,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row,s,label] using first
    · simpa [patch,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row,s,label] using middle
    · simpa [patch,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row,s,label] using last
  have located (j:Fin 3) (z:Fin 28) (hit:z∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (patch j)):center z=d (label z):=by
    have small:∀ j:Fin 3,∀ z∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (patch j),z.val<12:=by native_decide
    exact ite_eq_left (small j z hit)
  have cp (j:Fin 10):center (s j)=d (b j):=by simp [center,s,label,j.isLt,show j.val<12 by omega]
  have ov (i:O):center (own i)=W.drawing.outer (oldOwner shift f i):=by simp [center,own,show ¬12+i.val<12 by omega]
  have embed (z:Fin 26):center (up z)=location W.drawing (oldSite runs.get f a z):=by
    by_cases t:z.val<10
    · let j:Fin 10:=⟨z.val,t⟩
      have eq:up z=s j:=Fin.ext (by simp [up,s,j,t])
      have u:oldSite runs.get f a z=shellSite (oldShell f a j):=by simp [oldSite,j,t]
      rw [eq,u,cp,inner_loc,W.inner]
    · let j:O:=⟨z.val-10,by omega⟩
      have eq:up z=own j:=Fin.ext (by simp [up,own,j,t];omega)
      have u:oldSite runs.get f a z=ownerSite (oldOwner shift f j):=by simp [oldSite,j,shift,t]
      rw [eq,u,ov,outer_loc]
  let q:=fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (W.drawing.hand (oldHand shift f i))
  obtain ⟨g,order⟩:=ordering f _ _ (Leaf.Classification.SixteenLeaf.Trace.RunBook.shift W.drawing.ordered shift)
  apply Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.exclude net budget M.covering.1 hu q g order (fun z=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (center z))
  · intro i;rcases source.1 i with ⟨j,h⟩|⟨j,h⟩
    · have mapped:=(source.2 f a).2 j;rw [←word] at mapped
      obtain ⟨z,rod⟩:=actual_row W.drawing mapped
      refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f z,?_⟩;intro u mem
      change u∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (rows.get i) at mem;rw [h] at mem
      obtain ⟨l,ml,rfl⟩:=Finset.mem_image.mp mem;rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,embed];exact rod _ (Finset.mem_image_of_mem _ ml)
    · obtain ⟨z,_,rod⟩:=D.face_rods M.covering (real j)
      refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f z,?_⟩;intro u mem;change u∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (rows.get i) at mem;rw [h] at mem
      rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,located j u mem];exact (rod _ (Finset.mem_image_of_mem _ mem)).1
  · intro i
    have bound:=W.drawing.seam (oldHand shift f i);have ids:=ends shift f i
    change sqDist (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (center (own i))) (q i)≤r^2 ∧ sqDist (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (center (own (i+1)))) (q i)≤r^2
    simp only [q,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,ov,ids.1,ids.2];cases f <;> simp_all
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Sparse97
