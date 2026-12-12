module

public import DiskCovering.N29.Lower.Residual.Bridge.PhysicalWord
public import DiskCovering.N29.Lower.Residual.FaceRods
public import DiskCovering.N29.Lower.Residual.Orbit00Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def labels (T : Frame) (g : Run→ℕ) (b : Bool) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site :=
  match slotCode k with
  | .inl s => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site b s)
  | .inr j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (owner T g j)

private theorem small_code : ∀ i,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner i)=.inl i := by decide
private theorem large_code : ∀ i,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=.inr i := by decide

def centers (g : Run→ℕ) : Finset (Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :=
  Finset.univ.biUnion (fun j : Run => (Finset.range (g j)).image (fun k =>
    let u := ((startAt g j+k:ℕ):Slot)
    ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk j),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u+1)}:Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))) ∪
  Finset.univ.image (fun j : Run =>
    ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk j),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (j+1)),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer ((startAt g j+g j:ℕ):Slot)}:Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

structure Physical (D : PhysicalDiagram d mark r) (x : Fin n) (g : Run→ℕ) where
  label : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site ↪ Fin n
  hand : Slot→Point
  gap : Slot→ℝ
  ordered : OrderedAnchors hand gap
  rim : ∃ (hb : (positiveOwners d).card=17) (start : Slot),∀ i,label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=ownerAt D hb (start+i)
  leaf : label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9)=x
  triangles : ∀ f∈centers g,f.image label∈D.labels.1
  rods : ∀ f∈centers g,∃ w,FaceRods d r (f.image label) w
  seam : ∀ i,sqDist (d (label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))) (hand i)≤r^2 ∧
    sqDist (d (label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (i+1)))) (hand i)=sqDist (d (label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))) (hand i)

private theorem embed_labels (T : Frame) (g : Run→ℕ) (b : Bool) :
    Function.Injective (labels T g b) := by
  let u := T.first-(g 0:Slot)
  exact (by decide : ∀ (u : Slot) (b : Bool),Function.Injective (fun k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site =>
    match slotCode k with | .inl s => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site b s) | .inr j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u+j))) u b

theorem original_rods {x : Fin n} (R : Remaining D Q hb x)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (hc : covers n d r) :
    ∃ g : Run→ℕ,(∑ j,g j)=17 ∧ 2≤g 1 ∧ (Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)).card≤1 ∧
      Nonempty (Physical D x g) := by
  obtain ⟨T,z,L,b,read,zero,leaf,_,_,_⟩ := original R P hs
  let g := word T L
  let u := T.first-(g 0:Slot)
  let lab : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site ↪ Fin n := Function.Embedding.trans ⟨labels T g b,embed_labels T g b⟩ z.l
  let hand := fun i : Slot => switchPoint D.turns (finCongr hb.symm (u+i))
  obtain ⟨G,ord⟩ := shifted hb D.arcs u
  have all := faces T z L read
  have atS (i : Small) : lab (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner i)=z.l (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site b i)) := by simp [lab,labels,small_code]
  have atO (i : Slot) : lab (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=z.l (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (owner T g i)) := by simp [lab,labels,large_code]
  have paid (f : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) (m : f∈centers g) : f.image lab∈D.labels.1 := by
    rcases Finset.mem_union.mp m with side|turn
    · obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp side
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      simpa only [Finset.image_insert,Finset.image_singleton,atS,atO] using all.side j k (Finset.mem_range.mp hk)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp turn
      simpa only [Finset.image_insert,Finset.image_singleton,atS,atO] using all.switch j
  refine ⟨g,read.length,read.leaf,zero,⟨lab,hand,G,ord,⟨hb,u,fun i => (atO i).trans (z.rim _)⟩,?_,paid,fun f h => face_data (A:=D) hc (paid f h),?_⟩⟩
  · simpa only [atS,(by decide : ∀ b,site b 9=9) b] using leaf
  · intro i
    have h := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm (u+i))
    rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm] at h
    obtain ⟨_,eq,bound⟩ := h
    have swap (a b : Point) : sqDist a b=sqDist b a := by unfold sqDist;ring
    simp only [atO,z.rim,owner,hand,←add_assoc,
      swap (d _) (switchPoint _ _)]
    exact ⟨bound,eq.symm⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
