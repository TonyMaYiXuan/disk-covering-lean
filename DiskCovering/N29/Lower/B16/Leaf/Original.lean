module

public import DiskCovering.N29.Lower.B16.Leaf.Faces
public import DiskCovering.N29.Lower.B16.K9.Turns
public import DiskCovering.N29.Lower.Residual.FaceRods
meta import DiskCovering.N29.Lower.B16.Leaf.Faces
meta import DiskCovering.N29.Lower.B16.K9.Turns
meta import DiskCovering.N29.Lower.Residual.FaceRods

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch StrictArcFamily TurnBox arcGap cycleNext positiveOwners switchPoint)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner)
open Residual.Bridge.Receiver.BridgeLeaf (rest NoChord)
open Residual.Receiver.BridgeLeaf.Twelve.Irregular (FaceRods face_data)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open K9.Classification.SixteenNinePlain (Ordered)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
theorem shifted {b n : ℕ} {d : Fin n→Point} {o : Fin b→Fin n} {t : TurnBox b}
    (hb : b=16) (D : StrictArcFamily o d t) (s : Slot) :
    ∃ g,Ordered (fun i : Slot => switchPoint t (finCongr hb.symm (s+i))) g := by
  subst b
  let next := fun i : Slot => i+1
  let g := fun i : Slot => 2*Real.pi*arcGap t (next i)
  have cyc : ∀ i : Slot,next i=cycleNext i := by decide +kernel
  have order : Ordered (switchPoint t) g := by
    refine ⟨fun i => boundaryPoint_sqNorm _,fun i => mul_nonneg (by positivity) (D.gap_positive _).le,
      fun i => mul_le_mul_of_nonneg_left (D.gap_capped _).le (by positivity),?_,?_⟩
    · have sum : (∑ i : Slot,arcGap t (next i))=∑ i,arcGap t i := Equiv.sum_comp (Equiv.addRight (1:Slot)) (arcGap t)
      simp only [g,←Finset.mul_sum,sum,D.degree_one,mul_one]
    · intro i
      change switchPoint t (next i)=rotatePoint (arcGap t (next i)) (switchPoint t i)
      rw [D.closed_arcs.switch_next (next i),D.closed_arcs.switch_next i,←cyc i]
      exact D.closed_arcs.arc_transport (next i)
  refine ⟨fun i => g (s+i),fun i => order.unit_length _,fun i => order.nonnegative _,fun i => order.capped _,
    (Equiv.sum_comp (Equiv.addLeft s) g).trans order.degree_one,?_⟩
  intro i
  rw [←add_assoc]
  with_unfolding_all exact order.transport (s+i)
def labels (T : Frame) (g : Run→ℕ) (b : Bool) (k : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site) : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site :=
  match slotCode k with
  | .inl s => DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b s)
  | .inr j => DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g j)

private theorem small_code : ∀ i,slotCode (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner i)=.inl i := by decide
private theorem large_code : ∀ i,slotCode (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=.inr i := by decide

def centers (g : Run→ℕ) : Finset (Finset DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site) :=
  Finset.univ.biUnion (fun j : Run => (Finset.range (g j)).image (fun k =>
    let u := ((startAt g j+k:ℕ):Slot)
    ({DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer u,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (u+1)}:Finset DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site))) ∪
  Finset.univ.image (fun j : Run =>
    ({DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk (j+1)),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer ((startAt g j+g j:ℕ):Slot)}:Finset DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=16}

structure Physical (D : PhysicalDiagram d mark r) (x : Fin n) (g : Run→ℕ) where
  label : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site ↪ Fin n
  hand : Slot→Point
  gap : Slot→ℝ
  ordered : Ordered hand gap
  rim : ∃ (hb : (positiveOwners d).card=16) (start : Slot),∀ i,label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=ownerAt D hb (start+i)
  leaf : label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9)=x
  triangles : ∀ f∈centers g,f.image label∈D.labels.1
  rods : ∀ f∈centers g,∃ w,FaceRods d r (f.image label) w
  seam : ∀ i,sqDist (d (label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i))) (hand i)≤r^2 ∧
    sqDist (d (label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (i+1)))) (hand i)=sqDist (d (label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i))) (hand i)

private theorem embed_labels (T : Frame) (g : Run→ℕ) (b : Bool) :
    Function.Injective (labels T g b) := by
  let u := T.first-(g 0:Slot)
  exact (by decide : ∀ (u : Slot) (b : Bool),Function.Injective (fun k : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site =>
    match slotCode k with | .inl s => DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b s) | .inr j => DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (u+j))) u b

/-- Positive support multiplicities and all physical rod witnesses for
the directed eleven-visit word. A single shift and sign transport the
same nine labels used by the exact central K3 runs. -/
theorem original_rods (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    {v o : Fin 9→Fin n} (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) (injective : Function.Injective o)
    (H : NoChord D) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    {x y : Fin n} (attached : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) :
    ∃ g : Run→ℕ,(∑ j,g j)=16 ∧ 2≤g 1 ∧ (∀ e : Fin 8,0<g (ordinary e)) ∧
      ∃ R : Physical D x g,R.label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0)=y ∧
        ∃ c : Fin 9,∃ b : Bool,∀ j : Fin 9,R.label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j))=v (c+(if b then -j else j)) := by
  let B := patch P hs L inc
  have size : B.size=9 := rfl
  obtain ⟨Z,py⟩ := outer_rows A B hb attached H noOOO
  obtain ⟨T,z,hw,parent,leaf,⟨c,alignment⟩,fan,allFaces,many,_⟩ :=
    DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.original A Z size attached.1 H M hu
  have count : (Finset.univ.image T.support).card=9 := by
    change (Finset.univ.image T.support).card=(Finset.univ.image o).card at many
    rwa [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin] at many
  have supp : Function.Injective T.support := by
    have h := Finset.card_image_iff.mp (show (Finset.univ.image T.support).card=(Finset.univ:Finset (Fin 9)).card by simpa using count)
    exact fun i j eq => h (Finset.mem_univ i) (Finset.mem_univ j) eq
  have bal := actual_balance z hw A.nonowners allFaces
  have first := (fan T.first).mpr ((by native_decide :
    ∀ i : Slot,∀ m : Fin 6,2≤m.val → i∈innerPairs (window i m.val)) T.first T.width hw)
  obtain ⟨paths,tour'⟩ := original_tour T hw bal (by omega) first
  obtain ⟨b,lt⟩ : ∃ b : Bool,prefixWalk T paths 16=tour b := tour'.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  have read := RunBook.read T paths hw b lt fan
  have zero := positive T paths read hw bal supp
  let hc := M.covering
  let g := word T paths
  let u := T.first-(g 0:Slot)
  let lab : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site ↪ Fin n := Function.Embedding.trans ⟨labels T g b,embed_labels T g b⟩ z.l
  let hand := fun i : Slot => switchPoint D.turns (finCongr hb.symm (u+i))
  obtain ⟨G,ord⟩ := shifted hb D.arcs u
  have all := faces T z paths read
  have atS (i : Small) : lab (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner i)=z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b i)) := by simp [lab,labels,small_code]
  have atO (i : Slot) : lab (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g i)) := by simp [lab,labels,large_code]
  have paid (f : Finset DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site) (m : f∈centers g) : f.image lab∈D.labels.1 := by
    rcases Finset.mem_union.mp m with side|turn
    · obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp side
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      simpa only [Finset.image_insert,Finset.image_singleton,atS,atO] using all.side j k (Finset.mem_range.mp hk)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp turn
      simpa only [Finset.image_insert,Finset.image_singleton,atS,atO] using all.switch j
  let R : Physical D x g := by
    refine ⟨lab,hand,G,ord,⟨hb,u,?_⟩,?_,paid,fun f h => face_data (A:=D) hc (paid f h),?_⟩
    · intro i
      rw [atO]
      change z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (u+i))=ownerAt D hb (u+i)
      exact z.rim (u+i)
    · simpa only [atS,(by decide : ∀ b,site b 9=9) b] using leaf
    · intro i
      have h := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm (u+i))
      rw [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.castNext hb.symm] at h
      obtain ⟨_,eq,bound⟩ := h
      have swap (a b : Point) : sqDist a b=sqDist b a := by unfold sqDist;ring
      simp only [atO,z.rim,owner,hand,←add_assoc,
        swap (d _) (switchPoint _ _)]
      exact ⟨bound,eq.symm⟩

  have label0 : lab (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0)=y := by
    rw [atS,(by decide : ∀ b,site b 0=0) b,parent,py]
  refine ⟨g,read.length,read.leaf,zero,R,?_,c,b,?_⟩
  · with_unfolding_all exact label0
  intro j
  have label_eq : R.label=lab := rfl
  rw [label_eq]
  rw [atS,(by decide : ∀ b j,site b (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j)=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell (if b then -j else j)) b j]
  exact alignment _
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
