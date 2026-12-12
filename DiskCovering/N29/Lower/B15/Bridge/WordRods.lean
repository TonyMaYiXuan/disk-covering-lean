module

public import DiskCovering.N29.Lower.B15.Bridge.WordRoute
public import DiskCovering.N29.Lower.Residual.Orbit00Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch StrictArcFamily TurnBox arcGap arcTurnCap cycleNext positiveOwners switchPoint)
open Geometry.Basic (sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped Classical BigOperators Fin.NatCast
noncomputable section

structure Ordered (q : Slot→Point) (a : Slot→ℝ) : Prop where
  unit_length : ∀ i,sqNorm (q i)=1
  nonnegative : ∀ i,0≤a i
  capped : ∀ i,a i≤2*Real.pi*(arcTurnCap:ℝ)
  degree_one : ∑ i,a i=2*Real.pi
  transport : ∀ i,q (i+1)=Residual.Receiver00.rotate (a i) (q i)

theorem shifted {b n : ℕ} {d : Fin n→Point} {o : Fin b→Fin n} {t : TurnBox b}
    (hb : b=15) (D : StrictArcFamily o d t) (s : Slot) :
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
def labels (T : Frame) (g : Run→ℕ) (b : Bool) (k : Site) : Site :=
  match slotCode k with
  | .inl s => inner (site b s)
  | .inr j => outer (owner T g j)

private theorem small_code : ∀ i,slotCode (inner i)=.inl i := by decide
private theorem large_code : ∀ i,slotCode (outer i)=.inr i := by decide

def centers (g : Run→ℕ) : Finset (Finset Site) :=
  Finset.univ.biUnion (fun j : Run => (Finset.range (g j)).image (fun k =>
    let u := ((startAt g j+k:ℕ):Slot)
    ({inner (walk j),outer u,outer (u+1)}:Finset Site))) ∪
  Finset.univ.image (fun j : Run =>
    ({inner (walk j),inner (walk (j+1)),outer ((startAt g j+g j:ℕ):Slot)}:Finset Site))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}

structure Ring (D : PhysicalDiagram d mark r) (x : Fin n) (g : Run→ℕ) where
  label : Site ↪ Fin n
  hand : Slot→Point
  gap : Slot→ℝ
  ordered : Ordered hand gap
  rim : ∃ (hb : (positiveOwners d).card=15) (start : Slot),∀ i,label (outer i)=DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (start+i)
  leaf : label (inner 10)=x
  triangles : ∀ f∈centers g,f.image label∈D.labels.1
  rods : ∀ f∈centers g,∃ w,FaceRods d r (f.image label) w
  seam : ∀ i,sqDist (d (label (outer i))) (hand i)≤r^2 ∧
    sqDist (d (label (outer (i+1)))) (hand i)=sqDist (d (label (outer i))) (hand i)

theorem embed_labels (T : Frame) (g : Run→ℕ) (b : Bool) :
    Function.Injective (labels T g b) := by
  let u := T.first-(g 0:Slot)
  exact (by decide : ∀ (u : Slot) (b : Bool),Function.Injective (fun k : Site =>
    match slotCode k with | .inl s => inner (site b s) | .inr j => outer (u+j))) u b


theorem raw {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}
    {Z : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.Carriers D Q hb P hk} {T : Frame} {Y : Realization D hb (rows T)}
    (p : Physical Z T Y) (g : Run→ℕ) (b : Bool) (fs : Faces T Y b g) (hc : covers n d r) :
    ∃ R : Ring D Z.x g,R.label=(Function.Embedding.trans ⟨labels T g b,embed_labels T g b⟩ Y.l) ∧
      R.hand=(fun i => DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.handover D hb (owner T g i)) := by
  let u := T.first-(g 0:Slot)
  let lab : Site ↪ Fin n := Function.Embedding.trans ⟨labels T g b,embed_labels T g b⟩ Y.l
  let hand := fun i : Slot => switchPoint D.turns (finCongr hb.symm (u+i))
  obtain ⟨G,ord⟩ := shifted hb D.arcs u
  have atS (i : Small) : lab (inner i)=Y.l (inner (site b i)) := by simp [lab,labels,small_code]
  have atO (i : Slot) : lab (outer i)=Y.l (outer (owner T g i)) := by simp [lab,labels,large_code]
  have paid (f : Finset Site) (m : f∈centers g) : f.image lab∈D.labels.1 := by
    rcases Finset.mem_union.mp m with side|turn
    · obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp side
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      simpa only [Finset.image_insert,Finset.image_singleton,atS,atO] using fs.side j k (Finset.mem_range.mp hk)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp turn
      simpa only [Finset.image_insert,Finset.image_singleton,atS,atO] using fs.switch j
  have castNext {t : ℕ} (h : 15=t) (j : Slot) : cycleNext (finCongr h j)=finCongr h (j+1) := by
    subst t;exact (by decide : ∀ j : Slot,cycleNext j=j+1) j
  refine ⟨⟨lab,hand,G,ord,⟨hb,u,?_⟩,?_,paid,fun f h => face_data (A:=D) hc (paid f h),?_⟩,rfl,rfl⟩
  · intro i
    rw [atO]
    change Y.l (outer (u+i))=DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (u+i)
    exact Y.rim (u+i)
  · simpa only [atS,(by decide : ∀ b,site b 10=10) b] using p.leaf
  · intro i
    have h := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm (u+i))
    rw [castNext hb.symm] at h
    obtain ⟨_,eq,bound⟩ := h
    simpa only [atO,Y.rim,owner,hand,←add_assoc,sqDist_swap (d _) (switchPoint _ _),DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner,u] using And.intro bound eq.symm

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook
