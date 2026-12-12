module

public import DiskCovering.N29.Lower.B16.Leaf.Route
public import DiskCovering.N29.Lower.B16.Leaf.Marked

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open scoped Classical BigOperators
noncomputable section
private theorem face_get {m : ℕ} {α : Type*} (F : Fin m→α) (i : Fin m) : (Vector.ofFn F).get i=F i := by
  change (Vector.ofFn F)[i.val]=F i
  exact Vector.getElem_ofFn i.isLt

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {x y : Fin n} {v : Fin 9→Fin n}
def label (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (u : Fin 3→Fin n) (i : Fin 29) : Fin n :=
  match kind i with
  | .inl k => S.ring.label (oldSite S.g (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.back S.g) k)
  | .inr k => u k
def V (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (j : Fin 9) :=
  S.ring.label (oldSite S.g (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.back S.g) (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j)))
theorem shell_eq (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (u : Fin 3→Fin n) (j : Fin 9) : label S u (sh j)=V S j := by
  simp only [sh,label,kind_site,V]
theorem deep_eq (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (u : Fin 3→Fin n) (h : Fin 3) : label S u (dep h)=u h := by
  simp only [label,kind_deep]

/-- Rows 0--12 and 13--39 are placed on one physical label function;
both mirrored annular centers and the three deep centers have one sign. -/
theorem marked_exclude (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (a : Fin 16) (addr : markedSources.get a=S.idx)
    (u : Fin 3→Fin n) (p : Fin 3)
    (tri : ∀ j,(row (central p j)).image (label S u)∈D.labels.1)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (ok : markedCheck a p=true) : False := by
  let g := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord S.idx
  let B := S.geometry
  let f := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.back S.g
  let c := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (label S u j))
  have ext (j : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site) : c (embedSite j)=B.center j := by
    dsimp only [c,B,label];rw [kind_site,S.centers_eq]
  obtain ⟨base,test⟩ := Bool.and_eq_true_iff.mp ok
  have all := (of_decide_eq_true base).2.2
  rw [addr] at all
  apply exclude (markedNet a p) test hc.1 hu B.anchor B.angle B.order c
  · intro j
    change ∃ w,∀ k∈row ((markedFaces (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord (markedSources.get a)) p).get j),sqDist (c k) w≤r^2
    rw [addr]
    simp only [markedFaces,face_get]
    split_ifs with side
    · let h : Fin 13 := ⟨j.val,side⟩
      obtain ⟨w,_,rods,_⟩ := Residual.Receiver.BridgeLeaf.Twelve.Irregular.face_data (A:=D) hc (tri h)
      refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun k hk => ?_⟩
      dsimp only [c];rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
      exact rods _ (Finset.mem_image_of_mem _ hk)
    · let h : Fin 27 := ⟨j.val-13,by omega⟩
      let t := (extTable g).get h
      obtain ⟨w,rods⟩ := B.face (row t) (all h)
      refine ⟨w,?_⟩
      intro k hk
      change k∈row (embedTriple t) at hk
      simp only [row,embedTriple,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> rw [ext] <;> apply rods <;> simp [row]
  · intro i
    simpa only [markedNet,Function.comp_apply,ext] using B.seam i
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
