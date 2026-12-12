module

public import DiskCovering.N29.Lower.B17.MarkedRing
public import DiskCovering.N29.Lower.B17.K11.Chart
public import DiskCovering.N29.Lower.Classification.AnnularPhysical
public import DiskCovering.N29.Lower.Residual.Twelve.Exterior

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing ringDebit)
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet Orientation PhysicalDiagram Rim cycleNext onBlock positiveOwners tripleEdges)
open Geometry.Basic (length sqNorm vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def atEdge (x s o : Fin n) (F : FaceSet n) (d : Fin n→Point) : ℝ :=
  pot (decide (s∈neighbors F x)) (length (scaled d s)) (length (scaled d o))
    (Geometry.Basic.SignedAngle.value (scaled d s) (scaled d o))

def flux (d : Fin n→Point) (F : FaceSet n) (x : Fin n) (e : Fin n×Fin n) :=
  (if e.1∈positiveOwners d ∧ e.2∉positiveOwners d then atEdge x e.2 e.1 F d else 0)-
  (if e.2∈positiveOwners d ∧ e.1∉positiveOwners d then atEdge x e.1 e.2 F d else 0)

def faceFlux (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (x : Fin n) (f : Finset (Fin n)) :=
  if h : f∈D.labels.1 then ∑ e∈tripleEdges (a.val ⟨f,h⟩),flux d D.labels.1 x e else 0

theorem telescope (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (x : Fin n) :
    (∑ f∈D.labels.1,faceFlux D a x f)=0 := by
  let V := flux d D.labels.1 x
  have both (e : Fin n×Fin n) : V e+V e.swap=0 := by dsimp [V,flux];ring
  have eq := a.integral V both
  have z (e : Fin n×Fin n) (h : e∈D.labels.2) : V e=0 := by
    rw [←D.listed.2.2] at h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have own (j) : D.owner j∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    simp [V,flux,own]
  rw [Finset.sum_eq_zero z] at eq
  rw [←Finset.sum_coe_sort]
  simpa only [faceFlux,dite_eq_left,Subtype.property] using eq

theorem zero_on_core (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (x : Fin n)
    (dis : Disjoint Q (positiveOwners d)) {f : Finset (Fin n)} (hf : f∈onBlock D.labels.1 Q) :
    faceFlux D a x f=0 := by
  obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hf
  rw [faceFlux,dite_eq_left mem]
  let t := a.val ⟨f,mem⟩
  have eq := (a.property.1 ⟨f,mem⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f at eq
  have h {i} (hi : i∈({t.1,t.2.1,t.2.2}:Finset (Fin n))) : i∉positiveOwners d :=
    Finset.disjoint_left.mp dis (sub (eq ▸ hi))
  apply Finset.sum_eq_zero
  intro e he
  change e∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp [flux,h (by simp : t.1∈({t.1,t.2.1,t.2.2}:Finset (Fin n))),
    h (by simp : t.2.1∈({t.1,t.2.1,t.2.2}:Finset (Fin n))),h (by simp : t.2.2∈({t.1,t.2.1,t.2.2}:Finset (Fin n)))]

/-- The true single-owner faces need the reflected SSO chart. The ordered
shell boundary points give the old shell, the next shell, and their fixed owner. -/
def shellFace (T : Original D Q) (i : Fin 11) : Finset (Fin n) := {T.v i,T.v (finRotate 11 i),T.o i}

def shellDebit (T : Original D Q) (i : Fin 11) : ℝ :=
  shellPay (length (scaled d (T.v i)))+
    (if i∈T.marked then markPay (length (scaled d (T.v i))) (length (vsub (scaled d (T.v i)) (scaled d T.x)))
      (sqNorm (scaled d T.x)) else 0)

def ownerTurn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) : ℝ :=
  Geometry.Basic.VectorAngle.angle (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (nextOwner i)))

theorem border_turn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (L : CappedMinimum 29 n r d) : 2*Real.pi≤∑ i,ownerTurn D hb i := by
  have h := DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D L (by omega)
  have aux {k : ℕ} (same : k=17) (o : Fin k→Fin n) :
      (∑ j,Geometry.Basic.VectorAngle.angle (scaled d (o j)) (scaled d (o (cycleNext j))))=
      ∑ i : Slot,Geometry.Basic.VectorAngle.angle (scaled d (o (finCongr same.symm i)))
        (scaled d (o (finCongr same.symm (nextOwner i)))) := by
    subst k
    have next : ∀ i : Slot,cycleNext i=nextOwner i := by decide
    simp [next]
  exact h.trans_eq (aux hb D.owner)

theorem ring_debits (D : PhysicalDiagram d mark r) (T : MarkedRing D Q k) (hb : (positiveOwners d).card=17) :
    (∑ i,ringDebit T i)+(∑ j,ownerPay (length (scaled d (ownerAt D hb j))))=
      totalPay d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) (neighbors D.labels.1 T.x∩shell Q (positiveOwners d) D.labels.1) T.x := by
  unfold ringDebit totalPay
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←T.image,←T.labels.2.1,←(rim17 D hb).2.1]
  have whole : (Finset.univ.filter (fun i : Fin k => i∈T.marked))=T.marked := by ext; simp
  rw [whole,Finset.sum_image (fun _ _ _ _ h => T.labels.1 h),Finset.sum_image (fun _ _ _ _ h => (rim17 D hb).1 h),
    Finset.sum_image (fun _ _ _ _ h => T.labels.1 h)]
  ring

theorem debits (D : PhysicalDiagram d mark r) (T : Original D Q) (hb : (positiveOwners d).card=17) :
    (∑ i,shellDebit T i)+(∑ j,ownerPay (length (scaled d (ownerAt D hb j))))=
      totalPay d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) (neighbors D.labels.1 T.x) T.x := by
  unfold shellDebit totalPay
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←T.labels.2.1,←T.image,←(rim17 D hb).2.1]
  have whole : (Finset.univ.filter (fun i : Fin 11 => i∈T.marked))=T.marked := by ext; simp
  rw [whole,Finset.sum_image (fun _ _ _ _ h => T.labels.1 h),Finset.sum_image (fun _ _ _ _ h => (rim17 D hb).1 h),
    Finset.sum_image (fun _ _ _ _ h => T.labels.1 h)]
  ring
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
