module

public import DiskCovering.N29.Lower.B15.FullWinding
public import DiskCovering.N29.Lower.B15.K12.PositiveGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open Geometry.Basic (cross vsmul vsub)
open Geometry.Rod (orient)
open Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section

/-- The order in the cone can be reflex. Both intermediate rays divide the same sector. -/
theorem same_sector {u p t w : Point} (up : 0<cross u p) (pw : 0<cross p w)
    (ut : 0<cross u t) (tw : 0<cross t w) :
    angle u p+angle p w=angle u t+angle t w := by
  rcases lt_trichotomy (cross u w) 0 with h|h|h
  · have wu : 0<cross w u := by dsimp [cross] at h ⊢;linarith
    linarith only [three_angles_eq_two_pi up pw wu,three_angles_eq_two_pi ut tw wu]
  · rw [angle_add_eq_pi_of_cross_zero up pw h,angle_add_eq_pi_of_cross_zero ut tw h]
  · rw [angle_add_of_cross_pos up pw h,angle_add_of_cross_pos ut tw h]

def baseAngle (B X Y : Point) := angle (vsub X B) (vsub Y B)
def radialAngle (B X : Point) := baseAngle B X (0,0)

/-- An oriented pair ABS, BCS and the origin split the same angle at B. -/
theorem middle {A B C S : Point} (ab : 0<cross A B) (bc : 0<cross B C)
    (l : 0<orient A B S) (r : 0<orient B C S) :
    baseAngle B A S+baseAngle B C S=radialAngle B A+radialAngle B C := by
  have sw : 0<cross (vsub S B) (vsub A B) := by dsimp [orient,cross,vsub] at l ⊢;nlinarith only [l]
  have cw : 0<cross (vsub C B) (vsub (0,0) B) := by dsimp [cross,vsub] at bc ⊢;nlinarith only [bc]
  have wa : 0<cross (vsub (0,0) B) (vsub A B) := by dsimp [cross,vsub] at ab ⊢;nlinarith only [ab]
  have sector:=same_sector r sw cw wa
  dsimp only [baseAngle,radialAngle]
  rw [angle_symm (vsub A B) (vsub S B),angle_symm (vsub A B) (vsub (0,0) B)]
  linarith only [sector]

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}
def center (r : ℝ) (d : Fin n→Point) (x : Fin n) := vsmul r⁻¹ (d x)
def outer (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (i : O) := center r d (ownerAt D hb i)

theorem ray_positive (M : CappedMinimum 29 n r d) (rp : 0<r) {hb : (positiveOwners d).card=15} (i : O) :
    0<cross (outer D hb i) (outer D hb (i+1)) := by
  let j:=slot hb i
  have f:=DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M D.arcs (D.listed.1.ne (DiskCovering.N29.Lower.Classification.AnnularPrice.next_ne (by omega) j))
  have h : 0<cross (d (ownerAt D hb i)) (d (ownerAt D hb (i+1))) := by
    change 0<cross (d (D.owner (slot hb i))) (d (D.owner (cycleNext (slot hb i)))) at f
    have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
    rw [next] at f
    exact f
  have scale (a b : Point) : cross (vsmul r⁻¹ a) (vsmul r⁻¹ b)=r⁻¹^2*cross a b := by
    dsimp [cross,vsmul];ring
  change 0<cross (vsmul r⁻¹ _) (vsmul r⁻¹ _)
  rw [scale];exact mul_pos (sq_pos_of_pos (inv_pos.mpr rp)) h

theorem soo_positive (M : CappedMinimum 29 n r d) (rp : 0<r) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T)
    (apart : Disjoint Q (positiveOwners d)) (i : O) :
    0<orient (outer D hb i) (outer D hb (i+1)) (center r d (v (T.side i))) := by
  let a:=ownerAt D hb i
  let b:=ownerAt D hb (i+1)
  let s:=v (T.side i)
  have mem (k) : ownerAt D hb k∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have isQ : s∈Q := (Finset.mem_filter.mp (A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ (T.side i)))).1
  have no := Finset.disjoint_left.mp apart isQ
  have ab : a≠b := D.listed.1.ne ((slot hb).injective.ne ((by decide : ∀ i : O,i≠i+1) i))
  have face : ({a,b,s}:Finset (Fin n))∈D.labels.1 := by
    have f:=A.rimFaces (slot hb i)
    have eq : side D A.third (slot hb i)={a,b,s} := by
      have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
      change ({A.third (slot hb i),D.owner (slot hb i),D.owner (cycleNext (slot hb i))}:Finset (Fin n))={a,b,s}
      rw [R.address.rim i,next]
      ext t
      simp only [a,b,s,ownerAt,Finset.mem_insert,Finset.mem_singleton]
      tauto
    exact eq ▸ f
  have edge : (a,b)∈D.labels.2 := by
    have f : (D.owner (slot hb i),D.owner (cycleNext (slot hb i)))∈D.labels.2 := D.listed.2.2 ▸ Finset.mem_image_of_mem (fun j=>(D.owner j,D.owner (cycleNext j))) (Finset.mem_univ (slot hb i))
    have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
    rw [next] at f
    exact f
  obtain ⟨U,pos⟩:=D.incidences.recurs.original_orientation M
  have as : a≠s := fun eq => no (eq ▸ (show a∈positiveOwners d from mem i))
  have bs : b≠s := fun eq => no (eq ▸ (show b∈positiveOwners d from mem (i+1)))
  have physical := rim_raw U ab as bs edge face
  rw [raw,dite_eq_left face] at physical
  have above : 0<orient (d a) (d b) (d s) := by linarith only [physical,pos ⟨_,face⟩]
  change 0<orient (vsmul r⁻¹ (d a)) (vsmul r⁻¹ (d b)) (vsmul r⁻¹ (d s))
  have scale (x y z : Point) : orient (vsmul r⁻¹ x) (vsmul r⁻¹ y) (vsmul r⁻¹ z)=r⁻¹^2*orient x y z := by
    dsimp [orient,cross,vsub,vsmul];ring
  rw [scale];exact mul_pos (sq_pos_of_pos (inv_pos.mpr rp)) above

/-- For the left and right edge of one double run, the selected endpoint is
the same physical B. Keeping these as two terms preserves the per-edge invoice. -/
def correction (A B S : Point) := radialAngle B A-baseAngle B A S

theorem cancel (M : CappedMinimum 29 n r d) (rp : 0<r) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T)
    (apart : Disjoint Q (positiveOwners d)) {i : O} (repeatSide : T.side i=T.side (i+1)) :
    let X:=outer D hb
    let s:=center r d (v (T.side i))
    correction (X i) (X (i+1)) s+correction (X (i+1+1)) (X (i+1)) s=0 := by
  have a:=soo_positive M rp R apart i
  have b:=soo_positive M rp R apart (i+1)
  rw [←repeatSide] at b
  have f:=middle (ray_positive M rp i) (ray_positive M rp (i+1)) a b
  dsimp only [correction]
  linarith only [f]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
