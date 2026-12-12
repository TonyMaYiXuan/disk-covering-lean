module

public import DiskCovering.N29.Lower.B16.K10.AreaWallet
public import DiskCovering.N29.Lower.B16.K11.BoundaryDiscount
public import DiskCovering.N29.Lower.B16.K10.DiskComplete
public import DiskCovering.N29.Lower.B16.K10.DiskFootprint
meta import DiskCovering.N29.Lower.B16.K10.AreaWallet
meta import DiskCovering.N29.Lower.B16.K11.BoundaryDiscount
meta import DiskCovering.N29.Lower.B16.K10.DiskComplete
meta import DiskCovering.N29.Lower.B16.K10.DiskFootprint

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Boundary
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient dist_orient)
open K11.Classification.SixteenRingCore.Eleven.Annular.Discount (tangent slope intercept)
open Fin.NatCast
open scoped BigOperators
abbrev Shape := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Id
abbrev Face := Fin 14
def faceRows : Vector (Array (Finset (Fin 13))) 3213 := Vector.ofFn fun i =>
  let code := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat
  ((TenDisk.Catalog.triples.zipIdx.filter (fun q=>code.testBit (285-q.2))).map Prod.fst).toArray
def faceAt (s : Shape) (f : Face) := (faceRows.get s).getD f.val ∅
def slot (s : Shape) (j : Shell) : Face := ((List.finRange 14).find? fun k =>
  decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j ∈ faceAt s k ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite (j+1) ∈ faceAt s k)).getD 0
def third (s : Shape) (j : Shell) : Fin 13 := ((List.finRange 13).find? fun q =>
  decide (q ∈ faceAt s (slot s j) ∧ q ≠ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j ∧ q ≠ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite (j+1))).getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem atlas : ∀ s : Shape,
    (∀ j, faceAt s (slot s j) = {DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite (j+1),third s j}) ∧
    (∀ f : Face, ((Finset.univ : Finset Shell).filter (fun j => slot s j=f)).card ≤ 2) ∧
    Function.Injective (faceAt s) ∧ Finset.univ.image (faceAt s) = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source s := by native_decide

structure Bound (x : Shell → Point) (r : ℝ) where
  discount : Shell → ℝ
  nonnegative : ∀ j,0 ≤ discount j
  cap : poly x + (∑ j,discount j)/2 ≤ 14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  prices : ∀ j, ∀ u v : ℚ, 0<u → 0<v →
    ((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(intercept u v:ℝ))*r^2 -
      (slope u v:ℝ)*sqDist (x j) (x (j+1)) ≤ discount j

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}
variable {row : Row} {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}
private theorem fibers (s : Shape) (weights : Face → ℝ) (positive : ∀ f,0 ≤ weights f) :
    ∑ j : Shell,weights (slot s j) ≤ 2 * ∑ f : Face,weights f := by
  let C := fun f : Face => Finset.univ.filter (fun j : Shell => slot s j=f)
  have bound (f : Face) : ∑ j ∈ C f, weights (slot s j) ≤ 2*weights f := by
    have cost : (∑ j ∈ C f, weights (slot s j)) = ((C f).card:ℝ)*weights f := by
      calc
        _ = ∑ _j ∈ C f,weights f := by
          apply Finset.sum_congr rfl
          intro j mem
          rw [(Finset.mem_filter.mp mem).2]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    rw [cost]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (atlas s).2.1 f) (positive f)
  have collect : (∑ f : Face,∑ j ∈ C f,weights (slot s j)) = ∑ j : Shell,weights (slot s j) :=
    Finset.sum_fiberwise_of_maps_to (fun j (_ : j ∈ (Finset.univ : Finset Shell)) => Finset.mem_univ (slot s j)) _
  rw [← collect,Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _ => bound f)

private theorem addresses : ∀ (s a x : Shell) (r f b : Bool), ∃ (p : Shell) (flip : Bool),
    ∀ j : Shell, (if r then s-(DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a (if b then x-j else x+j))
      else (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a (if b then x-j else x+j))+s) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p flip j := by native_decide

theorem measured (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl)
    (Z : Frame W.drawing row x f a) (M : CappedMinimum 29 n r d)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    Nonempty (Bound (Z.z ∘ shell) r) := by
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  let s := L.index
  let faceLabel := fun j : Face => (faceAt s j).map L.label
  let mass := fun j : Face => DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faceLabel j)
  let A : ℝ := DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  let slack := fun j => A*r^2-mass j
  have image : Finset.univ.image faceLabel = onBlock D.labels.1 Q := by
    rw [← L.faces,← (atlas s).2.2.2,Finset.image_image]
    rfl
  have injective : Function.Injective faceLabel := (Finset.map_injective L.label).comp (atlas s).2.2.1
  have mem (f : Face) : faceLabel f ∈ D.labels.1 :=
    (Finset.mem_filter.mp (image ▸ Finset.mem_image_of_mem faceLabel (Finset.mem_univ f))).1
  have positive (f : Face) : 0 ≤ slack f :=
    sub_nonneg.mpr (DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering (mem f))
  have sum : poly (d ∘ v) = ∑ f : Face,mass f := by
    have st := identity T
    have rot : ∀ j : Shell,finRotate 10 j=j+1 := by decide
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    simp_rw [rot] at st
    unfold poly
    simp only [Function.comp_apply,←Finset.sum_div]
    rw [st,Finset.sum_div,←image,Finset.sum_image injective.injOn]
    apply Finset.sum_congr rfl
    intro f _
    simp only [mass,DiskCovering.N29.Lower.Classification.BlockStokes.mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (mem f),abs_of_pos (pos ⟨_,mem f⟩)]
  have mpos (f : Face) : 0 ≤ mass f := by
    simp only [mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (mem f)]
    exact div_nonneg (pos _).le (by norm_num)

  have shellCap : poly (Z.z ∘ shell) ≤ ∑ j : Face,mass j := by
    apply (le_abs_self _).trans
    rw [frame_area W Z,sum,abs_of_nonneg (Finset.sum_nonneg fun j _ => mpos j)]
  obtain ⟨p,rev,which⟩ := addresses (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.start L.pose) a x.start (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.reverse L.pose) f x.flip
  let perm := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p rev
  let edge := if rev then DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (p-1) true else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p false
  have pair (j : Shell) : (perm j = edge j ∧ perm (j+1)=edge j+1) ∨
      (perm j = edge j+1 ∧ perm (j+1)=edge j) := by
    cases rev with
    | false =>
      left
      constructor
      · simp [perm,edge]
      · simp [perm,edge,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,add_assoc]
    | true => right; constructor <;> simp [perm,edge,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin] <;> abel
  let rim := fun j : Shell => d (L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j))
  have actual (j : Shell) : Z.z (shell j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (rim (perm j)) := by
    rw [Z.shellAt,W.inner]
    have address : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.inverseShell L.pose (pose x f a j) = perm j := by
      simpa [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.inverseShell,pose,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.position,perm,Fin.val_natCast,Nat.mod_eq_of_lt j.isLt] using which j
    have side := L.shell (perm j)
    rw [←address,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.inverseShell_eq] at side
    rw [address] at side
    exact congrArg (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d i)) side.symm
  have side (j : Shell) : sqDist (Z.z (shell j)) (Z.z (shell (j+1))) =
      sqDist (rim (edge j)) (rim (edge j+1)) := by
    rw [actual,actual,dist_orient]
    rcases pair j with H | H
    · rw [H.1,H.2]
    · rw [H.1,H.2,sqDist_swap]
  have pay (j : Shell) (u v : ℚ) (hu : 0<u) (hv : 0<v) :
      mass (slot s j) ≤ (slope u v:ℝ)*sqDist (rim j) (rim (j+1))+(intercept u v:ℝ)*r^2 := by
    let c' := third s j
    have sides : faceLabel (slot s j) = {L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j),L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite (j+1)),L.label c'} := by
      simp [faceLabel,(atlas s).1 j,c']
    have hf := mem (slot s j)
    rw [sides] at hf
    obtain ⟨w0,_,rod⟩ := D.face_rods M.covering hf
    have step (i) (hit : i∈({L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j),L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite (j+1)),L.label c'} : Finset (Fin n))) :
        sqDist (d i) w0 ≤ r^2 := (rod i hit).1
    unfold mass
    rw [sides,DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos hf]
    exact tangent _ _ _ w0 r hu hv (step _ (by simp)) (step _ (by simp)) (step _ (by simp))
  refine ⟨⟨fun j => slack (slot s (edge j)),fun j => positive _,?_,?_⟩⟩
  · rw [edge.sum_comp (fun j => slack (slot s j))]
    have budget := fibers s slack positive
    have sumSlack : (∑ f : Face,slack f) = 14*A*r^2-∑ f : Face,mass f := by
      simp [slack,Finset.sum_sub_distrib]; ring
    rw [sumSlack] at budget
    change poly (Z.z ∘ shell) + _/2 ≤ 14*A*r^2
    linarith only [shellCap,budget]
  · intro j u v hu hv
    simp only [Function.comp_apply,side]
    change (A-_)*r^2-_ ≤ A*r^2-mass (slot s (edge j))
    linarith only [pay (edge j) u v hu hv]

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Boundary
