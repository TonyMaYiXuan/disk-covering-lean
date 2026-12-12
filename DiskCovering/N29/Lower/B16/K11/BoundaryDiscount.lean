module

public import DiskCovering.N29.Lower.B16.K11.AreaPhysical
public import DiskCovering.N29.Lower.B16.K11.CoreSource
meta import DiskCovering.N29.Lower.B16.K11.AreaPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped BigOperators
open Fin.NatCast

def slope (u v : ℚ) := (u+(v-1/v)/2)/4
def intercept (u v : ℚ) := 1/(4*u)+1/(2*v)

private theorem young (p q : Point) {s : ℝ} (hs : 0<s) :
    |cross p q| ≤ (s^2*sqNorm p+sqNorm q)/(2*s) := by
  have pos : 0 < 2*s := by positivity
  have hp : cross p q ≤ (s^2*sqNorm p+sqNorm q)/(2*s) := by
    apply (le_div_iff₀ pos).mpr
    dsimp [cross,sqNorm]
    nlinarith only [sq_nonneg (s*p.1-q.2),sq_nonneg (s*p.2+q.1)]
  have hn : -cross p q ≤ (s^2*sqNorm p+sqNorm q)/(2*s) := by
    apply (le_div_iff₀ pos).mpr
    dsimp [cross,sqNorm]
    nlinarith only [sq_nonneg (s*p.1+q.2),sq_nonneg (s*p.2-q.1)]
  exact abs_le.mpr ⟨by linarith only [hn],hp⟩

theorem tangent (a b c w : Point) (r : ℝ) {u v : ℚ} (posU : 0<u) (posV : 0<v)
    (ha : sqDist a w ≤ r^2) (hb : sqDist b w ≤ r^2) (hc : sqDist c w ≤ r^2) :
    |Geometry.Rod.orient a b c|/2 ≤ (slope u v:ℝ)*sqDist a b+(intercept u v:ℝ)*r^2 := by
  let e := vsub b a
  let c' := vsub c w
  let m : Point := ((a.1+b.1)/2-w.1,(a.2+b.2)/2-w.2)
  have u0 : 0 < (u : ℝ) := by exact_mod_cast posU
  have v0 : 0 < (v : ℝ) := by exact_mod_cast posV
  have v2 : 0 < (v:ℝ)/2 := by positivity
  have ec : sqNorm c' ≤ r^2 := hc
  have edge : sqNorm e = sqDist a b := by dsimp [e,vsub,sqNorm,sqDist]; ring
  have mass : sqNorm m ≤ r^2-sqNorm e/4 := by
    dsimp [m,e,sqNorm,vsub,sqDist] at ha hb ⊢
    nlinarith only [ha,hb]
  have det : Geometry.Rod.orient a b c = cross e c' - cross e m := by
    dsimp [Geometry.Rod.orient,e,c',m,vsub,cross]; ring
  have l := young e c' u0
  have h := young e m v2
  have low := div_le_div_of_nonneg_right (add_le_add_left ec ((u:ℝ)^2*sqNorm e)) (show 0 ≤ 2*(u:ℝ) by positivity)
  have high := div_le_div_of_nonneg_right (add_le_add_left mass (((v:ℝ)/2)^2*sqNorm e)) (show 0 ≤ 2*((v:ℝ)/2) by positivity)
  rw [add_comm (sqNorm c'),add_comm (r^2:ℝ)] at low
  rw [add_comm (sqNorm m),add_comm (r^2-sqNorm e/4)] at high
  have first := l.trans low
  have second := h.trans high
  rw [det]
  calc
    |cross e c'-cross e m|/2 ≤
        (((u:ℝ)^2*sqNorm e+r^2)/(2*(u:ℝ))+(((v:ℝ)/2)^2*sqNorm e+(r^2-sqNorm e/4))/(2*((v:ℝ)/2)))/2 := by
      linarith only [abs_sub (cross e c') (cross e m),first,second]
    _ = (slope u v:ℝ)*sqDist a b+(intercept u v:ℝ)*r^2 := by
      rw [edge]; unfold slope intercept; push_cast
      field_simp [ne_of_gt u0,ne_of_gt v0]; ring

abbrev Shape := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape
abbrev Face := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face

def slot (s : Shape) (j : S) : Face :=
  ((List.finRange 13).find? (fun f => decide (shellSite j ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f ∧
    shellSite (j+1) ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f))).getD 0

def third (s : Shape) (j : S) : Fin 13 :=
  ((List.finRange 13).find? (fun q => decide (q ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s (slot s j) ∧
    q ≠ shellSite j ∧ q ≠ shellSite (j+1)))).getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem atlas : ∀ s : Shape,
    (∀ j, DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s (slot s j) = {shellSite j,shellSite (j+1),third s j}) ∧
    (∀ f : Face, ((Finset.univ : Finset S).filter (fun j => slot s j=f)).card ≤ 2) ∧
    Function.Injective (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s) ∧
    Finset.univ.image (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s) = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.template s.val := by native_decide

structure Bound (x : S → Point) (shell : ℝ) where
  discount : S → ℝ
  nonnegative : ∀ j,0 ≤ discount j
  cap : shell + (∑ j,discount j)/2 ≤ 13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*(Root.cap:ℝ)^2
  prices : ∀ j, ∀ u v : ℚ, 0<u → 0<v →
    ((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(intercept u v:ℝ))*(Root.cap:ℝ)^2 -
      (slope u v:ℝ)*sqDist (x j) (x (j+1)) ≤ discount j

noncomputable section
open scoped Classical

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S → Nat} {b : Bool} {a : S}

private theorem fibers (s : Shape) (weights : Face → ℝ) (positive : ∀ f,0 ≤ weights f) :
    ∑ j : S,weights (slot s j) ≤ 2 * ∑ f : Face,weights f := by
  let C := fun f : Face => Finset.univ.filter (fun j : S => slot s j=f)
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
  have collect : (∑ f : Face,∑ j ∈ C f,weights (slot s j)) = ∑ j : S,weights (slot s j) :=
    Finset.sum_fiberwise_of_maps_to (fun j (_ : j ∈ (Finset.univ : Finset S)) => Finset.mem_univ (slot s j)) _
  rw [← collect,Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _ => bound f)

set_option maxHeartbeats 2000000 in
theorem addresses : ∀ (u a q : S) (c b k : Bool),∃ (p : S) (back : Bool),
    ∀ j : S, DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin k q (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin u c (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j)) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p back j := by
  native_decide

theorem physical (B : Attached D Q v rfl) (Z : Placed W w b a) (M : CappedMinimum 29 n r d)
    (capH : r ≤ (Root.cap:ℝ)) (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    Nonempty (Bound (Z.z ∘ inn) (shellArea Z.z)) := by
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  let s := B.index
  let faceLabel := fun f : Face => (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f).map B.label
  let mass := fun f : Face => DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faceLabel f)
  let U : ℝ := Root.cap
  let A : ℝ := DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  let slack := fun f : Face => A*U^2-mass f
  have upto : r^2 ≤ U^2 := pow_le_pow_left₀ M.covering.1 capH 2
  have aPos : 0≤A := by norm_num [A,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have image : Finset.univ.image faceLabel = onBlock D.labels.1 Q := by
    rw [← B.faces,← (atlas s).2.2.2,Finset.image_image]; rfl
  have injective : Function.Injective faceLabel := (Finset.map_injective B.label).comp (atlas s).2.2.1
  have mem (f : Face) : faceLabel f ∈ D.labels.1 := by
    have hf : faceLabel f ∈ onBlock D.labels.1 Q := by
      rw [← image]
      exact Finset.mem_image_of_mem faceLabel (Finset.mem_univ f)
    exact (Finset.mem_filter.mp hf).1
  have positive (f : Face) : 0 ≤ slack f :=
    sub_nonneg.mpr ((DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering (mem f)).trans (mul_le_mul_of_nonneg_left upto aPos))
  have sum : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d ∘ v) = ∑ f : Face,mass f := by
    have st := identity T
    have rot : ∀ j : S,finRotate 11 j=j+1 := by decide
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    simp_rw [rot] at st
    unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly
    simp only [Function.comp_apply,←Finset.sum_div]
    rw [st,Finset.sum_div,←image,Finset.sum_image injective.injOn]
    apply Finset.sum_congr rfl
    intro f _
    simp only [mass,DiskCovering.N29.Lower.Classification.BlockStokes.mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (mem f),abs_of_pos (pos ⟨_,mem f⟩)]
  have mpos (f : Face) : 0 ≤ mass f := by
    simp only [mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (mem f)]
    exact div_nonneg (pos _).le (by norm_num)
  have shellCap : shellArea Z.z ≤ ∑ f : Face,mass f := by
    calc
      shellArea Z.z ≤ |shellArea Z.z| := le_abs_self _
      _ = |DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d ∘ v)| := shell_abs Z
      _ = ∑ f : Face,mass f := by rw [sum,abs_of_nonneg (Finset.sum_nonneg (fun f _ => mpos f))]
  obtain ⟨u,c,turn⟩ := W.circle
  obtain ⟨p,rev,which⟩ := addresses u a B.start c b B.backwards
  let perm := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p rev
  let edge := if rev then DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (p-1) true else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p false
  have pair (j : S) : (perm j = edge j ∧ perm (j+1)=edge j+1) ∨
      (perm j = edge j+1 ∧ perm (j+1)=edge j) := by
    cases rev with
    | false => left; constructor <;> simp [perm,edge,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin]; abel
    | true => right; constructor <;> simp [perm,edge,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin] <;> abel
  let shell := fun j : S => d (B.label (shellSite j))
  have actual (j : S) : Z.z (inn j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (shell (perm j)) := by
    change Z.z (center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)) = _
    rw [Z.sites,sourceLabel,label_shell,lab_shell,turn]
    rw [show v (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin u c (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j)) =
      B.label (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin B.backwards B.start (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin u c (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j)))) from
        B.shell _,which]
  have side (j : S) : sqDist (Z.z (inn j)) (Z.z (inn (j+1))) =
      sqDist (shell (edge j)) (shell (edge j+1)) := by
    rw [actual,actual,dist_orient]
    rcases pair j with H | H
    · rw [H.1,H.2]
    · rw [H.1,H.2,sqDist_swap]
  have pay (j : S) (u v : ℚ) (hu : 0<u) (hv : 0<v) :
      mass (slot s j) ≤ (slope u v:ℝ)*sqDist (shell j) (shell (j+1))+(intercept u v:ℝ)*U^2 := by
    let c' := third s j
    have sides : faceLabel (slot s j) = {B.label (shellSite j),B.label (shellSite (j+1)),B.label c'} := by
      simp [faceLabel,(atlas s).1 j,c']
    have hf := mem (slot s j)
    rw [sides] at hf
    obtain ⟨w0,_,rod⟩ := D.face_rods M.covering hf
    have step (i) (hit : i∈({B.label (shellSite j),B.label (shellSite (j+1)),B.label c'} : Finset (Fin n))) :
        sqDist (d i) w0 ≤ U^2 := (rod i hit).1.trans upto
    unfold mass
    rw [sides,DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos hf]
    exact tangent _ _ _ w0 U hu hv (step _ (by simp)) (step _ (by simp)) (step _ (by simp))
  refine ⟨⟨fun j => slack (slot s (edge j)),fun j => positive _,?_,?_⟩⟩
  · rw [edge.sum_comp (fun j => slack (slot s j))]
    have budget := fibers s slack positive
    have sumSlack : (∑ f : Face,slack f) = 13*A*U^2-∑ f : Face,mass f := by
      simp [slack,Finset.sum_sub_distrib]; ring
    rw [sumSlack] at budget
    change shellArea Z.z + _/2 ≤ 13*A*U^2
    linarith only [shellCap,budget]
  · intro j u v hu hv
    simp only [Function.comp_apply,side]
    change (A-_)*U^2-_ ≤ A*U^2-mass (slot s (edge j))
    linarith only [pay (edge j) u v hu hv]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount
