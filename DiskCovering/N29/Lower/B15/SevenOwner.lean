module

public import DiskCovering.N29.Lower.B15.LongChords

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open Ten.Four.Chord (t small radiusDom footprint)
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord (face_price tree priced)
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}

private theorem ratio (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {y} (own : y∈positiveOwners d) :
    2*r/length (d y)≤2/t d y := by
  have lo:=(radiusDom M cap own).1
  have pos : 0<length (d y):=by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q,t,DiskCovering.N29.Lower.Classification.EightPrice.radialAt] at lo;linarith
  have right : 0<t d y:=by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at lo;linarith
  apply (div_le_div_iff₀ pos right).mpr
  have h:=mul_le_mul_of_nonneg_right (small cap) pos.le
  dsimp [t,DiskCovering.N29.Lower.Classification.EightPrice.radialAt];nlinarith only [h]

variable (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
variable (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)

include M W cap L G in
theorem one_or_two (i : Fin m) (k : ℕ) (lim : k≤1) (same : o (B18.K9.Classification.Eighteen.Chord.slot i k)=o i) :
    span a i (k+1)/2≤DiskCovering.N29.Lower.Classification.ShellPrice.k (t d (o i)) := by
  have bound:=(same_support_span (D:=D) M W cap L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap) i k (by omega) same).1
  have upper:=Real.arcsin_le_arcsin (ratio M cap (L.2.2.1 i))
  unfold DiskCovering.N29.Lower.Classification.ShellPrice.k
  linarith only [le_abs_self (span a i (k+1)),bound,upper]

private theorem to_owner {i j y : Fin n} (M : CappedMinimum 29 n r d) (face : ({i,j,y}:Finset (Fin n))∈D.labels.1) :
    sqDist (d i) (d y)≤(2*r)^2 ∧ sqDist (d j) (d y)≤(2*r)^2 := by
  obtain ⟨w,_,rods⟩:=D.face_rods M.covering face
  have bnd (k) (m : k∈({i,j,y}:Finset (Fin n))) : sqDist (d k) (d y)≤(2*r)^2 := by
    have a:=Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le M.covering.1 (rods _ m).1
    have b:=Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le M.covering.1 (rods y (by simp)).1
    have h:=length_vsub_triangle (d k) w (d y)
    rw [length_vsub_swap w (d y)] at h
    simpa only [length_sq,sqDist,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) (by linarith only [a,b,h] : length (vsub (d k) (d y))≤2*r) 2
  exact ⟨bnd _ (by simp),bnd _ (by simp)⟩

include M W cap L G in
theorem outside_pair (start : Fin m) (same : o (B18.K9.Classification.Eighteen.Chord.slot start 6)=o start) :
    span a start 7≤122/100+2*(82/100) := by
  let k:=B18.K9.Classification.Eighteen.Chord.slot start 1
  have ends : B18.K9.Classification.Eighteen.Chord.slot k 5=B18.K9.Classification.Eighteen.Chord.slot start 6:=slot_add _ 1 5
  let pos:=DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap
  have limit:=step_limit (D:=D) M W cap L G pos
  have short:=span_abs a limit k 5
  have rodA:= (to_owner M (L.2.2.2 start)).2
  have rodB:=(to_owner M (L.2.2.2 (B18.K9.Classification.Eighteen.Chord.slot start 6))).1
  have one : k=finRotate m start:=by simpa only [slot_zero] using slot_succ start 0
  rw [←one] at rodA
  rw [same,←ends] at rodB
  have far:=DiskCovering.N29.Lower.Classification.NineDisk.far M.covering.1 (o start) (W.positive_touch (L.2.2.1 start))
  have smallR : r<2/9:=cap.trans_lt (by norm_num [Root.cap])
  have phys:=Geometry.Rod.AngularWitness.common_witness_angle (by linarith only [M.covering.1] : 0≤2*r)
    (by linarith only [far,smallR] : 2*r<length (d (o start))) rodA rodB
  obtain ⟨_,upper⟩:=same_support_span (D:=D) M W cap L G pos start 0 (by decide) (by rw [slot_zero])
  have wrap:=unwrap (u:=span a k 5) (b:=122/100) (by norm_num at short;linarith only [short,Real.pi_gt_d4])
    (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) (phys.trans upper) (cos_span G pos k 5)
  have left:=span_abs a limit start 1
  have right:=span_abs a limit (B18.K9.Classification.Eighteen.Chord.slot k 5) 1
  have eq:=span_add a start 1 6
  have tail:=span_add a k 5 1
  change span a start 7=span a start 1+span a k 6 at eq
  linarith only [eq,tail,left,right,wrap,le_abs_self (span a start 1),le_abs_self (span a k 5),le_abs_self (span a (B18.K9.Classification.Eighteen.Chord.slot k 5) 1)]

include M W cap L G in
theorem distant_pair (start : Fin m) (u w : Fin 7) (apart : u.val+2≤w.val)
    (same : o (B18.K9.Classification.Eighteen.Chord.slot start u.val)=o (B18.K9.Classification.Eighteen.Chord.slot start w.val)) :
    span a start 7≤122/100+4*(82/100) := by
  have pos:=DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap
  have limit:=step_limit (D:=D) M W cap L G pos
  let k:=w.val-u.val
  by_cases all : k=6
  · obtain ⟨h,j⟩ : u.val=0 ∧ w.val=6 := by dsimp [k] at all;omega
    rw [h,j,slot_zero] at same
    linarith only [outside_pair M W cap L G start same.symm]
  let rest:=6-w.val
  have relation : u.val+k=w.val:=by dsimp [k];omega
  have len : u.val+(k+1+rest)=7:=by dsimp [k,rest];omega
  have ks : k≤5:=by dsimp [k] at all ⊢;omega
  have left:=span_abs a limit start u.val
  have b:=(same_support_span (D:=D) M W cap L G pos (B18.K9.Classification.Eighteen.Chord.slot start u.val) k ks
    (by simpa only [slot_add,relation] using same.symm))
  let mid:=B18.K9.Classification.Eighteen.Chord.slot start u.val
  have right:=span_abs a limit (B18.K9.Classification.Eighteen.Chord.slot mid (k+1)) rest
  have mass : (u.val:ℝ)+rest≤4:=by exact_mod_cast (show u.val+rest≤4 by dsimp [rest];omega)
  rw [←len,span_add,span_add]
  linarith only [left,right,b.1,b.2,mass,le_abs_self (span a start u.val),
    le_abs_self (span a mid (k+1)),le_abs_self (span a (B18.K9.Classification.Eighteen.Chord.slot mid (k+1)) rest)]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
