module

public import DiskCovering.N29.Lower.B16.Sole.EndpointGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners switchPoint)
open Geometry.Basic (length length_sq sqDist_pos sqNorm vsmul vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan DiskCovering.N29.Lower.Classification.OriginalArea B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter B17.K11.Classification.SeventeenEleven.Domain B17.Classification.SeventeenEleven.Domain Geometry.Basic.SignedAngle Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem unit_bound (M : CappedMinimum 29 n r d) (j : Fin n) (coarse : 10/49≤r) :
    length (unitCenter d r j)≤1/r ∧ 1/r≤49/10 := by
  have hr:=cover_radius_pos M.covering
  have w:=M.radial_wall j
  rw [←length_sq] at w
  have h : length (d j)≤1:=by nlinarith only [w,sq_nonneg r,sq_nonneg (length (d j)-1)]
  constructor
  · rw [unitCenter,Geometry.Wheel.RelativeLiftAngle.length_smul (by positivity)];exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤1/r)).trans_eq (mul_one _)
  · exact (div_le_iff₀ hr).mpr (by linarith)

theorem radial (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (A : Full D Q v o) (j : Fin m) (t : ℕ) :
    (q:ℝ)-3≤length (shellPoint W j) ∧ (q:ℝ)-1≤length (ownerPoint W j t) := by
  have side:=A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ (W.perm j))
  exact ⟨C.shellFar _ side,C.ownerFar _ ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

theorem both_angles (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (P : Measured A)
    (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (j : Fin m) (t : ℕ) (live : t<W.g j) :
    let S:=shellPoint W j;let a:=ownerPoint W j t;let b:=ownerPoint W j (t+1)
    angle a b≤beta (1/r) (length a)+beta (1/r) (length b) ∧
      angle (vsub a S) (vsub b S)≤alpha (length (vsub a S))+alpha (length (vsub b S)) := by
  let i:=who W j t;let z:=label W j;let a:=ownerAt D hb i;let b:=ownerAt D hb (i+1)
  let Z:=unitCenter d r z;let U:=unitCenter d r a;let V:=unitCenter d r b
  let s:=1/r;let scale:=vsmul s
  have hr:=cover_radius_pos M.covering
  have s0 : 0<s:=by dsimp [s];positivity
  have hnext : ownerPoint W j (t+1)=V:=by unfold ownerPoint;rw [who_next]
  have ua : 0<length U:=by have h:=(radial W C A j t).2;change (q:ℝ)-1≤length U at h;norm_num [q] at h;linarith
  have vb : 0<length V:=by have h:=(radial W C A j (t+1)).2;rw [hnext] at h;norm_num [q] at h;linarith
  have leg (w : Point) (k : Fin n) (h : sqDist w (d k)≤r^2) : sqDist (scale w) (unitCenter d r k)≤1:=by
    rw [unitCenter,dist_scale]
    have pay:=mul_le_mul_of_nonneg_left h (sq_nonneg s)
    have one : s^2*r^2=1:=by dsimp [s];field_simp [hr.ne']
    exact pay.trans_eq one
  have zactual :=source_apex A B W none j t live
  change apex A hb i=z at zactual
  have shape : triangle A hb i={z,a,b}:=zactual ▸ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.actual A i).1
  have off : z∉positiveOwners d:=zactual ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.outside A B i
  have distincta (j : O) : z≠ownerAt D hb j:=fun e=>off (e.symm ▸ ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have lenPos (j : O) : 0<length (vsub (unitCenter d r (ownerAt D hb j)) Z):=by
    unfold Z unitCenter;rw [sub_scale,Geometry.Wheel.RelativeLiftAngle.length_smul s0.le]
    exact mul_pos s0 (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne (distincta j).symm)))
  let H:=scale (switchPoint D.turns (slot hb i))
  obtain ⟨unit,tie,dist⟩:=P.anchor (slot hb i)
  rw [show cycleNext (slot hb i) = slot hb (i+1) from slot_next hb i] at tie
  have Hlen : length H=s:=by
    change length (vsmul s _)=s
    rw [Geometry.Wheel.RelativeLiftAngle.length_smul s0.le];simp [length,unit]
  dsimp only;rw [hnext];change angle U V≤_ ∧ angle (vsub U Z) (vsub V Z)≤_
  constructor
  · have left:=hand_angle (leg _ a dist) (Hlen.symm ▸ s0) ua
    have right:=hand_angle (leg _ b (tie ▸ dist)) (Hlen.symm ▸ s0) vb
    change angle H U≤beta (length H) (length U) at left
    change angle H V≤beta (length H) (length V) at right
    rw [Hlen] at left right
    have tri:=angular_triangle U H V
    rw [angle_symm U H] at tri
    exact tri.trans (add_le_add left right)
  · let w:=P.rimWitness (slot hb i);let G:=scale w;let L:=vsub G Z
    have R:=P.rimRods (slot hb i)
    change Equidistant d r (triangle A hb i) w at R
    rw [shape] at R
    have cap : sqNorm L≤1:=leg w z (R.2.1 z (by simp))
    have metric (k : Fin n) (hk : k∈({z,a,b}:Finset (Fin n))) :
        sqDist L (vsub (unitCenter d r k) Z)=sqNorm L := by
      have eq:=congrArg (fun n : ℝ=>s^2*n) (R.2.2 k hk z (by simp))
      have shift : sqDist L (vsub (unitCenter d r k) Z)=sqDist G (unitCenter d r k):=by dsimp [L,sqDist,vsub];ring
      rw [shift];change sqDist (vsmul s w) (vsmul s (d k))=sqDist (vsmul s w) (vsmul s (d z))
      rw [dist_scale,dist_scale];exact eq
    have tri:=angular_triangle (vsub U Z) L (vsub V Z)
    rw [angle_symm (vsub U Z) L] at tri
    exact tri.trans (add_le_add (face_angle (lenPos i) (metric a (by simp)) cap) (face_angle (lenPos (i+1)) (metric b (by simp)) cap))

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
