module

public import DiskCovering.N29.Lower.B16.Sole.InvoiceZero

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqNorm vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan DiskCovering.N29.Lower.Classification.OriginalArea B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter B17.K11.Classification.SeventeenEleven.Domain B17.Classification.SeventeenEleven.Domain Geometry.Basic.SignedAngle Geometry.Basic.VectorAngle
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def beta (R u : ℝ) := Real.arccos ((R^2+u^2-1)/(2*R*u))
def alpha (l : ℝ) := Real.arccos (l/2)

theorem angular_triangle (a b c : Point) : angle a c≤angle a b+angle b c := by
  simp only [DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem hand_angle {a w : Point} (aw : sqDist w a≤1) (hw : 0<length w) (ha : 0<length a) :
    angle w a≤beta (length w) (length a) := by
  unfold angle beta
  apply Real.arccos_le_arccos
  rw [show 2*length w*length a=2*(length w*length a) by ring,←div_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hw.le ha.le)
  rw [sqDist_eq,←length_sq,←length_sq] at aw
  linarith

theorem face_angle {a w : Point} (ha : 0<length a) (equal : sqDist w a=sqNorm w)
    (cap : sqNorm w≤1) : angle w a≤alpha (length a) := by
  have proj : 2*dot w a=(length a)^2:=by rw [sqDist_eq,←length_sq a] at equal;linarith
  have wp : 0<length w:=by
    by_contra! h
    have hi : length w=0:=le_antisymm h (length_nonneg w)
    have dot:=gram w a
    rw [hi,zero_mul,zero_mul] at dot
    nlinarith only [dot,proj,sq_pos_of_pos ha]
  have wh : length w≤1:=by rw [←length_sq w] at cap;nlinarith only [cap,sq_nonneg (length w-1)]
  unfold angle alpha;apply Real.arccos_le_arccos
  apply (le_div_iff₀ (mul_pos wp ha)).mpr
  nlinarith only [proj,mul_nonneg (sub_nonneg.mpr wh) (sq_nonneg (length a))]

theorem sub_scale (s : ℝ) (a b : Point) : vsub (vsmul s a) (vsmul s b)=vsmul s (vsub a b):=by
  ext <;> dsimp [vsub,vsmul] <;> ring

theorem cross_scale (s : ℝ) (a b : Point) : cross (vsmul s a) (vsmul s b)=s^2*cross a b:=by
  dsimp [cross,vsmul];ring

theorem orient_scale (s : ℝ) (a b c : Point) : orient (vsmul s a) (vsmul s b) (vsmul s c)=s^2*orient a b c:=by
  simp only [orient,sub_scale,cross_scale]

theorem dist_scale (s : ℝ) (a b : Point) : sqDist (vsmul s a) (vsmul s b)=s^2*sqDist a b:=by
  dsimp [sqDist,vsmul];ring

theorem turn_scale (s : ℝ) (hs : 0<s) (a b : Point) : angle (vsmul s a) (vsmul s b)=angle a b:=by
  unfold angle
  rw [Geometry.Wheel.RelativeLiftAngle.length_smul hs.le,Geometry.Wheel.RelativeLiftAngle.length_smul hs.le]
  have dot' : dot (vsmul s a) (vsmul s b)=s^2*dot a b:=by dsimp [dot,vsmul];ring
  rw [dot',show s*length a*(s*length b)=s^2*(length a*length b) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]

variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

def who (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Fin m) (t : ℕ) : O :=
  W.start+((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g j.val+t:ℕ):O)
def ownerPoint (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Fin m) (t : ℕ) :=
  unitCenter d r (ownerAt D hb (who W j t))
def shellPoint (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Fin m) := unitCenter d r (label W j)

theorem who_next (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Fin m) (t : ℕ) :
    who W j (t+1)=who W j t+1:=by simp [who,Nat.cast_add,add_assoc]

theorem true_leg (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0<r) (j : Fin m) (t : ℕ) (bound : t≤W.g j) :
    length (vsub (ownerPoint W j t) (shellPoint W j))≤2 := by
  have leg:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.owner_edge W.drawing hr.le j t bound
  rw [W.outer,W.inner] at leg
  unfold ownerPoint shellPoint unitCenter
  rw [sub_scale,Geometry.Wheel.RelativeLiftAngle.length_smul (by positivity),one_div_mul_eq_div,div_le_iff₀ hr]
  simpa only [who,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start,Nat.cast_add,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.dist,label] using leg

theorem actual_step (A : Full D Q v o) (B : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (T : Orientation D.labels)
    (j : Fin m) (t : ℕ) (live : t<W.g j) :
    let S:=shellPoint W j;let a:=ownerPoint W j t;let b:=ownerPoint W j (t+1)
    0<cross a b ∧ 0<orient S a b ∧ step A hb (1/r) T (who W j t)=
      (cross S b-cross S a)/2-(213/20)*angle a b-(13/20)*angle (vsub a S) (vsub b S) := by
  let i:=who W j t;let z:=label W j;let a:=ownerAt D hb i;let b:=ownerAt D hb (i+1)
  let Z:=unitCenter d r z;let U:=unitCenter d r a;let V:=unitCenter d r b
  have hr:=cover_radius_pos M.covering
  have qr : (0:ℝ)<q:=by norm_num [q]
  have real :=source_apex A B W none j t live
  change apex A hb i=z at real
  obtain ⟨edge,area⟩:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.original_signs A B M (hb:=hb) i
  rw [real] at area
  change 0<cross (vsmul (q:ℝ) (d a)) (vsmul (q:ℝ) (d b)) at edge
  change 0<orient (vsmul (q:ℝ) (d z)) (vsmul (q:ℝ) (d a)) (vsmul (q:ℝ) (d b)) at area
  rw [cross_scale] at edge;rw [orient_scale] at area
  have cpos : 0<cross U V:=by unfold U V unitCenter;rw [cross_scale];exact mul_pos (by positivity) (pos_of_mul_pos_right edge (sq_nonneg _))
  have opos : 0<orient Z U V:=by unfold Z U V unitCenter;rw [orient_scale];exact mul_pos (by positivity) (pos_of_mul_pos_right area (sq_nonneg _))
  have owner (k : O) : ownerAt D hb k∈positiveOwners d:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have off : z∉positiveOwners d:=real ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.outside A B i
  have za : z≠a:=fun h=>off (h.symm ▸ owner i)
  have zb : z≠b:=fun h=>off (h.symm ▸ owner (i+1))
  have ab : a≠b:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ k : O,k≠k+1) i)
  have proper : triangle A hb i={z,a,b}:=real ▸ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.actual A i).1
  have flipped : triangle A hb i={a,b,z}:=by rw [proper];ext u;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  have rim : (a,b)∈D.labels.2:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have face := rim_raw T ab za.symm zb.symm rim (flipped ▸ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.actual A i).2)
  have angle0 : DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn D hb i=angle U V:=by
    change angle (vsmul (q:ℝ) (d a)) (vsmul (q:ℝ) (d b))=angle (vsmul (1/r) (d a)) (vsmul (1/r) (d b))
    rw [turn_scale _ qr,turn_scale _ (by positivity)]
  have angleS : DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (triangle A hb i) (apex A hb i)=angle (vsub U Z) (vsub V Z):=by
    rw [proper,real,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d za zb ab]
    unfold U V Z unitCenter;rw [sub_scale,sub_scale,turn_scale _ (by positivity)]
  have value : DiskCovering.N29.Lower.Classification.OriginalScaled.value (1/r) T d (triangle A hb i)=orient Z U V/2:=by
    rw [DiskCovering.N29.Lower.Classification.OriginalScaled.value,flipped,face]
    unfold Z U V unitCenter;rw [orient_scale];dsimp [orient,cross,vsub];ring
  have vnext : ownerPoint W j (t+1)=V:=by unfold ownerPoint;rw [who_next]
  dsimp only;rw [vnext]
  refine ⟨cpos,opos,?_⟩
  unfold step
  rw [value,angle0,angleS]
  change (1/r)^2*(cross (d a) (d b)/2)-orient Z U V/2-(213/20)*angle U V-
    (13/20)*angle (vsub U Z) (vsub V Z) =
      (cross Z V-cross Z U)/2-(213/20)*angle U V-(13/20)*angle (vsub U Z) (vsub V Z)
  have co : cross U V=(1/r)^2*cross (d a) (d b):=cross_scale _ _ _
  have ar : cross U V-orient Z U V=cross Z V-cross Z U:=by dsimp [cross,orient,vsub];ring
  linarith only [co,ar]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
