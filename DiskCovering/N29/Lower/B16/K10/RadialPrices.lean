module

public import DiskCovering.N29.Lower.B16.K10.AnnularRods
public import DiskCovering.N29.Lower.B16.OwnerMoment
public import DiskCovering.N29.Lower.B16.K11.Crossed
public import DiskCovering.N29.Lower.B16.RingAdvances
public import DiskCovering.N29.Lower.B15.Four.Chains

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Circle (mirror)
open Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.Energy.Schur.Exact.HermitianSchur
open Fin.NatCast
open scoped BigOperators
noncomputable section

variable {g : Shell → Nat} {r : ℝ} {C : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r} {row : Row} {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}

theorem orient_norm (b : Bool) (z : Point) : sqNorm (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b z) = sqNorm z := by
  cases b <;> simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,sqNorm]

private theorem scale_floor (s : Nat) (hs : s ≤ 3) (hr : 0 ≤ r) (cap : r ≤ (Root.cap:ℝ))
    (p : Point) (floor : 1-(s:ℝ)*r ≤ length p) :
    (1/(Root.cap:ℝ)-(s:ℝ))^2*r^2 ≤ sqNorm p := by
  have u : (0:ℝ) < Root.cap := by norm_num [Root.cap]
  have b : (1/(Root.cap:ℝ)-(s:ℝ))*r ≤ 1-(s:ℝ)*r := by
    have h := (div_le_one u).mpr cap
    rw [div_eq_mul_inv,mul_comm r] at h
    rw [sub_mul,one_div]
    linarith only [h]
  have ss : (s:ℝ) ≤ 3 := by exact_mod_cast hs
  have k : (0:ℝ) ≤ 1/(Root.cap:ℝ)-(s:ℝ) := by
    have k : (3:ℝ) ≤ 1/(Root.cap:ℝ) := by norm_num [Root.cap]
    linarith
  rw [←mul_pow,←length_sq]
  exact pow_le_pow_left₀ (mul_nonneg k hr) (b.trans floor) 2

theorem radial_lengths (Z : Frame C row x f a) (hr : 0 ≤ r) (_cap : r ≤ (Root.cap:ℝ)) :
    (∀ i, 1-r ≤ length (Z.z (owner i))) ∧
    (∀ j, 1-3*r ≤ length (Z.z (shell j))) := by
  have far (h p : Point) (unit : sqNorm h = 1) : 1 ≤ length (vsub h p) + length p := by
    have l : length h=1 := by simp [length,unit]
    simpa only [length_vsub_zero,l] using length_vsub_triangle h p (0,0)
  have ow (i : Hand) : 1-r ≤ length (C.outer i) := by
    have seam := length_le_radius_of_sqDist_le hr ((sqDist_swap _ _).trans_le (C.seam i).1)
    linarith only [seam,far (C.hand i) (C.outer i) (C.ordered.unit_length i)]
  have len (b : Bool) (u : Point) : length (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b u)=length u := by simp [length,orient_norm]
  constructor
  · intro i
    rw [Z.ownerAt,len]
    exact ow _
  · intro j
    let s := pose x f a j
    let i : Hand := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g s.val + g s : Nat) : Hand)
    obtain ⟨w,hw⟩ := C.shell s
    have p : sqDist (C.inner s) w ≤ r^2 := (sqDist_swap _ _).trans_le (hw _ (by simp))
    have q : sqDist (C.outer i) w ≤ r^2 := (sqDist_swap _ _).trans_le (hw _ (by simp [i]))
    have l := length_le_radius_of_sqDist_le hr p
    have l' := length_le_radius_of_sqDist_le hr q
    have tri := length_vsub_triangle (C.outer i) w (C.inner s)
    have b := length_vsub_triangle (C.outer i) (C.inner s) (0,0)
    simp only [length_vsub_zero] at b
    rw [length_vsub_swap w (C.inner s)] at tri
    rw [Z.shellAt,len]
    linarith only [l,l',tri,b,ow i]

theorem radial_target (Z : Frame C row x f a) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) {s : ℝ}
    (rs : r≤s) (su : s≤(Root.cap:ℝ)) :
    (∀ i,(1/(Root.cap:ℝ)-1)^2*s^2≤sqNorm (Z.z (owner i))) ∧
    (∀ j,(1/(Root.cap:ℝ)-3)^2*s^2≤sqNorm (Z.z (shell j))) := by
  obtain ⟨ow,inner⟩:=radial_lengths Z hr cap
  constructor
  · intro i
    have h := scale_floor 1 (by decide) (hr.trans rs) su _ (by norm_num;linarith only [rs,ow i])
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h
  · intro j
    have h := scale_floor 3 (by decide) (hr.trans rs) su _ (by norm_num;linarith only [rs,inner j])
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h

theorem radial_prices (Z : Frame C row x f a) (hr : 0 ≤ r) (cap : r ≤ (Root.cap:ℝ)) :
    (∀ i, (1/(Root.cap:ℝ)-1)^2*r^2 ≤ sqNorm (Z.z (owner i))) ∧
    (∀ j, (1/(Root.cap:ℝ)-3)^2*r^2 ≤ sqNorm (Z.z (shell j))) := radial_target Z hr cap le_rfl cap

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {D : PhysicalDiagram d mark r}
variable {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}

theorem owner_moment_at_cap (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) :
    (248/((DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q:ℝ)*(Root.cap:ℝ))^2)*(Root.cap:ℝ)^2 ≤ ∑ i, sqNorm (Z.z (owner i)) := by
  let b := flip x f
  let shift0 := shift W.g (pose x f a 0) b
  let e : Hand ≃ Hand := {
    toFun := fun i => W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner shift0 b i
    invFun := fun i => if b then shift0-(i-W.start) else i-W.start-shift0
    left_inv := by intro i; cases b <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner]
    right_inv := by intro i; cases b <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner] }
  have eq (i : Hand) : sqNorm (Z.z (owner i)) = sqNorm (d (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.ownerAt D hb (e i))) := by
    rw [Z.ownerAt,orient_norm,W.outer]; rfl
  simp_rw [eq]
  rw [e.sum_comp (fun k => sqNorm (d (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.ownerAt D hb k)))]
  have base := DiskCovering.N29.Lower.B16.Classification.SixteenMoment.actual M cap hb
  rw [←(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1,Finset.sum_image ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.injOn)] at base
  norm_num [DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q,Root.cap] at base ⊢
  exact base

theorem owner_moment (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) :
    (248/((DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q:ℝ)*(Root.cap:ℝ))^2)*r^2 ≤ ∑ i, sqNorm (Z.z (owner i)) := by
  have sq:=pow_le_pow_left₀ M.covering.1 cap 2
  have pos : (0:ℝ)≤248/((DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q:ℝ)*(Root.cap:ℝ))^2 := by positivity
  exact (mul_le_mul_of_nonneg_left sq pos).trans (owner_moment_at_cap W Z M cap)

inductive RadialTag where
  | outer (i : Hand)
  | inner (j : Shell)
  | moment

def radialTags : List RadialTag := (List.finRange 16).map RadialTag.outer ++
  (List.finRange 10).map RadialTag.inner ++ [.moment]

def radialForm : RadialTag → Form
  | .outer i => [(-1,.norm (owner i))]
  | .inner j => [(-1,.norm (shell j))]
  | .moment => (List.finRange 16).map fun i => (-1,.norm (owner i))

def radialRate : RadialTag → ℚ
  | .outer _ => -(1/Root.cap-1)^2
  | .inner _ => -(1/Root.cap-3)^2
  | .moment => -248/(DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q*Root.cap)^2

def isRadial (G : Group) : Bool := radialTags.any fun t =>
  decide (G.terms = radialForm t ∧ radialRate t ≤ G.cap)

theorem radial_paid (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (G : Group)
    (known : isRadial G = true) : eval Z.z G.terms ≤ (G.cap:ℝ)*r^2 := by
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp known
  obtain ⟨body,price⟩ := of_decide_eq_true ht
  have comparison : (radialRate t:ℝ) ≤ (G.cap:ℝ) := by exact_mod_cast price
  rw [body]
  apply le_trans _ (mul_le_mul_of_nonneg_right comparison (sq_nonneg r))
  have ⟨ow,rim⟩ := radial_prices Z M.covering.1 cap
  cases t with
  | outer i => simpa [radialForm,radialRate,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval] using neg_le_neg (ow i)
  | inner j => simpa [radialForm,radialRate,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval] using neg_le_neg (rim j)
  | moment =>
    have see (l : List Hand) : eval Z.z (l.map fun i => ((-1:ℚ), Atom.norm (owner i))) =
        -(l.map fun i => sqNorm (Z.z (owner i))).sum := by
      induction l with
      | nil => simp [eval]
      | cons i l ih => simp [eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,ih,add_comm]
    have p := neg_le_neg (owner_moment W Z M cap)
    unfold radialForm
    rw [see,←List.ofFn_eq_map,List.sum_ofFn]
    simp only [radialRate,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_mul,neg_div,neg_mul]
    exact p

theorem radial_paid_at_cap (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (G : Group)
    (known : isRadial G = true) : eval Z.z G.terms ≤ (G.cap:ℝ)*(Root.cap:ℝ)^2 := by
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp known
  obtain ⟨body,price⟩ := of_decide_eq_true ht
  have comparison : (radialRate t:ℝ) ≤ (G.cap:ℝ) := by exact_mod_cast price
  rw [body]
  apply le_trans _ (mul_le_mul_of_nonneg_right comparison (sq_nonneg (Root.cap:ℝ)))
  have ⟨ow,rim⟩ := radial_target Z M.covering.1 cap cap le_rfl
  cases t with
  | outer i => simpa [radialForm,radialRate,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval] using neg_le_neg (ow i)
  | inner j => simpa [radialForm,radialRate,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval] using neg_le_neg (rim j)
  | moment =>
    have see (l : List Hand) : eval Z.z (l.map fun i => ((-1:ℚ), Atom.norm (owner i))) =
        -(l.map fun i => sqNorm (Z.z (owner i))).sum := by
      induction l with
      | nil => simp [eval]
      | cons i l ih => simp [eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,ih,add_comm]
    have p := neg_le_neg (owner_moment_at_cap W Z M cap)
    unfold radialForm
    rw [see,←List.ofFn_eq_map,List.sum_ofFn]
    simp only [radialRate,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_mul,neg_div,neg_mul]
    exact p

theorem reject_other_groups (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (fromBook : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row)
    (rest : ∀ t ∈ row.groups.tail, isRadial t.1 = false → eval Z.z t.1.terms ≤ (t.1.cap:ℝ)*r^2) : False := by
  apply reject_groups fromBook M.covering.1 cap Z.toMeasured
  intro t mem
  cases hd : isRadial t.1 with
  | true => exact radial_paid W Z M cap t.1 hd
  | false => exact rest t mem hd

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (apex_at_address split)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open Geometry.Circle (mirror)
open Geometry.Basic (sqNorm vadd vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open Fin.NatCast
open scoped BigOperators

def affineForm (word : List Nat) (j : Hand) : Form :=
  let h := anchor j
  let s := shell (sector word j)
  let u := owner j
  let v := owner (j+1)
  if u < v then [(59/10,.rod h u),(1,.rod h v),(-1,.rod h s),(-1,.rod u v),(1,.rod u s),(1,.rod v s)]
  else [(1,.rod h v),(59/10,.rod h u),(-1,.rod h s),(-1,.rod v u),(1,.rod v s),(1,.rod u s)]

def isAffine (word : List Nat) (G : Group) : Bool :=
  (List.finRange 16).any fun j => decide (j.val < word.sum ∧ G.terms = affineForm word j ∧ 59/10 ≤ G.cap)

noncomputable section

theorem affine_value (z : Node → Point) (word : List Nat) (j : Hand) :
    eval z (affineForm word j) =
      DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (z (anchor j)) (z (shell (sector word j))) (z (owner j)) (z (owner (j+1))) +
      (49/10)*sqDist (z (anchor j)) (z (owner j)) := by
  dsimp only [affineForm]
  split <;> norm_num [eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vadd,vsub,sqNorm,sqDist] <;> ring

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : Shell → Fin n} {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)}
variable {row : Row} {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}

def sourceHand (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) (i : Hand) : Index d :=
  let b := flip x f
  let base := shift W.g (pose x f a 0) b
  DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand base b i)

theorem ends_at (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a) (j : Hand) :
    let b := flip x f
    let k := sourceHand W x f a j
    Z.z (owner j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then cycleNext k else k))) ∧
    Z.z (owner (j+1)) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then k else cycleNext k))) := by
  let b := flip x f
  let shift0 := shift W.g (pose x f a 0) b
  let i := W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand shift0 b j
  have next : cycleNext (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb i) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb (W.start+(DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand shift0 b j+1)) := by
    change cycleNext (finCongr hb.symm i)=_
    rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot_next hb i]
    exact congrArg (finCongr hb.symm) (add_assoc _ _ _)
  have ends : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner shift0 b j = (if b then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand shift0 b j+1 else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand shift0 b j) ∧
        DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner shift0 b (j+1) = (if b then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand shift0 b j else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand shift0 b j+1) := by
    cases b
    · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand]; abel
    · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand]; constructor <;> abel
  change Z.z (owner j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then cycleNext (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb i) else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb i))) ∧
    Z.z (owner (j+1)) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb i else cycleNext (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb i))))
  rw [Z.ownerAt,Z.ownerAt,W.outer,W.outer]
  change Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner shift0 b j)))) = _ ∧
    Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner shift0 b (j+1))))) = _
  rw [ends.1,ends.2,next]
  dsimp only [i]
  cases b <;> simp

theorem shell_apex (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t ∈ D.labels.1, ¬t ⊆ positiveOwners d) (j : Hand) (hit : j.val < row.word.sum) :
    Z.z (shell (sector row.word j)) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (A.third (sourceHand W x f a j))) := by
  obtain ⟨t,used,atHand⟩ := Z.apexAddress j hit
  have actual := apex_at_address A auto W none used
  rw [atHand] at actual
  rw [Z.shellAt,W.inner,←actual]
  rfl

theorem affine_paid (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a) (A : Full D Q v o)
    (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (auto : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49 ≤ r) (cap : r ≤ (Root.cap:ℝ))
    (none : ∀ t ∈ D.labels.1, ¬t ⊆ positiveOwners d) (G : Group)
    (checked : isAffine row.word G = true) : eval Z.z G.terms ≤ (G.cap:ℝ)*r^2 := by
  obtain ⟨j,_,ok⟩ := List.any_eq_true.mp checked
  obtain ⟨used,body,wallet⟩ := of_decide_eq_true ok
  have upper : (59/10:ℝ) ≤ (G.cap:ℝ) := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 wallet
  apply le_trans _ (mul_le_mul_of_nonneg_right upper (sq_nonneg r))
  let b := flip x f
  let k := sourceHand W x f a j
  have sh := shell_apex W Z A auto none j used
  have hand : Z.z (anchor j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (switchPoint D.turns k) := by rw [Z.handAt,W.anchor];rfl
  have ⟨left,right⟩ := ends_at W Z j
  have swap (p s u v : Point) : DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine p s v u = DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine p s u v := by
    dsimp [DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,sqNorm];ring
  have iso (p s u v : Point) : DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b p) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b s) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b u) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b v) =
      DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine p s u v := by
    cases b <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,sqNorm]; ring
  have price := (K11.Classification.SixteenRingCore.Eleven.Crossed.prices A Y M coarse cap hb k).2.2
  rw [body,affine_value,hand,sh,left,right,iso,dist_orient]
  cases e : flip x f
  · exact price
  · simp only [ite_true];rw [swap,←(Y.anchor k).2.1];exact price

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open Geometry.Basic (cross length)
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes boundary rim cancel integral edgeValue)
open Fin.NatCast DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators
abbrev Tri := Triangle 26

def outerTriangles (word : List Nat) : List Tri := (List.range word.sum).map fun i =>
  (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (i : Hand), DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite ((i : Hand)+1), DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (sector word (i : Hand)))
def innerTriangles (word : List Nat) : List Tri := (List.range word.length).map fun j =>
  (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j : Shell),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (((word.take (j+1)).sum:Nat):Hand),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite ((j : Shell)+1))

def edgesForm (k : ℚ) (edges : List (Edge 26)) : Form := edges.map fun e => (k/2,.cross (node e.1) (node e.2))
def byTriangle (k : ℚ) (faces : List Tri) : Form := faces.flatMap fun t => edgesForm k (boundary t)

def areaForm (word : List Nat) (tag : Fin 7) : Form :=
  let outer := rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=10)) false
  let inner := rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (k:=10)) false
  ![edgesForm 1 outer, edgesForm 1 inner, edgesForm (-1) inner,
    edgesForm 1 outer ++ byTriangle (-1) (outerTriangles word),
    edgesForm (-1) outer ++ byTriangle 1 (outerTriangles word),
    edgesForm 1 inner ++ byTriangle 1 (innerTriangles word),
    edgesForm (-1) inner ++ byTriangle (-1) (innerTriangles word)] tag

def areaRate (word : List Nat) (tag : Fin 7) : ℚ :=
  let A := DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  ![40*A,14*A,0,(40-(word.sum:ℚ))*A,0,24*A,(10-(word.length:ℚ))*A] tag

def isArea (word : List Nat) (G : Group) : Bool :=
  (List.finRange 7).any fun t => decide (G.terms = areaForm word t ∧ areaRate word t ≤ G.cap)

noncomputable section
def poly {k : Nat} [NeZero k] (p : Fin k → Point) : ℝ := ∑ j,cross (p j) (p (j+1))/2
def areas (p : Site → Point) (ts : List Tri) := integral p (ts.flatMap boundary)

theorem edges_value (z : Node → Point) (k : ℚ) (es : List (Edge 26)) :
    eval z (edgesForm k es) = (k:ℝ)*integral (z ∘ node) es := by
  induction es with
  | nil => simp [edgesForm,eval,integral]
  | cons e es ih =>
    change ((k/2:ℚ):ℝ)*cross (z (node e.1)) (z (node e.2)) + eval z (edgesForm k es) = _
    rw [ih];simp [integral,edgeValue,Rat.cast_div];ring

theorem triangles_value (z : Node → Point) (k : ℚ) (ts : List Tri) :
    eval z (byTriangle k ts) = (k:ℝ)*areas (z ∘ node) ts := by
  have eq : byTriangle k ts = edgesForm k (ts.flatMap boundary) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change edgesForm k (boundary t) ++ byTriangle k ts =
        edgesForm k (boundary t ++ ts.flatMap boundary)
      rw [ih]; simp [edgesForm,List.map_append]
  rw [eq,edges_value]; rfl

theorem polygon_value (p : Site → Point) {k : Nat} [NeZero k] (f : Fin k → Site) :
    integral p (rim f false) = poly (p ∘ f) := by
  simp [integral,rim,edgeValue,poly,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem value_add (z : Node → Point) (p q : Form) : eval z (p++q)=eval z p+eval z q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => obtain ⟨v,t⟩ := a; simp [eval,ih,add_assoc]

theorem node_owner (j : Hand) : node (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite j) = owner j := by simp [node,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite]
theorem node_shell (j : Shell) : node (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j) = shell j := by simp [node,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite,j.isLt]

theorem area_values (z : Node → Point) (word : List Nat) (tag : Fin 7) :
    let O := poly (z ∘ owner)
    let S := poly (z ∘ shell)
    let R := areas (z ∘ node) (outerTriangles word)
    let I := areas (z ∘ node) (innerTriangles word)
    eval z (areaForm word tag) = ![O,S,-S,O-R,-(O-R),S+I,-(S+I)] tag := by
  have ow : (z ∘ node) ∘ (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=10)) = z ∘ owner := by funext i; simp [Function.comp_apply,node_owner]
  have ri : (z ∘ node) ∘ (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (k:=10)) = z ∘ shell := by funext i; simp [Function.comp_apply,node_shell]
  fin_cases tag <;> simp [areaForm,edges_value,triangles_value,polygon_value,value_add,ow,ri] <;> ring

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
