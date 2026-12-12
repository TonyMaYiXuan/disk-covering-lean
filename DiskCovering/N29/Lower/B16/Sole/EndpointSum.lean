module

public import DiskCovering.N29.Lower.B16.Sole.EndpointAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (Rotation cross dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter B17.K11.Classification.SeventeenEleven.Domain B17.Classification.SeventeenEleven.Domain Geometry.Basic.SignedAngle Geometry.Basic.VectorAngle
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def offset (s lam nu : ℝ) (Y : Point) :=
  (213/20-lam)*az Y+(13/20-nu)*az (vsub Y (s,0))-s*Y.2/2
def angles (R s lam nu : ℝ) (Y : Point) :=
  lam*beta R (length Y)+nu*alpha (length (vsub Y (s,0)))

theorem actual_offset {a b S : Point} (rot : Rotation) {s : ℝ} (axis : rot.apply S=(s,0))
    {f R : ℝ} (orig : 0<cross a b) (around : 0<orient S a b)
    (trueArea : f=(cross S b-cross S a)/2-(213/20)*angle a b-(13/20)*angle (vsub a S) (vsub b S))
    (ra : 0<(rot.apply a).1) (rb : 0<(rot.apply b).1)
    (hand : angle a b≤beta R (length a)+beta R (length b))
    (face : angle (vsub a S) (vsub b S)≤alpha (length (vsub a S))+alpha (length (vsub b S)))
    {lam nu : ℝ} (lp : 0≤lam) (np : 0≤nu) :
    -f ≤ offset s lam nu (rot.apply b)-offset s lam nu (rot.apply a)+
      angles R s lam nu (rot.apply a)+angles R s lam nu (rot.apply b) := by
  let A:=rot.apply a;let B:=rot.apply b
  have sub (a b : Point) : rot.apply (vsub a b)=vsub (rot.apply a) (rot.apply b):=by ext <;> dsimp [vsub,Geometry.Basic.Rotation.apply] <;> ring
  have pr : 0<cross A B:=by rw [Geometry.Basic.SignedAngle.rotation_cross];exact orig
  have pr' : 0<cross (vsub A (s,0)) (vsub B (s,0)):=by rw [←axis,←sub,←sub,Geometry.Basic.SignedAngle.rotation_cross];exact around
  have xang:=Geometry.Basic.SignedAngle.value_add_of_halfPlane (w:=B17.Fan.B17Unit22.FanOuter.axis) (p:=B17.Fan.B17Unit22.FanOuter.axis) (q:=A) (t:=B)
    (by norm_num [dot,B17.Fan.B17Unit22.FanOuter.axis]) (by simpa [dot,B17.Fan.B17Unit22.FanOuter.axis] using ra)
    (by simpa [dot,B17.Fan.B17Unit22.FanOuter.axis] using rb)
  have aDiff : az B-az A=angle a b:=by
    change az A+Geometry.Basic.SignedAngle.value A B=az B at xang
    rw [Geometry.Basic.SignedAngle.rotation_value,show Geometry.Basic.SignedAngle.value a b=angle a b from ite_eq_left orig.le] at xang
    linarith
  have bDiff:=endpoint_angle ra rb pr pr'
  have rotated (u v : Point) : angle (rot.apply u) (rot.apply v)=angle u v:=by
    simpa only [Geometry.Basic.SignedAngle.abs_value] using congrArg abs (Geometry.Basic.SignedAngle.rotation_value rot u v)
  have br : angle (vsub A (s,0)) (vsub B (s,0))=angle (vsub a S) (vsub b S):=by
    rw [←axis,←sub,←sub,rotated]
  rw [br] at bDiff
  have crossId (u : Point) : cross S u=s*(rot.apply u).2:=by rw [←Geometry.Basic.SignedAngle.rotation_cross rot S u,axis];simp [cross]
  have radiusId (u : Point) : length (rot.apply u)=length u:=by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]
  have sideId (u : Point) : length (vsub (rot.apply u) (s,0))=length (vsub u S):=by rw [←axis,←sub,radiusId]
  have payA:=mul_le_mul_of_nonneg_left hand lp
  have payB:=mul_le_mul_of_nonneg_left face np
  rw [trueArea,crossId b,crossId a]
  unfold offset angles
  rw [radiusId,radiusId,sideId,sideId]
  change _ ≤ (213/20-lam)*az B+(13/20-nu)*az (vsub B (s,0))-s*B.2/2-
    ((213/20-lam)*az A+(13/20-nu)*az (vsub A (s,0))-s*A.2/2)+_+_
  rw [←aDiff] at payA
  rw [←bDiff] at payB
  rw [←aDiff,←bDiff]
  nlinarith only [payA,payB]

/-- Intermediate angular prices are paid at most twice. The inequality
holds for any positive length, including a one-step fan with no interior. -/
theorem telescope {m : ℕ} (pos : 0<m) (f h u : ℕ→ℝ) (M : ℝ)
    (each : ∀ t,t<m → -f t≤u (t+1)-u t+h t+h (t+1))
    (middle : ∀ t,0<t → t<m → h t≤M) :
    -(∑ t∈Finset.range m,f t)≤|u m|+h m+(|u 0|+h 0)+2*((m-1:ℕ):ℝ)*M := by
  have «partial» (k : ℕ) (hk : k+1≤m) :
      -(∑ t∈Finset.range (k+1),f t)≤u (k+1)-u 0+h 0+h (k+1)+2*(k:ℝ)*M := by
    induction k with
    | zero => simpa using each 0 (by omega)
    | succ k ih =>
      have prev:=ih (by omega)
      have next:=each (k+1) (by omega)
      have mid:=middle (k+1) (by omega) (by omega)
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have last : m-1+1=m:=by omega
  have sum:=«partial» (m-1) (by omega)
  rw [last] at sum
  have e:=le_abs_self (u m);have a:=neg_le_abs (u 0)
  linarith

variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

def atEnd (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Fin m) (t : ℕ) : O := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start W.g j+(t:O)

/-- Only scalar endpoint and intervening-owner prices are needed on the
same radial strip. Both endpoint tests use the actual provider and mark. -/
def EndAt (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.Price) (j : Fin m) : Prop :=
  ∀ rot : Rotation,rot.apply (shellPoint W j)=(length (shellPoint W j),0) →
  ∃ lam nu M : ℝ,0≤lam ∧ 0≤nu ∧
    let s:=length (shellPoint W j);let Y:=fun t=>rot.apply (ownerPoint W j t)
    (∀ t,0<t → t<W.g j → angles (1/r) s lam nu (Y t)≤M) ∧
    ∀ t,t=0 ∨ t=W.g j →
      2*(|offset s lam nu (Y t)|+angles (1/r) s lam nu (Y t))+2*((W.g j-1:ℕ):ℝ)*M+
        shellMass W x p j-tag W x p j+receipt W x p (atEnd W j t)≤readFee p.positive 0 (W.g j)

def EndpointPrices (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.Price) : Prop :=
  ∀ j,0<W.g j → EndAt W x p j

theorem positive (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (P : Measured A)
    (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (T : Orientation D.labels) (p : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.Price)
    (source : EndpointPrices W x p) : Positive A W x p T := by
  intro j hp
  let Z:=shellPoint W j
  let s:=length Z
  have sp : 0<s:=by have h:=(radial W C A j 0).1;change (q:ℝ)-3≤s at h;norm_num [q] at h;linarith
  have sq : 0<sqNorm Z:=(length_sq Z) ▸ sq_pos_of_pos sp
  let rot:=Geometry.Basic.Rotation.align Z sq
  have axis : rot.apply Z=(s,0):=Geometry.Basic.Rotation.align_axis _ _
  obtain ⟨lam,nu,mid,lp,np,middle,endpoint⟩:=source j hp rot axis
  let Y:=fun t=>rot.apply (ownerPoint W j t)
  let h:=fun t=>angles (1/r) s lam nu (Y t)
  let u:=fun t=>offset s lam nu (Y t)
  let f:=fun t=>step A hb (1/r) T (who W j t)
  have right (t : ℕ) (bound : t≤W.g j) : 0<(Y t).1:=by
    have leg:=true_leg W (cover_radius_pos M.covering) j t bound
    have square:=pow_le_pow_left₀ (length_nonneg _) leg 2
    rw [length_sq] at square
    have near : sqDist (Y t) (s,0)≤4:=by rw [←axis,Geometry.Basic.Rotation.sqDist_apply];norm_num at square;exact square
    have far:=(radial W C A j t).2
    apply endpoint_right sp.le _ near
    change 2<length (rot.apply (ownerPoint W j t))
    rw [show length (rot.apply (ownerPoint W j t))=length (ownerPoint W j t) by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]]
    norm_num [q] at far;linarith
  have each (t) (live : t<W.g j) : -f t≤u (t+1)-u t+h t+h (t+1):=by
    obtain ⟨det,ori,area⟩:=actual_step A B M W none T j t live
    obtain ⟨left,right'⟩:=both_angles A B P M W C none j t live
    exact actual_offset rot axis det ori area (right t live.le) (right (t+1) live) left right' lp np
  have sum:=telescope hp f h u mid each middle
  have first:=endpoint 0 (Or.inl rfl)
  have last:=endpoint (W.g j) (Or.inr rfl)
  have start : atEnd W j 0=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start W.g j:=by simp [atEnd]
  rw [start] at first
  have finish : atEnd W j (W.g j) = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j := rfl
  rw [finish] at last
  change 2*(|u 0|+h 0)+2*((W.g j-1:ℕ):ℝ)*mid+_-_+receipt W x p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start W.g j)≤_ at first
  change 2*(|u (W.g j)|+h (W.g j))+2*((W.g j-1:ℕ):ℝ)*mid+_-_+receipt W x p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j)≤_ at last
  change shellMass W x p j-tag W x p j-(∑ t∈Finset.range (W.g j),f t)+
    (receipt W x p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start W.g j)+receipt W x p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j))/2≤_
  linarith only [first,last,sum]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
