module

public import DiskCovering.N29.Lower.B17.K10.Zero.JointPhase
public import DiskCovering.Geometry.Basic.PrincipalAngleLift
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
meta import DiskCovering.N29.Lower.B17.K10.Zero.JointPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (step)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open Geometry.Wheel.PolarChordDistance Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
variable {r : ℝ}

abbrev Foot := Slot × Fin 3
def shift (q : Foot) : Int := (q.2.val:Int)-1
def H : ℚ := 115785/1000000
def near (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (q : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  Central.Classification.SeventeenCentral.Annular.sh s∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.reach (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) q 1
instance (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (q : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Decidable (near g q s) := by unfold near;infer_instance

theorem sin_floor : DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2*H) ⟨3*Root.cap,1⟩=true := by native_decide

attribute [local irreducible] Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces in
theorem local_phase {g} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ))
    (q : Foot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (edge : near g q.1 s) :
    let b:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U s
    ∃ a : ℝ, U.turn q.1.val+(shift q:ℝ)-(H:ℝ)≤a ∧ a≤U.turn q.1.val+(shift q:ℝ)+(H:ℝ) ∧
      0<length b ∧ b=polarPoint (length b) (2*Real.pi*a) := by
  let p:=U.points q.1.val
  let b:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U s
  have hr:0≤r:=(length_nonneg _).trans (U.tips q.1 _ (Or.inl rfl))
  have one:length p=1 := by
    have unit : sqNorm p=1 := U.winding.unit_length q.1
    rw [length,unit,Real.sqrt_one]
  have reachable : Central.Classification.SeventeenCentral.Annular.sh s∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.reach (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) q.1 1 := edge
  have dist : length (vsub p b)≤(2*((1:Nat):ℝ)+1)*r :=
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.reach_rod (g:=g) (r:=r) U q.1 1 (Central.Classification.SeventeenCentral.Annular.sh s) reachable
  rw [Nat.cast_one] at dist
  have top : 3*r<length p := by rw [one];norm_num [Root.cap] at cap;linarith only [cap]
  have rod : sqDist b p≤(3*r)^2 := by
    have non:=length_nonneg (vsub p b)
    have square:=sq_le_sq' (by linarith only [non,hr] : -(3*r)≤length (vsub p b)) (by linarith only [dist] : length (vsub p b)≤3*r)
    rw [length_sq] at square
    convert square using 1
    unfold sqDist sqNorm vsub
    ring
  have bp:=Geometry.Rod.AngularWitness.endpoint_length_pos (by linarith only [hr]) top rod
  have price:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by linarith only [hr]) top rod
  rw [one,div_one] at price
  have exactSin:=(DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound sin_floor).1
  change ((3*Root.cap:ℚ):ℝ)≤Real.sin (Real.pi*((2*H:ℚ):ℝ)) at exactSin
  push_cast at exactSin
  rw [show Real.pi*(2*(H:ℝ))=2*Real.pi*(H:ℝ) by ring] at exactSin
  have step:=Real.arcsin_le_arcsin ((mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤3)).trans exactSin)
  rw [Real.arcsin_sin (by norm_num [H];linarith [Real.pi_pos]) (by norm_num [H];linarith [Real.pi_pos])] at step
  have turn : |Geometry.Basic.SignedAngle.turn p b|≤(H:ℝ) := by
    rw [Geometry.Basic.SignedAngle.abs_turn]
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    linarith only [price,step]
  have hand:p=polarPoint (length p) (2*Real.pi*U.turn q.1.val) := by
    rw [one]
    simpa [p,polarPoint,boundaryPoint,Nat.mod_eq_of_lt q.1.isLt] using U.lift.point q.1.val
  have rep:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=b) (by rw [one];norm_num) hand
  let a:=U.turn q.1.val+(shift q:ℝ)+Geometry.Basic.SignedAngle.turn p b
  refine ⟨a,by dsimp [a];linarith [(abs_le.mp turn).1],by dsimp [a];linarith [(abs_le.mp turn).2],bp,?_⟩
  have angle : 2*Real.pi*a=(2*Real.pi*U.turn q.1.val+Geometry.Basic.SignedAngle.value p b)+(shift q:ℝ)*(2*Real.pi) := by
    dsimp [a,Geometry.Basic.SignedAngle.turn];field_simp [Real.pi_ne_zero];ring
  rw [angle]
  simpa only [polarPoint,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi] using rep

def fits (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (i : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (l h : ℚ) (a b : Foot) :=
  near g a.1 s ∧ near g b.1 s ∧
  l≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m i a.1+shift a-H ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m i b.1+shift b+H≤h ∧
  -1<Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m a.1 b.1+shift b-shift a-2*H ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m a.1 b.1+shift b-shift a+2*H<1

instance (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (i : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (l h : ℚ) (a b : Foot) : Decidable (fits m g i s l h a b) := by unfold fits;infer_instance

attribute [local irreducible] Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces in
theorem phase_with {g} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T)
    (window : ∀ x y : Slot,(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m x y:ℝ)≤U.turn y.val-U.turn x.val ∧ U.turn y.val-U.turn x.val≤(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m x y:ℝ))
    (i : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (l h : ℚ) (a b : Foot) (hit : fits m g i s l h a b) :
    let x:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U s
    ∃ t : ℝ,(l:ℝ)≤t ∧ t≤(h:ℝ) ∧
     dot (U.points i.val) x=length x*Real.cos (2*Real.pi*t) ∧
     cross (U.points i.val) x=length x*Real.sin (2*Real.pi*t) := by
  let x:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U s
  unfold fits at hit
  obtain ⟨ma,mb,ld,hu,bl,bh⟩:=hit
  have phaseA := local_phase (g:=g) (r:=r) U cap a s ma
  obtain ⟨A,a₁,a₂,positive,repA⟩:=phaseA
  have phaseB := local_phase (g:=g) (r:=r) U cap b s mb
  obtain ⟨B,b₁,b₂,_,repB⟩:=phaseB
  obtain ⟨k,ek⟩:=Geometry.Basic.PrincipalAngleLift.polar_phase_difference_integer positive repB repA
  have low : (-1:ℝ)<(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m a.1 b.1:ℝ)+(shift b:ℝ)-(shift a:ℝ)-2*(H:ℝ) := by exact_mod_cast bl
  have high : (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m a.1 b.1:ℝ)+(shift b:ℝ)-(shift a:ℝ)+2*(H:ℝ)<1 := by exact_mod_cast bh
  have lu:=window a.1 b.1
  have kl:(-1:ℤ)<k := by exact_mod_cast (by linarith only [low,lu.1,b₁,a₂,ek] : (-1:ℝ)<(k:ℝ))
  have kr:k<(1:ℤ) := by exact_mod_cast (by linarith only [high,lu.2,b₂,a₁,ek] : (k:ℝ)<1)
  rw [show k=0 by omega,Int.cast_zero] at ek
  have lower : (l:ℝ)≤(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m i a.1:ℝ)+(shift a:ℝ)-(H:ℝ) := by exact_mod_cast ld
  have upper : (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m i b.1:ℝ)+(shift b:ℝ)+(H:ℝ)≤(h:ℝ) := by exact_mod_cast hu
  refine ⟨A-U.turn i.val,by linarith only [lower,(window i a.1).1,a₁],
    by linarith only [upper,(window i b.1).2,b₂,ek],?_,?_⟩
  all_goals
    have hand:U.points i.val=polarPoint 1 (2*Real.pi*U.turn i.val) := by
      simpa [polarPoint,boundaryPoint,Nat.mod_eq_of_lt i.isLt] using U.lift.point i.val
    rw [hand]
    conv_lhs => rw [repA]
  · rw [dot_polarPoint,one_mul,mul_sub]
  · rw [Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,one_mul,mul_sub]
theorem phase {g} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (i : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (l h : ℚ) (a b : Foot) (hit : fits (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds) g i s l h a b) :
    let x:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U s
    ∃ t : ℝ,(l:ℝ)≤t ∧ t≤(h:ℝ) ∧
     dot (U.points i.val) x=length x*Real.cos (2*Real.pi*t) ∧
     cross (U.points i.val) x=length x*Real.sin (2*Real.pi*t) :=
  phase_with U cap _ (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.window U cap Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds) i s l h a b hit
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow
