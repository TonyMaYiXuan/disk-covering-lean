module

public import DiskCovering.N30.Lower.B18.Caps.Force.Data
public import DiskCovering.N30.Lower.B18.Planar.MeasuredRing

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapForce (Node Price micro sound)
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (Rotation length length_le_of_sq_le sqNorm)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Fans.Window.B18Actual.FanMount Classification.OwnerWindows Fans.B18Actual.FanChart

/-- All rows below use three consecutive shells, their actual two outside
SSO faces and their single common central SSS face. At a marked jump the
first of the two fringe faces has three owners. The second has one shell. -/
def placement (fs : List (List Nat)) (p : Price) (r : Ring) (s : Fin 10) (back : Bool) (origin : Nat) : Mount :=
  let base : ℤ:=if back then («prefix» r (s.val+1):ℤ)-origin else («prefix» r s.val:ℤ)-1-origin
  let dir : ℤ:=if back then -1 else 1
  let pin:=fun j : Nat=>((base+dir*j)%18).toNat
  let own:=fun j : Nat=>18+(pin j+(if back then 0 else 1))%18
  let shell:=fun j : Nat=>36+(((s.val:ℤ)+dir*j)%10).toNat
  let geom:=(List.range p.word.length).flatMap fun k=>
    let a:=(p.word.take k).sum
    let count:=p.word.getD k 0
    let fringe:=(List.range count).map fun d=>
      let j:=a+d
      if p.ear=(j:ℤ) then face fs [own j,own (j+1),own (j+2)]
      else if 0≤p.ear ∧ p.ear+1=(j:ℤ) then face fs [shell k,own (j-1),own (j+1)]
      else face fs [shell k,own j,own (j+1)]
    fringe++(if k+1<p.word.length then [face fs [shell k,shell (k+1),own (a+count)]] else [])
  ⟨((List.range (p.h+1)).map pin++(List.range p.h).map own++(List.range p.word.length).map shell++
      geom++[face fs [shell 0,shell 1,shell 2]]).toArray,base,back⟩

def bound (n : Nat) (G : List (Nat×Nat)) (m : Mount) (p : Price) :=
  (List.finRange 40).all (fun i=>if i.val≤p.h then m.pin n i.val else true) &&
    p.edges.all (fun e=>decide ((m.image e.a.val,m.image e.b.val)∈G ∨ (m.image e.b.val,m.image e.a.val)∈G))

private theorem mirror_norm (b : Bool) (p : Point) : sqNorm (Planar.B18Actual.OriginalAngle.mirror b p)=sqNorm p:=by
  cases b
  · rfl
  · dsimp [sqNorm,Planar.B18Actual.OriginalAngle.mirror]; ring

noncomputable section
variable {b : Nat} [NeZero b] {G : List (Nat×Nat)}
private def rotate (x : ℝ) : Rotation :=
  ⟨Real.cos (-(2*Real.pi*x)),Real.sin (-(2*Real.pi*x)),Real.cos_sq_add_sin_sq _⟩

private theorem shift (x y : ℝ) : (rotate x).apply (boundaryPoint y)=boundaryPoint (y-x) := by
  have add : 2*Real.pi*(y-x)=-(2*Real.pi*x)+2*Real.pi*y:=by ring
  apply Prod.ext <;> simp only [rotate,DiskCovering.Geometry.Basic.Rotation.apply,boundaryPoint,add,Real.cos_add,Real.sin_add]

theorem mounted (N : Network b G) (m : Mount) (p : Price) (member : p∈book)
    (win : bound b G m p=true) (old : angle N m p.h-angle N m 0≤(micro p.hi:ℝ)) :
    angle N m p.h-angle N m 0≤(micro p.lo:ℝ) := by
  by_contra! violates
  let theta (i : Nat):=angle N m i-angle N m 0
  let spin:=rotate (angle N m 0)
  let z (v : Node):=spin.apply (Fans.Window.B18Actual.FanMount.point N m v)
  obtain ⟨pins,wires⟩:=Bool.and_eq_true_iff.mp win
  have nodeId (v : Node) : Fans.Window.B18Actual.FanArc.atNode v.val=v:=Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have nodeEq (v : Node) : Fans.Window.B18Actual.FanMount.point N m v=Planar.B18Actual.OriginalAngle.mirror m.back (N.point (m.image v.val)):=by
    change _=Planar.B18Actual.OriginalAngle.mirror m.back (N.point (m.slots.getD (Fans.Window.B18Actual.FanArc.atNode v.val).val 0))
    rw [nodeId];rfl
  apply sound p (paid p member) z theta
  · intro v
    apply length_le_of_sq_le (by norm_num)
    change sqNorm (spin.apply _ )≤_
    rw [DiskCovering.Geometry.Basic.Rotation.sqNorm_apply,nodeEq,mirror_norm,one_pow]
    exact N.disk _
  · intro j
    have attach:=List.all_eq_true.mp wires _ (List.get_mem p.edges j)
    have pole (v w : Nat) : sqDist (N.point v) (N.point w)=sqDist (N.point w) (N.point v):=by dsimp [sqDist];ring
    apply length_le_of_sq_le (show 0≤upperRadius by norm_num [upperRadius,upperRadiusQ])
    change sqDist (spin.apply _) (spin.apply _)≤_
    rw [DiskCovering.Geometry.Basic.Rotation.sqDist_apply,nodeEq,nodeEq,Planar.B18Actual.OriginalAngle.mirror_dist]
    rcases of_decide_eq_true attach with forward|back
    · exact N.rods _ _ forward
    · exact (pole _ _).trans_le (N.rods _ _ back)
  · intro v inDomain
    have pin:=List.all_eq_true.mp pins v (List.mem_finRange v)
    rw [ite_eq_left inDomain] at pin
    change spin.apply (Fans.Window.B18Actual.FanMount.point N m v)=_
    have hit:=Fans.Window.B18Actual.FanMount.label N m v.val pin
    rw [nodeId v] at hit
    rw [hit,shift]
  · exact sub_self _
  · intro v inside
    have left:=Fans.Window.B18Actual.FanMount.between N m 0 v.val (Nat.zero_le _)
    have right:=Fans.Window.B18Actual.FanMount.between N m v.val p.h inside
    simp only [Nat.sub_zero] at left
    have gap : (maxTurn:ℝ)≤(69967:ℝ)/1000000:=by norm_num [maxTurn]
    have iBound:=mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg v.val : (0:ℝ)≤v.val)
    have tailBound:=mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (p.h-v.val) : (0:ℝ)≤(p.h-v.val:Nat))
    constructor
    · by_cases enough : (p.h-v.val)*69967≤p.lo
      · dsimp only [theta]
        have lower : (micro p.lo:ℝ)=(p.lo:ℝ)/1000000:=by unfold micro;push_cast;rfl
        rw [lower] at violates
        unfold micro
        push_cast [Nat.cast_sub enough]
        linarith only [right.2,tailBound,violates]
      · rw [Nat.sub_eq_zero_of_le ((lt_of_not_ge enough).le)]
        simpa only [theta,micro,Nat.cast_zero,Int.cast_zero,zero_div,Rat.cast_zero] using left.1
    · by_cases first : p.hi≤v.val*69967
      · rw [min_eq_left (by exact_mod_cast first : (p.hi:ℤ)≤(v.val:ℤ)*69967)]
        dsimp only [theta]
        linarith only [right.1,old]
      · rw [min_eq_right (by exact_mod_cast (le_of_not_ge first) : (v.val:ℤ)*69967≤(p.hi:ℤ))]
        unfold micro
        dsimp only [theta]
        push_cast
        linarith only [left.2,iBound]

end
end DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
