module

public import DiskCovering.N28.Lower.B17.K8.JointReduction
public import DiskCovering.N28.Lower.B18.ShortChords

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightChords
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open B18.ShortChords B18.EightShell
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
def site (h8 : A.rim.size=8) (i : Fin 8) := A.rim.vertex (Fin.cast h8.symm i)
def index (h8 : A.rim.size=8) (i : Fin 8) := (Equiv.addLeft i).trans (finCongr h8.symm)
def turn (h8 : A.rim.size=8) (i : Fin 8) (j : Nat):=angle A (index A h8 i (Fin.ofNat 8 j))
def point (h8 : A.rim.size=8) (i : Fin 8) (j : Nat):=d (site A h8 (i+Fin.ofNat 8 j))

theorem inj (h8 : A.rim.size=8) : Function.Injective (site A h8) :=
  A.rim.vertex.injective.comp (finCongr h8.symm).injective

theorem next (h8 : A.rim.size=8) (i : Fin 8) :
    finRotate A.rim.size (Fin.cast h8.symm i)=Fin.cast h8.symm (i+1) :=by
  apply Fin.ext; simp [Fin.val_add,h8]

private theorem full (h8 : A.rim.size=8) (hu : σ<upperRadius) (i : Fin 8) :
    (∑ j∈Finset.range 8,turn A h8 i j)=2*Real.pi :=by
  rw [←Fin.sum_univ_eq_sum_range]
  have each (j : Fin 8) : turn A h8 i j.val=angle A (index A h8 i j) :=by
    simp [turn]
  simp_rw [each]
  rw [(index A h8 i).sum_comp]
  have hw:=A.shell_turn_one hu
  change (∑ j,angle A j/(2*Real.pi))=1 at hw
  rw [←Finset.sum_div] at hw
  exact (div_eq_iff (ne_of_gt (by positivity))).mp hw |>.trans (one_mul _)

private theorem arc (h8 : A.rim.size=8) (hn : NormalizedCover d upperRadius) (i : Fin 8) (n : Nat) :
    ((∑ j∈Finset.range n,turn A h8 i j : ℝ):Real.Angle)=phase (point A h8 i n)-phase (point A h8 i 0) :=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Real.Angle.coe_add,ih]
    have step : index A h8 i (Fin.ofNat 8 (n+1))=finRotate _ (index A h8 i (Fin.ofNat 8 n)) :=by
      rw [show index A h8 i (Fin.ofNat 8 n)=Fin.cast h8.symm (i+Fin.ofNat 8 n) from rfl,next A h8]
      apply congrArg (Fin.cast h8.symm)
      have e : Fin.ofNat 8 (n+1)=Fin.ofNat 8 n+1:=Fin.ext (by simp [Fin.ofNat,Fin.val_add,Nat.mod_add_mod])
      change i + Fin.ofNat 8 (n+1) = (i + Fin.ofNat 8 n) + 1
      rw [e,add_assoc]
    have e:turn A h8 i n=signedIncrement (point A h8 i n) (point A h8 i (n+1)) :=by
      dsimp only [turn,angle,point,site,shellPoint]
      rw [←step,signed_value_eq_increment (shell_pos A hn _) (shell_pos A hn _)]
      rfl
    have s₀ : 0 < length (point A h8 i n) := shell_pos A hn (index A h8 i (Fin.ofNat 8 n))
    have s₁ : 0 < length (point A h8 i (n+1)) := shell_pos A hn (index A h8 i (Fin.ofNat 8 (n+1)))
    rw [e, coe_inc s₀ s₁]
    abel

/-- Three through five successive shell edges cannot be spanned by an original
rod. Both parts of the circle wind once together; neither can wind after
closing it with a chord of angular width at most 1.62 radians. -/
theorem no_long (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (i : Fin 8) (n : Nat) (lo : 3≤n) (hi : n≤5) :
    4*upperRadius^2<sqDist (point A h8 i 0) (point A h8 i n) :=by
  by_contra! close
  let j:=fun k=>point A h8 i k
  let T:=fun k=>turn A h8 i k
  let v:=signedIncrement (j 0) (j n)
  have far (k):1-3*upperRadius≤length (j k):=shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem _)).2
  have norm (k):0<length (j k):=lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (far k)
  have sine:upperRadius<(1-3*upperRadius)*Real.sin (81/100) :=by
    have val:=mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (by norm_num : 0≤(81/100:ℝ)))
      (show 0≤1-3*upperRadius by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at val ⊢
    linarith only [val]
  have chord:=abs_le.mp (chord_angle (by norm_num [upperRadius,upperRadiusQ]) (far 0) (far n) close
    (by norm_num) (by linarith only [Real.pi_gt_three]) sine)
  have cap (k):0≤T k ∧ T k≤17/20:=by
    have :=angle_range A h8 hu hn (index A h8 i (Fin.ofNat 8 k)); dsimp only [T,turn]; constructor <;> linarith
  have cost (b m : Nat):(∑ k∈Finset.range m,T (b+k))≤(m:ℝ)*(17/20) :=by
    have h:=Finset.sum_le_sum (s:=Finset.range m) (fun k _=>(cap (b+k)).2)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h
  let s:=∑ k∈Finset.range n,T k
  have lower : 0≤s:=Finset.sum_nonneg (fun k _=>(cap k).1)
  have upper : s≤(5:ℝ)*(17/20) :=by
    have h:=cost 0 n
    have m:(n:ℝ)≤5:=by exact_mod_cast hi
    simp only [Nat.zero_add] at h
    linarith only [h,m]
  have eq : s-v=0 :=by
    apply angle_zero_of_abs_lt_two_pi
    · rw [Real.Angle.coe_sub,show (s:Real.Angle)=_ from arc A h8 hn i n,show (v:Real.Angle)=_ from coe_inc (norm 0) (norm n)]
      exact sub_self _
    · rw [abs_lt]; constructor <;> linarith only [chord.1,chord.2,lower,upper,Real.pi_gt_d2]
  have all:=full A h8 hu i
  have split:=Finset.sum_range_add T n (8-n)
  rw [show n+(8-n)=8 by omega] at split
  have tail:=cost n (8-n)
  have m:((8-n:Nat):ℝ)≤5:=by exact_mod_cast (show 8-n≤5 by omega)
  change (∑ k∈Finset.range 8,T k)=2*Real.pi at all
  change (∑ k∈Finset.range 8,T k)=s+_ at split
  linarith only [all,split,tail,m,eq,chord.2,Real.pi_gt_d2]

end
end DiskCovering.N28.Lower.B17.K8.EightChords
