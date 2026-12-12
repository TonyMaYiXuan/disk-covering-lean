module

public import DiskCovering.N29.Lower.B17.K10.SecondAtlasExit
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle
meta import DiskCovering.N29.Lower.B17.K10.SecondAtlasExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven.Ear Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.DeepCircle B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def orbit (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : RimIndex) := if p.2.1 then p.1-j else p.1+j
theorem pose_labels : ∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,∀ j : RimIndex,Central.Classification.SeventeenCentral.Catalog.permute p (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)=shellSite (orbit p j) := by native_decide
theorem rotate_labels : ∀ j : RimIndex,finRotate 10 j=j+1 := by decide
def scaledSite (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (i : Face) := rho d (sites C i)
def circleSites (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : RimIndex) := scaledSite C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)
def canonicalSites (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : RimIndex) := rho d (C.labels.core (shellSite j))
theorem movedSite (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : RimIndex) :
    circleSites C j=canonicalSites C (orbit C.pose j) := by
  change rho d (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)))=_
  rw [pose_labels];rfl

theorem far (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (i : RimIndex) : 1<length (circleSites C i) := by
  obtain ⟨_,_,rad,_⟩:=C.shellAngles
  rw [movedSite,canonicalSites,rho,length_vsmul_nonneg _ _ (show 0≤B17Unit22.DeepCircle.Q by norm_num)]
  have lo:=rad (orbit C.pose i)
  norm_num [B17Unit22.DeepCircle.Q];linarith only [lo]

def unitStep (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (i : RimIndex) :=
  Geometry.Basic.SignedAngle.turn (canonicalSites C i) (canonicalSites C (i+1))

theorem signed_step {u v : Point} {s : ℝ} (un : 0<length u) (vn : 0<length v) (ad : |s|=Geometry.Basic.VectorAngle.angle u v)
    (cs : cross u v=length u*length v*Real.sin s) (short : |s|≤82/100) :
    Geometry.Basic.SignedAngle.value (vsmul B17Unit22.DeepCircle.Q u) (vsmul B17Unit22.DeepCircle.Q v)=s ∧
    Geometry.Basic.SignedAngle.value (vsmul B17Unit22.DeepCircle.Q v) (vsmul B17Unit22.DeepCircle.Q u)= -s := by
  have a:=Geometry.Wheel.RelativeLiftAngle.angle_smul (a:=B17Unit22.DeepCircle.Q) (b:=B17Unit22.DeepCircle.Q) (by norm_num) (by norm_num) un vn
  have ar:=Geometry.Basic.VectorAngle.angle_symm (vsmul B17Unit22.DeepCircle.Q v) (vsmul B17Unit22.DeepCircle.Q u)
  have fc : cross (vsmul B17Unit22.DeepCircle.Q u) (vsmul B17Unit22.DeepCircle.Q v)=B17Unit22.DeepCircle.Q^2*(length u*length v*Real.sin s) := by
    rw [←cs];dsimp [vsmul,cross];ring
  have rev : cross (vsmul B17Unit22.DeepCircle.Q v) (vsmul B17Unit22.DeepCircle.Q u)= -cross (vsmul B17Unit22.DeepCircle.Q u) (vsmul B17Unit22.DeepCircle.Q v) := by
    dsimp [cross];ring
  have limits:=abs_le.mp short
  rcases lt_trichotomy s 0 with neg|z|pos
  · have sn:=Real.sin_neg_of_neg_of_neg_pi_lt neg (by linarith only [limits.1,Real.pi_gt_three])
    have sign : cross (vsmul B17Unit22.DeepCircle.Q u) (vsmul B17Unit22.DeepCircle.Q v)<0 := by rw [fc];exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (mul_pos un vn) sn)
    simp [Geometry.Basic.SignedAngle.value,rev,not_le.mpr sign,neg_nonneg.mpr sign.le,ar,a,←ad,abs_of_neg neg]
  · subst s;simp only [abs_zero] at ad
    simp [Geometry.Basic.SignedAngle.value,ar,a,←ad]
  · have sn:=Real.sin_pos_of_pos_of_lt_pi pos (by linarith only [limits.2,Real.pi_gt_three])
    have sign : 0<cross (vsmul B17Unit22.DeepCircle.Q u) (vsmul B17Unit22.DeepCircle.Q v) := by rw [fc];positivity
    simp [Geometry.Basic.SignedAngle.value,rev,sign.le,not_le.mpr (neg_neg_of_pos sign),ar,a,←ad,abs_of_pos pos]

def poseSign (p : Central.Classification.SeventeenCentral.Catalog.Pose) : ℝ:=if p.2.1 then -1 else 1

theorem wind_signed (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :
    (∑ j : RimIndex,Geometry.Basic.SignedAngle.turn (circleSites C j) (circleSites C (j+1)))=poseSign C.pose := by
  obtain ⟨a,geom,rad,short⟩:=C.shellAngles
  let v:=fun i=>C.labels.core (shellSite i)
  have pos (i):0<length (d (v i)):=lt_of_lt_of_le (by norm_num : (0:ℝ)<3349/10000) (rad i)
  have one (i : RimIndex) : Geometry.Basic.SignedAngle.value (canonicalSites C i) (canonicalSites C (i+1))=(a i).val ∧
      Geometry.Basic.SignedAngle.value (canonicalSites C (i+1)) (canonicalSites C i)= -(a i).val := by
    have z:=signed_step (pos i) (pos (finRotate 10 i)) (lift_angle geom pos i) (geom.2.1 i) (short i)
    simpa only [rotate_labels,canonicalSites,rho,v] using z
  have all : ∑ i : RimIndex,unitStep C i=1 := by
    simp only [unitStep,Geometry.Basic.SignedAngle.turn,fun i=>(one i).1,←Finset.sum_div,geom.1,div_self (by positivity : 2*Real.pi≠0)]
  have rv (i : RimIndex) : Geometry.Basic.SignedAngle.turn (canonicalSites C (i+1)) (canonicalSites C i)= -unitStep C i := by
    simp only [Geometry.Basic.SignedAngle.turn,unitStep,(one i).1,(one i).2,neg_div]
  simp_rw [movedSite]
  cases rev:C.pose.2.1 with
  | false=>
    have row (j:RimIndex): Geometry.Basic.SignedAngle.turn (canonicalSites C (orbit C.pose j)) (canonicalSites C (orbit C.pose (j+1)))=unitStep C (C.pose.1+j) := by
      simp [orbit,rev,unitStep,add_assoc]
    simp_rw [row]
    have sum:=Equiv.sum_comp (Equiv.addLeft C.pose.1) (unitStep C)
    simpa [all,poseSign,rev] using sum
  | true=>
    let dest : RimIndex→RimIndex:=fun j=>C.pose.1-(j+1)
    have inj : ∀ p : RimIndex,Function.Injective (fun j : RimIndex=>p-(j+1)) := by decide
    have inject : Function.Injective dest := inj _
    let E:=Equiv.ofBijective dest (Finite.injective_iff_bijective.mp inject)
    have row (j:RimIndex): Geometry.Basic.SignedAngle.turn (canonicalSites C (orbit C.pose j)) (canonicalSites C (orbit C.pose (j+1)))= -unitStep C (E j) := by
      have z:=rv (dest j)
      have e : dest j+1=C.pose.1-j := by dsimp [dest];abel
      rw [e] at z;simpa [orbit,rev,E,dest] using z
    simp_rw [row]
    rw [Finset.sum_neg_distrib,Equiv.sum_comp E,all];simp [poseSign,rev]

theorem wind (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :
    |∑ j : RimIndex,Geometry.Basic.SignedAngle.turn (circleSites C j) (circleSites C (j+1))|=1 := by
  rw [wind_signed];cases v:C.pose.2.1 <;> simp [poseSign,v]
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
