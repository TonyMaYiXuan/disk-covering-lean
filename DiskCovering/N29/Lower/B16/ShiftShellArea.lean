module

public import DiskCovering.N29.Lower.B16.ShiftBoundary
public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes
meta import DiskCovering.N29.Lower.B16.ShiftBoundary

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open scoped BigOperators Classical
noncomputable section

theorem abs_spin (u : Shell→Point) (a : Shell) (b : Bool) :
    |shellPoly (fun i => u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a b i))|=|shellPoly u| := by
  cases b with
  | false =>
    let e:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a false
    have f (i : Shell) : e (i+1)=e i+1 := by simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,add_assoc]
    have sum:=e.sum_comp (fun j => cross (u j) (u (j+1))/2)
    apply congrArg abs
    change (∑ i,cross (u (e i)) (u (e (i+1)))/2)=_
    simp_rw [f]
    exact sum
  | true =>
    let e:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (a-1) true
    have f (i : Shell) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true i=e i+1 ∧ DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (i+1)=e i := by
      constructor <;> simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin] <;> abel
    have rev (i : Shell) : cross (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true i)) (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (i+1)))/2=
        -(cross (u (e i)) (u (e i+1))/2) := by rw [(f i).1,(f i).2];dsimp [cross];ring
    unfold shellPoly
    simp_rw [rev]
    rw [Finset.sum_neg_distrib,e.sum_comp (fun j => cross (u j) (u (j+1))/2),abs_neg]

theorem abs_reflect (u : Shell→Point) (b : Bool) : |shellPoly (fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (u j))|=|shellPoly u| := by
  cases b with
  | false => rfl
  | true =>
    have rev (i : Shell) : cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true (u i)) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true (u (i+1)))/2= -(cross (u i) (u (i+1))/2) := by
      dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross];ring
    unfold shellPoly
    simp_rw [rev];rw [Finset.sum_neg_distrib,abs_neg]

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)} {v o : Shell→Fin n}

theorem shell_abs (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {p : Pose}
    (Z : Placed p W.drawing.hand W.drawing.outer W.drawing.inner r) :
    |shellMass Z.z|=|shellPoly (d ∘ v)| := by
  obtain ⟨a,b,perm⟩:=W.circle
  let t:=if p.reverse then p.start else -p.start
  let u : Shell→Point:= fun i => d (v (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a b i))
  have addr : ∀ (p : Pose) (i : Shell),ptr p (sSite i)=inner (oldShell p i) := by native_decide
  have pos (j : Shell) : oldShell p j=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t p.reverse j := by
    cases h : p.reverse <;> simp [t,oldShell,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,h]; abel
  have f (j : Shell) : Z.z (siteN (sSite j))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t p.reverse j)) := by
    rw [Z.sites,addr,in_eq,W.inner,perm,pos]
  change |shellPoly (Z.z ∘ centerS)|=_
  have eq : Z.z ∘ centerS=fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t p.reverse j)) := funext f
  rw [eq,abs_reflect (fun j => u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t p.reverse j)),abs_spin]
  exact abs_spin (d ∘ v) a b

theorem original_shell_cap (M : CappedMinimum 29 n r d) (count : (onBlock D.labels.1 Q).card≤13)
    (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    |shellPoly (d ∘ v)|≤13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  obtain ⟨T,positive⟩:=D.incidences.recurs.original_orientation M
  let C:=onBlock D.labels.1 Q
  have st:=identity T
  have sum : shellPoly (d ∘ v)=∑ f∈C,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    have rot : ∀ i : Shell,finRotate 11 i=i+1 := by decide
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    simp_rw [rot] at st
    unfold shellPoly; simp only [Function.comp_apply,←Finset.sum_div]
    rw [st,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f m
    have mem:= (Finset.mem_filter.mp m).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left mem,abs_of_pos (positive ⟨f,mem⟩),DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left mem]
  have pos : 0≤shellPoly (d ∘ v) := by
    rw [sum];apply Finset.sum_nonneg
    intro f hf
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (Finset.mem_filter.mp hf).1]
    exact div_nonneg (positive _).le (by norm_num)
  have pay:=Finset.sum_le_sum (s:=C) (fun f hf => DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering (Finset.mem_filter.mp hf).1)
  have upper : (C.card:ℝ)≤13 := by exact_mod_cast count
  have price := mul_le_mul_of_nonneg_right upper (mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] : 0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)) (sq_nonneg r))
  calc
    _ = shellPoly (d ∘ v) := abs_of_nonneg pos
    _ ≤ (C.card:ℝ)*((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) := by rw [sum];simpa only [Finset.sum_const,nsmul_eq_mul] using pay
    _ ≤ _ := by simpa only [mul_assoc] using price

theorem shell_cap (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {p : Pose}
    (Z : Placed p W.drawing.hand W.drawing.outer W.drawing.inner r)
    (M : CappedMinimum 29 n r d) (count : (onBlock D.labels.1 Q).card≤13)
    (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    shellMass Z.z≤13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  exact (le_abs_self _).trans ((shell_abs W Z).trans_le (original_shell_cap M count identity))
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
