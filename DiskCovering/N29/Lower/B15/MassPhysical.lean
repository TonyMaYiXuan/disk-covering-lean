module

public import DiskCovering.N29.Lower.B15.MassBoxes

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle vsmul vsub)
open Geometry.Radial (sqDist_vsmul)
open Exact.Interval Geometry.Basic.VectorAngle Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

theorem physical_box {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (i : O) :
    let a:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb i;let b:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb (i+1);let s:=p d (v (B.side i))
    ∀ (T F : Bounds) (k : ℕ),visit T F k=true → Contains T (angle a b) → Contains F (halfChord a b) → Paid a b s := by
  let a:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb i;let b:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb (i+1);let s:=p d (v (B.side i))
  have geo:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.source_fixed R M cap apart measured i
  have bottom:=(K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.original_radial M cap measured R i).2
  have tip : Real.cos (halfChord a b)=Real.sqrt (1-sqDist a b/4):=by
    unfold halfChord;rw [Real.cos_arcsin]
    congr 1;have h:=length_sq (vsub a b)
    change (length (vsub a b))^2=sqDist a b at h
    nlinarith only [h]
  have bound : (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ)-1-2*Real.cos (halfChord a b)≤length s:=by rw [tip];exact bottom
  change ∀ (T F : Bounds) (k : ℕ),visit T F k=true → Contains T (angle a b) → Contains F (halfChord a b) → Paid a b s
  intro T F k ok tbox fbox
  exact visit_sound geo.1.1 geo.1.2 geo.2.1 geo.2.2 bound (K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.radii M _) tbox fbox k ok

theorem original {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (i : O) (yes : full=true) :
    Paid (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb i) (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb (i+1)) (p d (v (B.side i))) := by
  have H:=(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.source_fixed R M cap apart measured i).2.2
  exact physical_box R M cap apart measured i DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.turnDomain DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.chordDomain 46 yes
    ⟨by simpa only [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.turnDomain,Rat.cast_zero] using H.angle.1.le,by norm_num [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.turnDomain];exact H.angle.2⟩
    ⟨by simpa only [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.chordDomain,Rat.cast_zero] using H.phase.1,by norm_num [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.chordDomain];linarith only [H.phase.2,Real.pi_lt_d6]⟩

theorem nonnegative (s : ℝ) : 0 ≤ supply s:=by
  have arc (R : ℝ) : 0≤K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.arc R s:=by
    unfold K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.arc;split_ifs <;> first | exact Real.pi_pos.le | exact le_rfl | exact Real.arccos_nonneg _
  unfold supply wA wB;push_cast;linarith only [arc rA,arc rB]

theorem shells_low {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (i : Fin m) :
    (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ)-3≤length (p d (v i)) := by
  let a:=ownerAt D hb (B.port i)
  have owner : a∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have low:=(DiskCovering.N29.Lower.Classification.AnnularPrice.original_radius M coarse cap owner).1
  obtain ⟨w,_,source,_⟩:=R.shell i
  let W:=vsmul (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ) w
  have has {x : Fin n} (mem : x∈({v i,v (finRotate m i),a}:Finset (Fin n))) : length (vsub W (p d x))≤1:=by
    apply length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ))
    change sqDist (vsmul (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ) w) (vsmul (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ) (d x))≤1^2
    rw [sqDist_vsmul]
    apply (mul_le_mul_of_nonneg_left ((source x mem).trans (pow_le_pow_left₀ M.covering.1 cap 2)) (sq_nonneg _)).trans
    norm_num [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,Root.cap]
  have one:=has (x:=a) (by simp);have two:=has (x:=v i) (by simp)
  have pair:=length_vsub_triangle (p d a) W (p d (v i))
  rw [length_vsub_swap (p d a) W] at pair
  have diff:=length_vsub_triangle (p d a) (p d (v i)) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at diff
  change (DiskCovering.N29.Lower.Classification.AnnularPrice.owners.lo:ℝ)≤length (p d a) at low
  norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.owners,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] at low ⊢
  linarith only [diff,pair,one,two,low]

theorem circles (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (coarse : 10/49≤r)
    (all : Q∪positiveOwners d=Finset.univ) :
    ((wA:ℝ)+wB)*Real.pi≤∑ x∈Q,supply (length (p d x)) := by
  have a:=K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.circle_supply (R:=(rA:ℝ)) M cap coarse all (by norm_num [rA]) (by norm_num [rA,K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.q])
  have b:=K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.circle_supply (R:=(rB:ℝ)) M cap coarse all (by norm_num [rB]) (by norm_num [rB,K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.q])
  simp only [supply,Finset.sum_add_distrib,←Finset.mul_sum,wA,wB];push_cast;linarith only [a,b]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
