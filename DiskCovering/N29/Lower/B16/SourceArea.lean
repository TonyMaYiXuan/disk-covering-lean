module

public import DiskCovering.N29.Lower.B16.SourceMetric
public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
open DiskCovering.N29.Lower.Classification (FaceSet Orientation PairLabels PhysicalDiagram Rim ShellPatch cycleNext onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured shellSide side)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators
noncomputable section

def polygon {k : Nat} [NeZero k] (p : Fin k→Point) := ∑ i,cross (p i) (p (i+1))/2
def rimNet (t : Row) (z : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Node→Point) :=
  polygon (z ∘ DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner)-
    ∑ i : O,orient (z (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner i)) (z (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner (i+1)))
      (z (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector t i)))/2

private theorem swap (x y : Point) : cross y x= -cross x y := by dsimp [cross];ring
private theorem refl_cross (b : Bool) (x y : Point) : cross (reflected b x) (reflected b y)=
    if b then -cross x y else cross x y := by cases b <;> simp [reflected,reflect_cross]
private theorem refl_orient (b : Bool) (x y z : Point) :
    orient (reflected b x) (reflected b y) (reflected b z)=if b then -orient x y z else orient x y z := by
  cases b <;> simp [reflected,reflect,orient,cross,vsub]; ring
private theorem orient_swap (x y z : Point) : orient y x z= -orient x y z := by
  dsimp [orient,vsub,cross];ring

theorem aligned (P : Pose) (i : O) :
    site P i=(if P.backwards then face P i+1 else face P i) ∧
    site P (i+1)=(if P.backwards then face P i else face P i+1) := by
  rcases P with ⟨t,a,b⟩
  cases b <;> simp [site,face] <;> abel

theorem face_bij (P : Pose) : Function.Bijective (face P) := by
  rcases P with ⟨t,a,b⟩
  cases b
  · exact (Equiv.addLeft a).bijective
  · change Function.Bijective (fun i : O => a-i-1)
    have cancel (i : O) : a-(a-i-1)-1 = i := by abel
    refine ⟨?_, fun i => ⟨_,cancel i⟩⟩
    intro i j eq
    exact (cancel i).symm.trans ((congrArg (fun x : O => a-x-1) eq).trans (cancel j))
def facePerm (P : Pose) : O ≃ O := Equiv.ofBijective (face P) (face_bij P)

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}

theorem owner_row (B : BoundWord A hb) (Y : Measured A) (i : O) :
    cross (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner i)) (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner (i+1)))=
      cross (d (ownerAt D hb (face B.pose i))) (d (ownerAt D hb (face B.pose i+1))) := by
  rw [zo,zo,refl_cross]
  rcases aligned B.pose i with ⟨p,q⟩
  cases h : B.pose.backwards
  · simp [h] at p q; simp [c,p,q]
  · simp [h] at p q; simp only [ite_true,c,p,q];rw [swap];ring

theorem face_row (B : BoundWord A hb) (Y : Measured A) (i : O) :
    orient (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner i)) (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner (i+1)))
        (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector B.pose.row i)))=
      orient (d (ownerAt D hb (face B.pose i))) (d (ownerAt D hb (face B.pose i+1)))
        (d (A.third (slot hb (face B.pose i)))) := by
  rw [zo,zo,zs,refl_orient,B.soa]
  rcases aligned B.pose i with ⟨p,q⟩
  cases h : B.pose.backwards
  · simp [h] at p q; simp [c,s,p,q]
  · simp [h] at p q; simp only [ite_true,c,s,p,q];rw [orient_swap];ring

theorem whole (B : BoundWord A hb) (Y : Measured A) :
    polygon (z B Y ∘ DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner)=∑ e∈D.labels.2,cross (d e.1) (d e.2)/2 := by
  rw [←D.listed.2.2,PairLabels,Finset.sum_image (fun _ _ _ _ h => D.listed.1 (congrArg Prod.fst h))]
  let e := (facePerm B.pose).trans (slot hb)
  calc
    _ = ∑ i : O,cross (d (D.owner (e i))) (d (D.owner (cycleNext (e i))))/2 := by
      unfold polygon;apply Finset.sum_congr rfl;intro i _
      change _=cross (d (D.owner (slot hb (face B.pose i)))) (d (D.owner (cycleNext (slot hb (face B.pose i)))))/2
      rw [show cycleNext (slot hb (face B.pose i)) = slot hb (face B.pose i+1) from slot_next hb _]
      exact congrArg (fun a : ℝ => a/2) (owner_row B Y i)
    _ = _ := Equiv.sum_comp e (fun i => cross (d (D.owner i)) (d (D.owner (cycleNext i)))/2)

theorem net (B : BoundWord A hb) (Y : Measured A) :
    rimNet B.pose.row (z B Y)≤((D.labels.1.card-(positiveOwners d).card : Nat):ℝ)*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*r^2 := by
  rw [rimNet,whole]
  let e := (facePerm B.pose).trans (slot hb)
  have same : (∑ i : O,orient (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner i)) (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner (i+1)))
      (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector B.pose.row i)))/2)=
      ∑ i,orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
    calc
      _ = ∑ i : O,orient (d (D.owner (e i))) (d (D.owner (cycleNext (e i)))) (d (A.third (e i)))/2 := by
        apply Finset.sum_congr rfl;intro i _
        change _=orient (d (D.owner (slot hb (face B.pose i)))) (d (D.owner (cycleNext (slot hb (face B.pose i)))))
          (d (A.third (slot hb (face B.pose i))))/2
        rw [show cycleNext (slot hb (face B.pose i)) = slot hb (face B.pose i+1) from slot_next hb _]
        exact congrArg (fun a : ℝ => a/2) (face_row B Y i)
      _ = _ := Equiv.sum_comp e (fun i => orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2)
  rw [same];exact Y.ownerNet

/-- For the 12-site block its original thirteen central faces and the 25 actual
annular faces pay the common two area caps directly. -/
theorem twelveCaps (P : ShellPatch (positiveOwners d) Q D.labels.1) (Y : Full D Q v o)
    (h : covers n d r) (hk : P.size=9) (hQ : Q.card=12) (hb : (positiveOwners d).card=16)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (stokes : DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2 ∧
    (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)≤(40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2 := by
  let F := onBlock D.labels.1 Q
  have count : F.card=13 := by have := P.face_count;dsimp [F];omega
  have le : D.labels.1.card≤38 := by
    let I := Finset.univ.image (shellSide v o)
    let H := Finset.univ.image (side D Y.third)
    have i : I.card=9 := by simp [I,Finset.card_image_of_injective _ Y.distinctShell]
    have j : H.card=16 := by simp [H,Finset.card_image_of_injective _ Y.distinctRim,hb]
    have all : D.labels.1=(F∪I)∪H := Y.fill
    rw [all]
    have left := Finset.card_union_le F I
    have right := Finset.card_union_le (F∪I) H
    omega
  have charge (E : FaceSet n) (sub : E⊆D.labels.1) :
      (∑ f∈E,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)≤(E.card:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
    have bound := Finset.sum_le_sum (s:=E) (fun f hf => DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T h (sub hf))
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using bound
  have central := charge F (Finset.filter_subset _ _)
  have full := charge D.labels.1 (fun _ mem => mem)
  have physical : (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2=∑ f∈F,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at stokes
    rw [stokes,Finset.sum_div];apply Finset.sum_congr rfl;intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (pos ⟨f,fm⟩),DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left fm]
  rw [physical,←DiskCovering.N29.Lower.Classification.OriginalArea.raw_stokes T d]
  rw [count] at central
  constructor
  · norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at central ⊢;nlinarith only [central,sq_nonneg r]
  · have maxF : (D.labels.1.card:ℝ)≤38 := by exact_mod_cast le
    have upper := mul_le_mul_of_nonneg_right maxF (mul_nonneg
      (show (0:ℝ)≤DiskCovering.N29.Lower.Classification.OriginalArea.faceCap by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) (sq_nonneg r))
    norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at full upper ⊢
    nlinarith only [full,upper,sq_nonneg r]

def sign (flip : Bool) : ℝ := if flip then -1 else 1
theorem shell_row (B : BoundWord A hb) (Y : Measured A) (j : S) :
    cross (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell j)) (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (j+1)))=
    sign (B.pose.backwards != B.reverseShell)*cross (d (v (B.atEdge j))) (d (v (B.atEdge j+1))) := by
  rw [zs,zs,refl_cross]
  have eq := B.along j
  have id := B.edge_eq j
  cases b : B.reverseShell
  · simp [b] at eq id
    cases a : B.pose.backwards <;> simp [sign,s,id,eq]
  · simp [b] at eq id
    have back : B.atEdge j+1=B.sh j := by rw [id,eq,sub_add_cancel]
    have same : cross (s B j) (s B (j+1))= -cross (d (v (B.atEdge j))) (d (v (B.atEdge j+1))) := by
      rw [back,id];exact swap _ _
    rw [same];cases a : B.pose.backwards <;> simp [sign]

theorem shellArea (B : BoundWord A hb) (Y : Measured A) (nonneg : 0≤polygon (d ∘ v)) :
    polygon (z B Y ∘ DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell)≤polygon (d ∘ v) := by
  let e := Equiv.ofBijective B.atEdge ⟨B.edge_inj,Finite.injective_iff_surjective.mp B.edge_inj⟩
  have eq : polygon (z B Y ∘ DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell)=sign (B.pose.backwards != B.reverseShell)*polygon (d ∘ v) := by
    unfold polygon;simp only [Function.comp_apply,shell_row,mul_div_assoc,←Finset.mul_sum]
    exact congrArg (_ * ·) (e.sum_comp (fun j : S => cross (d (v j)) (d (v (j+1)))/2))
  rw [eq];cases h : (B.pose.backwards != B.reverseShell) <;> simp [sign]; linarith

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
