module

public import DiskCovering.N29.Lower.B16.ShiftPlacement
meta import DiskCovering.N29.Lower.B16.ShiftPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators Fin.NatCast
noncomputable section
def smallFace (i : O) : Fin 27 := ⟨i.val,by omega⟩
def shellFace (j : Shell) : Fin 27 := ⟨16+j.val,by omega⟩
def seamLeg (i : O) : Fin 113 := ⟨2*i.val,by omega⟩
def bodyLeg (f : Fin 27) (l : Fin 3) : Fin 113 := ⟨32+3*f.val+l.val,by omega⟩
def atFace (f : Fin 27) (l : Fin 3) : Source := vertex (face.get f) l
def shellOwner (p : Pose) (j : Shell) : O := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt ref.get j.val+ref.get j+switch p j:ℕ):O)

set_option maxRecDepth 16384 in
theorem addresses : (∀ i,leg.get (seamLeg i)=(anchorN i,siteN (oSite i))) ∧
    (∀ f l,leg.get (bodyLeg f l)=(faceN f,siteN (atFace f l))) ∧
    (∀ i,atFace (smallFace i) 0=oSite i) ∧ (∀ j,atFace (shellFace j) 0=sSite j) := by decide
set_option maxHeartbeats 0 in
theorem shell_ports : ∀ (p : Pose) (j : Shell),ptr p (atFace (shellFace j) 1)=ptr p (oSite (shellOwner p j)) := by native_decide

variable {p : Pose} {h o : O→Point} {s : Shell→Point} {r : ℝ}
def apexN (i : O) := siteN (atFace (smallFace i) 2)
def centerO (i : O) := siteN (oSite i)
def centerS (j : Shell) := siteN (sSite j)

/-- The 27 individual lower radial bounds and the weak sum of all 16
crossed anchor-to-apex rods, evaluated on the same 74 matrix coordinates. -/
structure Radii (z : Node→Point) : Prop where
  outer : ∀ i,(1-(Root.cap:ℝ))^2≤sqNorm (z (centerO i))
  shell : ∀ j,(1-3*(Root.cap:ℝ))^2≤sqNorm (z (centerS j))
  across : ∀ i,sqDist (z (anchorN i)) (z (apexN i))≤9*(Root.cap:ℝ)^2
  total : (∑ i,sqDist (z (anchorN i)) (z (apexN i)))≤(16*9:ℝ)*(Root.cap:ℝ)^2

theorem radii (Z : Placed p h o s r) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : Radii Z.z := by
  let dist := fun a b : Node => length (vsub (Z.z a) (Z.z b))
  have rod (e : Fin 113) : dist (leg.get e).1 (leg.get e).2≤r :=
    length_le_radius_of_sqDist_le hr (Z.rods e)
  have seam (i) : dist (anchorN i) (centerO i)≤r := by
    simpa only [addresses.1,centerO] using rod (seamLeg i)
  have faceRod (f) (l) : dist (faceN f) (siteN (atFace f l))≤r := by
    simpa only [addresses.2.1] using rod (bodyLeg f l)
  have tri (a b c : Node) : dist a c≤dist a b+dist b c := length_vsub_triangle _ _ _
  have sym (a b : Node) : dist a b=dist b a := length_vsub_swap _ _
  have far (i : O) (y : Node) : 1≤dist (anchorN i) y+length (Z.z y) := by
    have len : length (Z.z (anchorN i))=1 := by
      dsimp [length];rw [show sqNorm (Z.z (anchorN i))=1 from Z.order.unit_length i,Real.sqrt_one]
    simpa only [length_vsub_zero,len] using length_vsub_triangle (Z.z (anchorN i)) (Z.z y) (0,0)
  have shellEdge (j) : dist (anchorN (shellOwner p j)) (centerS j)≤3*r := by
    let i := shellOwner p j
    let f := shellFace j
    have eq : Z.z (siteN (atFace f 1))=Z.z (centerO i) := by
      simp only [centerO,Z.sites,f,i,shell_ports]
    have v := faceRod f 1
    change length (vsub _ (Z.z (siteN (atFace f 1))))≤r at v
    rw [eq] at v
    change dist (faceN f) (centerO i)≤r at v
    have w : dist (faceN f) (centerS j)≤r := by simpa only [f,addresses.2.2.2,centerS] using faceRod f 0
    exact le_trans (tri _ (centerO i) _) (by linarith only [seam i,tri (centerO i) (faceN f) (centerS j),sym (centerO i) (faceN f),v,w])
  have u0 : (0:ℝ)≤Root.cap := hr.trans hu
  have one : (0:ℝ)≤1-3*(Root.cap:ℝ) := by norm_num [Root.cap]
  have across (i : O) : sqDist (Z.z (anchorN i)) (Z.z (apexN i))≤9*(Root.cap:ℝ)^2 := by
    let f := smallFace i
    have v : dist (faceN f) (centerO i)≤r := by simpa only [f,centerO,addresses.2.2.1] using faceRod f 0
    have w : dist (faceN f) (apexN i)≤r := faceRod f 2
    have bound : dist (anchorN i) (apexN i)≤3*(Root.cap:ℝ) := by
      linarith only [seam i,tri (anchorN i) (centerO i) (apexN i),tri (centerO i) (faceN f) (apexN i),
        sym (centerO i) (faceN f),v,w,hu]
    have bd := pow_le_pow_left₀ (length_nonneg _) bound 2
    rw [length_sq] at bd
    change sqDist (Z.z (anchorN i)) (Z.z (apexN i))≤(3*(Root.cap:ℝ))^2 at bd
    nlinarith only [bd]
  refine ⟨?_,?_,across,?_⟩
  · intro i
    rw [←length_sq]
    exact pow_le_pow_left₀ (by linarith only [one,u0]) (by linarith only [far i (centerO i),seam i,hu]) 2
  · intro j
    rw [←length_sq]
    exact pow_le_pow_left₀ one (by linarith only [far (shellOwner p j) (centerS j),shellEdge j,hu]) 2
  · have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => across i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_assoc] using sum

def Priced {m : ℕ} [NeZero m] {g : Fin m→ℕ} {r : ℝ} (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) : Prop :=
  ∀ h : m=11,
    let t := finCongr h.symm
    (∀ p : Pose,¬∀ j,g (t j)=rawWord p j) ∨ ∃ p : Pose,(∀ j,g (t j)=rawWord p j) ∧
      ∃ Z : Placed p B.hand B.outer (fun j => B.inner (t j)) r,Radii Z.z

theorem priced {m : ℕ} [NeZero m] {g : Fin m→ℕ} {r : ℝ} (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : Priced B := by
  intro h
  rcases tested B h with miss|⟨p,hit,⟨Z⟩⟩
  · exact Or.inl miss
  · exact Or.inr ⟨p,hit,Z,radii Z hr hu⟩
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
