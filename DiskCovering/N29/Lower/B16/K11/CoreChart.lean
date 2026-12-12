module

public import DiskCovering.N29.Lower.B16.K11.CoreCutData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.Cut
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross length_nonneg length_sq sqNorm vsub)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular (Node inn shellArea Placed AreaWallet)
open scoped BigOperators

structure Chart (z : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Point) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (r : ℝ) where
  point : Fin 13→Point
  start : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S
  back : Bool
  shell : ∀ j,z j=point (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back start j))
  positive : ∀ f,0≤area point (triangle s back f)
  upper : ∀ f,area point (triangle s back f)≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  disk : ∀ f,∃ w,∀ j∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f,sqDist (point j) w≤r^2
  radius : ∀ j k : Fin 13,11≤j.val → 11≤k.val → j≠k → (∃ f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face,j∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f ∧ k∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f) → sqNorm (point j)≤(coreRadius:ℝ)^2
  leg : ∀ f u v,u∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f → v∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f → sqDist (point u) (point v)≤4*r^2

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Nat} {b : Bool} {a : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S}

private theorem oriented_area (x : Fin 13→Point) (t : Fin 13 × Fin 13 × Fin 13)
    (b rev back flip : Bool) :
    area (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (x i))
      (if flip != rev then (t.1,t.2.2,t.2.1) else t) =
    (if b != (rev != back) then
      -area x (if flip != back then (t.1,t.2.2,t.2.1) else t)
    else area x (if flip != back then (t.1,t.2.2,t.2.1) else t)) := by
  cases b <;> cases rev <;> cases back <;> cases flip <;>
    simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,area,Residual.Receiver.mirror,Geometry.Rod.orient,cross,vsub] <;> ring

attribute [local irreducible] DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt Annular.CoreMesh.sites in
theorem chart (B : Attached D Q v rfl) (Z : Placed W w b a) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (costs : AreaWallet w Z.z r) (fees : Physical B) :
    ∃ C : Chart (Z.z∘inn) B.index r,∀ j,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.sourceLabel W w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j) =
      B.label (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j)) := by
  let x := fun i : Fin 13 => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (B.label i))
  obtain ⟨u,c,turn⟩ := W.circle
  obtain ⟨p,rev,same⟩ := Annular.Discount.addresses u a B.start c b B.backwards
  have cycle (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin p rev j=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin rev p j := by cases rev <;> simp [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin,sub_eq_add_neg]
  have labels (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.sourceLabel W w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j) =
      B.label (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin rev p j)) := by
    rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.sourceLabel,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.label_shell,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.lab_shell,turn]
    calc
      _ = B.label (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin B.backwards B.start ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin u c) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j)))) :=
        B.shell ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin u c) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j))
      _ = _ := congrArg (fun s => B.label (shellSite s)) ((same j).trans (cycle j))
  have actual (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) : Z.z (inn j)=x (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin rev p j)) := by
    change Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j))=_
    rw [Z.sites,labels]
  have chain : (∑ f,area x (triangle B.index rev f))=shellArea Z.z := by
    have rim : Z.z∘inn=fun j => (x∘shellSite) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin rev p j) := funext actual
    rw [shellArea,rim,spin]
    exact sourceSum _ _ _
  have sign (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : area x (triangle B.index rev f)=
      if b != (rev != B.backwards) then -wallet B f else wallet B f := by
    exact oriented_area (d∘B.label) (Annular.CoreMesh.sites B.index f) b rev B.backwards (flip B.index f)
  have positive : 0 < shellArea Z.z := by
    have lim := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2)
      (show 0≤11*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap])
    have lower : 0 < (137/5:ℝ)*(Root.cap:ℝ)^2-11*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*(Root.cap:ℝ)^2 := by
      norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap,Root.cap]
    linarith only [lower,lim,costs.interior]
  have sameArea (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : area x (triangle B.index rev f)=wallet B f := by
    cases flipped : b != (rev != B.backwards) with
    | false => simpa [flipped] using sign f
    | true =>
      have neg : ∀ i : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face,area x (triangle B.index rev i) ≤ 0 := by
        intro i
        rw [sign,ite_eq_left flipped];exact neg_nonpos.mpr (fees.2 _).1.le
      rw [←chain] at positive
      exact (not_lt_of_ge (Finset.sum_nonpos (fun f _ => neg f)) positive).elim
  have disk (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : ∃ wt,∀ j∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f,sqDist (x j) wt≤r^2 := by
    obtain ⟨w0,_,legs,_⟩ := B.witnesses _ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.member B.index f)
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b w0, fun j hj => by simpa [x,dist_orient] using legs j hj⟩
  refine ⟨⟨x,p,rev,actual,fun f => (fees.2 f).1.le.trans (sameArea f).symm.le,fun f => (sameArea f).trans_le (fees.2 f).2,disk,?_,?_⟩,labels⟩
  · rintro j k hj hk ne ⟨f,mj,mk⟩
    have orig : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f).map B.label ∈ D.labels.1 := by
      have mem : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f).map B.label ∈ onBlock D.labels.1 Q := by
        rw [←B.faces];exact Finset.mem_image_of_mem _ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.member B.index f)
      exact (Finset.mem_filter.mp mem).1
    have adj := B18.Classification.Eighteen.Chord.adjacent_of_face orig (B.label.injective.ne ne) (Finset.mem_map.mpr ⟨_,mj,rfl⟩) (Finset.mem_map.mpr ⟨_,mk,rfl⟩)
    have h := B.radius _ _ hj hk ne adj
    cases b <;> simpa [x,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,sqNorm] using h
  intro f i j hi hj
  by_cases eq : i=j
  · subst j;simp [sqDist];positivity
  · let F:= (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f).map B.label
    have mem : F∈D.labels.1 := by
      have g : F ∈ onBlock D.labels.1 Q := by rw [←B.faces];exact Finset.mem_image_of_mem _ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.member B.index f)
      exact (Finset.mem_filter.mp g).1
    have adj := B18.Classification.Eighteen.Chord.adjacent_of_face mem (B.label.injective.ne eq)
      (Finset.mem_map.mpr ⟨_,hi,rfl⟩ : B.label i∈F) (Finset.mem_map.mpr ⟨_,hj,rfl⟩ : B.label j∈F)
    have len := DiskCovering.N29.Lower.Classification.Eighteen.edge_length D M.covering adj
    have sq := pow_le_pow_left₀ (length_nonneg _) len 2
    rw [length_sq] at sq
    change sqDist (d (B.label i)) (d (B.label j)) ≤ (2*r)^2 at sq
    simp only [x,dist_orient]
    nlinarith only [sq]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.Cut
