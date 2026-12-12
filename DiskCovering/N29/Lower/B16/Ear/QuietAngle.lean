module

public import DiskCovering.N29.Lower.B16.Ear.QuietSpoke
public import DiskCovering.N29.Lower.Classification.OriginalDirectedFace

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed fromSlot layout)
open Geometry.Basic (cross dot length length_sq sqNorm)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

/-- Two subdivisions of the same oriented angle, allowing either bounding cross product
to vanish for the origin. The two original SOO angles are strict and choose the branch. -/
theorem same_sector {l w u z : Point} (lw : 0<cross l w) (wu : 0<cross w u) (nz : 0<length z)
    (lz : 0≤cross l z) (zu : 0≤cross z u) : angle l w+angle w u=angle l z+angle z u := by
  let A:=angle l w+angle w u;let B:=angle l z+angle z u
  have l0:=(lengths_pos_of_cross_pos lw).1
  have u0:=(lengths_pos_of_cross_pos wu).2
  have sp : length l*length u*Real.sin B=cross l u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz.ne')
    calc
      _ = cross l z*dot z u+dot l z*cross z u := by
        rw [cross_eq_of_nonneg lz,cross_eq_of_nonneg zu,gram l z,gram z u];dsimp only [B];rw [Real.sin_add];ring
      _ = sqNorm z*cross l u := by unfold dot cross sqNorm;ring
      _ = _ := by rw [length_sq]
  have cp : length l*length u*Real.cos B=dot l u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz.ne')
    calc
      _ = dot l z*dot z u-cross l z*cross z u := by
        rw [cross_eq_of_nonneg lz,cross_eq_of_nonneg zu,gram l z,gram z u];dsimp only [B];rw [Real.cos_add];ring
      _ = sqNorm z*dot l u := by unfold dot cross sqNorm;ring
      _ = _ := by rw [length_sq]
  have sine : Real.sin A=Real.sin B:=mul_left_cancel₀ (mul_pos l0 u0).ne' ((sin_sum_scaled lw wu).trans sp.symm)
  have cosine : Real.cos A=Real.cos B:=mul_left_cancel₀ (mul_pos l0 u0).ne' ((cos_sum_scaled lw wu).trans cp.symm)
  have circ : Real.cos (A-B)=1:=by rw [Real.cos_sub,cosine,sine];nlinarith only [Real.sin_sq_add_cos_sq B]
  let t:=(A-B)/2
  have c2 : Real.cos (2*t)=1:=by rwa [show 2*t=A-B by dsimp [t];ring]
  rw [Real.cos_two_mul] at c2
  have zero : Real.sin t=0:=by nlinarith only [Real.sin_sq_add_cos_sq t,c2,sq_nonneg (Real.sin t)]
  have a₁:=angle_pos_lt_pi_of_cross_pos lw;have a₂:=angle_pos_lt_pi_of_cross_pos wu
  have b₁:=angle_mem_Icc l z;have b₂:=angle_mem_Icc z u
  have range : -Real.pi<t ∧ t<Real.pi := by dsimp [t,A,B];constructor <;> linarith only [a₁.1,a₁.2,a₂.1,a₂.2,b₁.1,b₁.2,b₂.1,b₂.2]
  have vanish:=(Real.sin_eq_zero_iff_of_lt_of_lt range.1 range.2).mp zero
  change A=B;dsimp only [t] at vanish;linarith only [vanish]

theorem positive (M : CappedMinimum 29 n r d) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (j : Fin 15) :
    0<orient (p d (survivor D hb i j)) (p d (survivor D hb i (j+1))) (p d (R.w j)) := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let v:=survivor D hb i;let o:=ownerAt D hb
  have face : ({v j,v (j+1),R.w j}:Finset (Fin n))∈D.labels.1:=(labels j).symm ▸ R.face j
  have a : v j≠v (j+1):=names.ne ((by decide : ∀ k:Fin 15,k≠k+1) j)
  have b (k:Fin 15) : v k≠R.w j:=fun h=>R.outside j (h ▸ own k)
  have rim (s : Slot) : (o s,o (s+1))∈D.labels.2 := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have direction : Directed T {v j,v (j+1),R.w j} false (v j) (v (j+1)) := by
    by_cases first : j=0
    · subst j
      have ids:=(show ∀ i:Slot,fromSlot i 0=i ∧ fromSlot i (0+1)=i+2 by decide) i
      have starts : v 0=o i:=congrArg o ids.1
      have stops : v (0+1)=o (i+2):=congrArg o ids.2
      rw [starts,stops] at face ⊢
      have ear:=(Finset.mem_filter.mp (one.1.symm ▸ Finset.mem_singleton_self i : i∈DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.origins D hb)).2
      change ({o i,o (i+1),o (i+2)}:Finset (Fin n))∈D.labels.1 at ear
      have n₀:=(show ∀ k:Slot,k≠k+1 ∧ k≠k+2 ∧ k+1≠k+2 by decide) i
      have x:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne n₀.1
      have y:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne n₀.2.1
      have z:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne n₀.2.2
      have dir : Directed T {o i,o (i+1),o (i+2)} false (o i) (o (i+1)):=⟨ear,rim_directed T x (rim i) ear⟩
      apply neighbor_dir T (rotate_dir T x y z dir).2 face _ y.symm
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_self _ _)
      intro equal
      have mem : R.w 0∈({o i,o (i+1),o (i+2)}:Finset (Fin n)):=equal.symm ▸ (by simp)
      have ownAll:=(Finset.mem_filter.mp (one.2.1.symm ▸ Finset.mem_singleton_self (triangle D hb i) :
        triangle D hb i∈B17.K10.Classification.SeventeenTen.BridgeEars.allOwner D)).2
      exact R.outside 0 (ownAll mem)
    · have eq:=(layout i).2.2.2 j first
      have next : v (j+1)=o (fromSlot i j+1):=congrArg o eq.1
      refine ⟨face,rim_directed T a ?_ face⟩;rw [next];exact rim _
  have signed:=raw_dir_pos (d:=d) T a (b j) (b _) direction
  rw [raw,dite_eq_left face] at signed
  have tr:=pos ⟨_,face⟩
  have orig : 0<orient (d (v j)) (d (v (j+1))) (d (R.w j)):=by linarith only [signed,tr]
  change 0<orient (p d (v j)) (p d (v (j+1))) (p d (R.w j))
  simp only [p,scaled_orient]
  exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) orig
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
