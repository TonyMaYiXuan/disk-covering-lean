module

public import DiskCovering.N26.Lower.B16.Caps.Span
public import DiskCovering.N26.Lower.B16.K9.TwoEars

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open K9.Residual.B16Nine.TwoEars DiskCovering.N26.Lower.Minimality Minimality.AnnulusFaces Minimality.BoundaryCaps26
open DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea Minimality.EarRows
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16)

private def choices {n : Nat} (i : Fin n) : Finset (Finset (Fin n)) :=
  {sides i,triple i,chord ((finRotate n).symm i)}

private theorem distinguish {n : Nat} (hn : n=16) (i j : Fin n)
    (s : Finset (Fin n)) (one : s∈choices i) (two : s∈choices j) : i=j := by
  subst n
  have tab : ∀ a b : Fin 16, a≠b → Disjoint (choices a) (choices b) := by decide +kernel
  by_contra distinct
  exact (Finset.disjoint_left.mp (tab i j distinct)) one two

private def ears (i : Fin D.B) (h : i∈earStarts D.boundary) := (actualEar D hb h).some
private def pick (i : Fin D.B) : D.Face :=
  if hi : i∈earStarts D.boundary then (ears D hb i hi).front
  else if hp : (finRotate D.B).symm i∈earStarts D.boundary then (ears D hb _ hp).back
  else row D i

include cap hm in
private theorem represented (f : D.Face) (pure : f.val⊆unitBoundaryCells D.center) :
    ∃ i,∃ h : i∈earStarts D.boundary, f=(ears D hb i h).front := by
  obtain ⟨i,eq⟩ := B16Caps.shape D cap hm hb f pure
  have distinct : D.boundary.owner (D.boundary.next (D.boundary.next i))≠D.boundary.owner i :=
    D.boundary.owner_injective.ne (D.boundary.next_next_ne_self (by change 3≤D.B; omega) _)
  have h : i∈earStarts D.boundary := Finset.mem_filter.mpr ⟨Finset.mem_univ _,distinct,f.witness,
    f.witness_mem D.normalizedCover.no_three_collinear _ (by rw [eq]; simp),
    f.witness_mem D.normalizedCover.no_three_collinear _ (by rw [eq]; simp)⟩
  exact ⟨i,h,Subtype.ext (eq.trans (ears D hb i h).shape.symm)⟩

include cap hm hb in
private theorem backMarks {i : Fin D.B} (ear : Ear D i) : marks D ear.back=chord i := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (back_chord D ear)
  rw [(local_order hb i i).2.1]
  apply marks_small D
  intro pure
  obtain ⟨j,hj,eq⟩ := represented D cap hm hb ear.back pure
  have s := back_chord D ear
  rw [eq,front_marks] at s
  have same := (local_order hb j i).2.2.2.1 s
  subst j
  exact ear.distinct (Subtype.ext (ear.shape.trans (by rw [eq,(ears D hb i hj).shape])))

include cap hm in
private theorem signature (i : Fin D.B) : marks D (pick D hb i)∈choices i := by
  unfold pick
  split_ifs with present previous
  · rw [front_marks]; simp [choices]
  · rw [backMarks D cap hm hb]; simp [choices]
  · have sub : sides i⊆marks D (row D i) := by
      intro j hj
      apply (mem_marks D _ _).2
      apply paired D i
      simpa only [sides,DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.mem_insert,Finset.mem_singleton,
        (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),D.boundary.owner_injective.eq_iff] using hj
    have eq : sides i=marks D (row D i) := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [(local_order hb i i).1]
      apply marks_small D
      intro pure
      obtain ⟨j,h,front⟩ := represented D cap hm hb (row D i) pure
      rw [front,front_marks] at sub
      have near := (local_order hb j i).2.2.2.2.1 sub
      simp only [sides,Finset.mem_insert,Finset.mem_singleton] at near
      rcases near with rfl|eq
      · exact present h
      · exact previous (by simpa only [eq,Equiv.symm_apply_apply] using h)
    rw [←eq]; simp [choices]

include hb in
private theorem disjoint_ears : (↑(earStarts D.boundary):Set (Fin D.B)).PairwiseDisjoint sides := by
  intro i hi j hj different
  apply Finset.disjoint_left.mpr
  intro x hx hy
  let e := ears D hb i hi
  let f := ears D hb j hj
  have eq := directed_edge_unique D.normalizedCover e.front f.front _ (front_dart D e hx) (front_dart D f hy)
  have marksEq := congrArg (marks D) eq
  rw [front_marks,front_marks] at marksEq
  exact different ((local_order hb j i).2.2.2.2.2 marksEq)

include cap hm hb in
theorem bounds : (earStarts D.boundary).card≤2 ∧ (allOwnerFaces D.center).card≤2 := by
  let C := earStarts D.boundary
  let V := C.biUnion sides
  let T := Finset.univ \ V
  let F := pick D hb
  let G := Finset.univ.image F
  let x := fun i => W D.boundary i-scale D (F i)-12*θ D.boundary i
  have separate := disjoint_ears D hb
  have inj : Function.Injective F := by
    intro i j same
    apply distinguish hb i j (marks D (F i)) (signature D cap hm hb i)
    rw [same]; exact signature D cap hm hb j
  have gc : G.card=16 := by
    dsimp only [G]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact hb
  have rho := (D.rho_lt.trans_le cap).le
  have faceCount := Minimality.RawRows.count_faces D.boundary D.normalizedCover rho
  change Fintype.card D.Face+D.B+2=2*D.m at faceCount
  have rem : (Finset.univ\G).card=18 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ G),Finset.card_univ,gc]
    omega
  have other := Finset.sum_le_sum (s:=Finset.univ\G) (fun f _ => Minimality.RawRows.face_cost D.normalizedCover rho f)
  change (∑ f∈Finset.univ\G,scale D f)≤∑ _∈Finset.univ\G,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A at other
  rw [Finset.sum_const,nsmul_eq_mul,rem,Nat.cast_ofNat] at other
  have partition := Finset.sum_sdiff (f:=scale D) (Finset.subset_univ G)
  have image : (∑ f∈G,scale D f)=∑ i,scale D (F i) := Finset.sum_image (fun _ _ _ _ eq => inj eq)
  have area := Minimality.RawRows.shoelace D.boundary D.normalizedCover rho
  change (∑ i,W D.boundary i)=∑ f,scale D f at area
  have max : (∑ i,W D.boundary i)-(∑ i,scale D (F i))≤18*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    rw [image] at partition
    linarith only [other,area,partition]
  have off (i : Fin D.B) (h : i∈C) : finRotate D.B i∉C := by
    intro j
    have ne : i≠finRotate D.B i := by
      intro same
      apply D.boundary.neighbor_labels_ne (by change 2≤D.B; omega) i
      exact congrArg D.boundary.owner (by simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using same)
    have first : finRotate D.B i∈sides i := Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    have second : finRotate D.B i∈sides (finRotate D.B i) := Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp (separate h j ne) first second
  have single (i : Fin D.B) (h : i∈C) : -(548/100:ℝ)≤∑ j∈sides i,x j := by
    let e := ears D hb i h
    have p := Minimality.CapBack.paid_at D cap (Or.inr hb) e.front e.back i e.shape e.edge
    have distinct : i≠finRotate D.B i := by
      intro eq; exact off i h (eq ▸ h)
    rw [sides,Finset.sum_insert (by simpa using distinct : i∉({finRotate _ i}:Finset _)),Finset.sum_singleton]
    change W D.boundary i-scale D (F i)-12*θ D.boundary i+
      (W D.boundary (finRotate _ i)-scale D (F (finRotate _ i))-12*θ D.boundary (finRotate _ i))≥_
    have on : i∈earStarts D.boundary := h
    have no : finRotate D.B i∉earStarts D.boundary := off i h
    have a : F i=e.front := by simp only [F,pick,dite_eq_left on,e]
    have b : F (finRotate D.B i)=e.back := by
      have agree (j : Fin D.B) (hj : j∈earStarts D.boundary) (same : j=i) :
          (ears D hb j hj).back=e.back := by subst j; rfl
      simp only [F,pick,dite_eq_right no,Equiv.symm_apply_apply,dite_eq_left on]
      exact agree _ _ ((finRotate D.B).symm_apply_apply i)
    rw [a,b]; rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at p; linarith only [p]
  have paid := Finset.sum_le_sum (s:=C) (fun i hi => single i hi)
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.sum_biUnion separate] at paid
  have count : V.card=2*C.card := by
    have q : (∑ j∈V,(1:ℕ))=∑ k∈C,∑ j∈sides k,(1:ℕ) := Finset.sum_biUnion separate
    have size (j : Fin D.B) : (sides j).card=2 := (local_order hb j j).1
    simpa [size,Nat.mul_comm] using q
  have reg := Finset.sum_le_sum (s:=T) (f:=fun _ => -(3517/1000:ℝ)) (g:=x) (fun i hi => by
    have outside : ∀k∈C,i∉sides k := fun k hk chk => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_biUnion.mpr ⟨k,hk,chk⟩)
    have a : i∉earStarts D.boundary := fun h => outside i h (Finset.mem_insert_self _ _)
    have b : (finRotate D.B).symm i∉earStarts D.boundary := fun h =>
      outside _ h (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((finRotate D.B).apply_symm_apply i).symm))
    have p := Minimality.AnnulusTwelve.price_row D cap i
    norm_num only [Minimality.AnnulusTwelve.intercept,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at p
    dsimp only [x]
    simp only [F,pick,dite_eq_right a,dite_eq_right b]
    linarith only [p])
  rw [Finset.sum_const,nsmul_eq_mul] at reg
  have ts := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
  change T.card+V.card=(Finset.univ:Finset (Fin D.B)).card at ts
  rw [Finset.card_univ,Fintype.card_fin,hb,count] at ts
  have counts : (T.card:ℝ)+2*(C.card:ℝ)=16 := by exact_mod_cast ts
  have total := Finset.sum_sdiff (f:=x) (Finset.subset_univ V)
  change (∑ i∈T,x i)+(∑ i∈V,x i)=∑ i,x i at total
  have wind := Minimality.RawRows.angle_total D.boundary D.normalizedCover rho
  have all : (∑ i,x i)=(∑ i,W D.boundary i)-(∑ i,scale D (F i))-24*Real.pi := by
    simp only [x,Finset.sum_sub_distrib,←Finset.mul_sum,wind]; ring
  have small : C.card≤2 := by
    by_contra! many
    have bound : (3:ℝ)≤C.card := by exact_mod_cast (by omega : 3≤C.card)
    nlinarith only [counts,reg,paid,total,all,max,area_bounds.2,Real.pi_gt_d20,bound]
  refine ⟨small,?_⟩
  have covers : allOwnerFaces D.center⊆C.image F := by
    intro f hf
    obtain ⟨i,hi,eq⟩ := represented D cap hm hb f (Finset.mem_filter.mp hf).2
    refine Finset.mem_image.mpr ⟨i,hi,?_⟩
    simp only [F,pick,dite_eq_left hi,eq]
  exact (Finset.card_le_card covers).trans (Finset.card_image_le.trans small)

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps
