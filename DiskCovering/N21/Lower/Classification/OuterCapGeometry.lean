module

public import DiskCovering.N21.Lower.Classification.OuterCapFilling
public import DiskCovering.N21.Lower.Classification.OuterScalar
public import DiskCovering.N21.Lower.Classification.AnchorTransport
public import DiskCovering.N21.Lower.Classification.PhysicalRodTransport
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
Four physical rods bound the whole responsibility block of a short BB
chord.  The block includes both endpoint owners.  It is measured with the
original responsibility arcs, including the unique cyclic seam.

For B=13 its cardinality is at most three; for B=14 at most four.  The
filling theorem in `OuterCapFilling` consequently applies to these actual
chords, with every intermediate original owner retained.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace OuterCapGeometry

/-- The inclusive forward interval on the original cyclic owner list. -/
def block {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k=>if i.val≤j.val then i.val≤k.val ∧ k.val≤j.val
    else i.val≤k.val ∨ k.val≤j.val)

theorem mem_block {n : ℕ} (i j k : Fin n) :
    k∈block i j ↔ if i.val≤j.val then i.val≤k.val ∧ k.val≤j.val
      else i.val≤k.val ∨ k.val≤j.val := by simp [block]

theorem left_mem {n : ℕ} (i j : Fin n) : i∈block i j := by
  rw [mem_block]
  split_ifs <;> omega

theorem right_mem {n : ℕ} (i j : Fin n) : j∈block i j := by
  rw [mem_block]
  split_ifs <;> omega

theorem block_union_reverse {n : ℕ} (i j : Fin n) (hij : i≠j) :
    block i j∪block j i=Finset.univ := by
  have hval : i.val≠j.val := fun h=>hij (Fin.ext h)
  ext k
  simp only [Finset.mem_union,Finset.mem_univ,iff_true,mem_block]
  split_ifs <;> omega

theorem block_inter_reverse {n : ℕ} (i j : Fin n) (hij : i≠j) :
    block i j∩block j i={i,j} := by
  have hval : i.val≠j.val := fun h=>hij (Fin.ext h)
  ext k
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,mem_block]
  have hki : k=i ↔ k.val=i.val := ⟨congrArg Fin.val,Fin.ext⟩
  have hkj : k=j ↔ k.val=j.val := ⟨congrArg Fin.val,Fin.ext⟩
  rw [hki,hkj]
  split_ifs <;> omega

theorem block_card_pair {n : ℕ} (i j : Fin n) (hij : i≠j) :
    (block i j).card+(block j i).card=n+2 := by
  have hc := Finset.card_union_add_card_inter (block i j) (block j i)
  rw [block_union_reverse i j hij,block_inter_reverse i j hij] at hc
  have hp : ({i,j} : Finset (Fin n)).card=2 := by simp [hij]
  rw [hp,Finset.card_univ,Fintype.card_fin] at hc
  omega

theorem choose_short_block {n : ℕ} (hn : n≤14) (i j : Fin n) (hij : i≠j) :
    (block i j).card≤8 ∨ (block j i).card≤8 := by
  have h := block_card_pair i j hij
  omega

/-- Telescoping holds through the original seam; the extra term is the
one full turn of that very boundary cycle. -/
theorem block_telescope {n : ℕ} (t : Fin (n+1)→ℝ) (i j : Fin n) :
    (∑ k ∈ block i j, (t k.succ - t k.castSucc))=
      t j.succ-t i.castSucc+
        (if i.val≤j.val then 0 else t (Fin.last n)-t 0) := by
  have hi := DiskCovering.N21.Lower.Classification.AnchorTransport.prefix_telescope t i.castSucc
  have hj := DiskCovering.N21.Lower.Classification.AnchorTransport.prefix_telescope t j.succ
  have hn := DiskCovering.N21.Lower.Classification.AnchorTransport.prefix_telescope t (Fin.last n)
  have hn' : (∑ k : Fin n, (t k.succ - t k.castSucc))=t (Fin.last n)-t 0 := by
    simpa only [Fin.val_last,Fin.is_lt,ite_true] using hn
  simp only [block,Finset.sum_filter]
  by_cases hij : i.val≤j.val
  · simp only [hij,ite_true,add_zero]
    have he (k : Fin n) :
        (if i.val≤k.val ∧ k.val≤j.val then t k.succ-t k.castSucc else 0)=
          (if k.val<(j.succ).val then t k.succ-t k.castSucc else 0)-
          (if k.val<(i.castSucc).val then t k.succ-t k.castSucc else 0) := by
      simp only [Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib,hj,hi]
    ring
  · simp only [hij,ite_false]
    have he (k : Fin n) :
        (if i.val≤k.val ∨ k.val≤j.val then t k.succ-t k.castSucc else 0)=
          (if k.val<(j.succ).val then t k.succ-t k.castSucc else 0)-
          (if k.val<(i.castSucc).val then t k.succ-t k.castSucc else 0)+
          (t k.succ-t k.castSucc) := by
      simp only [Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hj,hi,hn']
    ring

theorem four_rod_chord {rho : ℝ} {p a w b q : Point}
    (hp : sqDist p a≤rho^2) (ha : sqDist w a≤rho^2)
    (hb : sqDist w b≤rho^2) (hq : sqDist q b≤rho^2) :
    sqDist p q≤16*rho^2 := by
  have hpw := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hp ha
  have hqw := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hq hb
  have hpw' : sqDist p w≤(2*rho)^2 := by nlinarith
  have hqw' : sqDist q w≤(2*rho)^2 := by nlinarith
  have hpq := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpw' hqw'
  nlinarith

/-- A short chord has a short arc on one side.  The full original turn is
retained, so this is an honest two-way alternative. -/
theorem chord_short_side {s rho c : ℝ} (hs : 0≤s ∧ s≤1)
    (hr : 0≤rho) (hc : 0<c ∧ c<1/2)
    (hstrict : 2*rho<Real.sin (Real.pi*c))
    (hchord : 4*Real.sin (Real.pi*s)^2≤16*rho^2) :
    s<c ∨ 1-s<c := by
  have small_side (t : ℝ) (ht : 0≤t ∧ t≤1/2)
      (heq : Real.sin (Real.pi*t)^2=Real.sin (Real.pi*s)^2) : t<c := by
    by_contra! hct
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2)≤Real.pi*c by nlinarith [Real.pi_pos])
      (show Real.pi*t≤Real.pi/2 by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left hct Real.pi_pos.le)
    have hpos : 0<Real.sin (Real.pi*t) := by linarith
    have hsq : Real.sin (Real.pi*t)^2≤4*rho^2 := by rw [heq]; nlinarith
    have hprod := mul_pos (show 0<Real.sin (Real.pi*t)-2*rho by linarith)
      (show 0<Real.sin (Real.pi*t)+2*rho by linarith)
    nlinarith
  by_cases hhalf : s≤1/2
  · exact Or.inl (small_side s ⟨hs.1,hhalf⟩ rfl)
  · apply Or.inr
    apply small_side (1-s) ⟨by linarith,by linarith⟩
    have harg : Real.pi*(1-s)=Real.pi-Real.pi*s := by ring
    rw [harg,Real.sin_pi_sub]

end OuterCapGeometry

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def outerBlock (i j : Fin D.B) : Finset (Fin D.B) := DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j
def outerLabels (i j : Fin D.B) : Finset (Fin D.m) :=
  (D.outerBlock i j).image D.boundary.owner
def outerArc (i j : Fin D.B) : ℝ := ∑ k∈D.outerBlock i j,(Energy.Analytic.RadialStrictVoronoiCover.arc D) k

theorem outerLabels_boundary (i j : Fin D.B) : D.outerLabels i j⊆D.boundaryOwners := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
  exact (D.owner_iff _).mpr ⟨k,rfl⟩

theorem outerLabels_card (i j : Fin D.B) :
    (D.outerLabels i j).card=(D.outerBlock i j).card :=
  Finset.card_image_of_injective _ D.owner_injective

theorem outerArc_bounds (i j : Fin D.B) : 0≤D.outerArc i j ∧ D.outerArc i j≤1 := by
  have hpos : 0≤D.outerArc i j := Finset.sum_nonneg (fun k _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) k).le)
  have hcomp : 0≤∑ k∈(Finset.univ\D.outerBlock i j),(Energy.Analytic.RadialStrictVoronoiCover.arc D) k :=
    Finset.sum_nonneg (fun k _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) k).le)
  have he : (∑ k ∈ (Finset.univ \ D.outerBlock i j), (Energy.Analytic.RadialStrictVoronoiCover.arc D) k) =
      (∑ k, (Energy.Analytic.RadialStrictVoronoiCover.arc D) k) - ∑ k ∈ D.outerBlock i j, (Energy.Analytic.RadialStrictVoronoiCover.arc D) k :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ (D.outerBlock i j))
  rw [(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] at he
  rw [he] at hcomp
  change 0 ≤ 1 - D.outerArc i j at hcomp
  exact ⟨hpos,by linarith⟩

theorem outerArc_card_bound (hR : R≤(upperRadius : ℝ)) (i j : Fin D.B) :
    D.outerArc i j≤((D.outerBlock i j).card : ℝ)*(boundaryArcCap : ℝ) := by
  calc
    _ ≤ ∑ _k∈D.outerBlock i j,(boundaryArcCap : ℝ) :=
      Finset.sum_le_sum (fun k _=>(D.arc_lt_cap hR k).le)
    _ = _ := by simp

theorem outerArc_telescope (i j : Fin D.B) :
    D.outerArc i j=D.boundary.turns j.succ-D.boundary.turns i.castSucc+
      (if i.val≤j.val then 0 else 1) := by
  unfold outerArc outerBlock Energy.Analytic.RadialStrictVoronoiCover.arc
  rw [DiskCovering.N21.Lower.Classification.OuterCapGeometry.block_telescope,D.boundary.period]
  congr 1
  split_ifs <;> simp

/-- The extreme pins of the whole inclusive owner block. -/
theorem outerArc_chord (i j : Fin D.B) :
    sqDist (D.anchor i) (D.anchor (D.boundary.next j))=
      4*Real.sin (Real.pi*D.outerArc i j)^2 := by
  have hr := D.boundary.switch_eq_next_start j
  change boundaryPoint (D.boundary.turns j.succ)=D.anchor (D.boundary.next j) at hr
  have hp : boundaryPoint (D.boundary.turns i.castSucc+D.outerArc i j)=
      boundaryPoint (D.boundary.turns j.succ) := by
    rw [D.outerArc_telescope]
    by_cases hij : i.val≤j.val
    · simp only [hij,ite_true]
      congr 1
      ring
    · simp only [hij,ite_false]
      have he : D.boundary.turns i.castSucc+
          (D.boundary.turns j.succ-D.boundary.turns i.castSucc+1)=
          D.boundary.turns j.succ+1 := by ring
      rw [he,boundaryPoint_period_one]
  rw [←hr,←hp]
  change sqDist (boundaryPoint _) (boundaryPoint _)=_
  rw [boundaryPoint_chord_sq]
  have he : Real.pi*(D.boundary.turns i.castSucc-
      (D.boundary.turns i.castSucc+D.outerArc i j)) = -(Real.pi*D.outerArc i j) := by ring
  rw [he,Real.sin_neg]
  ring

theorem actual_four_rod_bound (f : D.Face) {i j : Fin D.B}
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    4*Real.sin (Real.pi*D.outerArc i j)^2≤16*D.rho^2 := by
  rw [←D.outerArc_chord]
  exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.four_rod_chord (D.anchor_left_rod i)
    (D.witness_rods f hi) (D.witness_rods f hj) (D.anchor_right_rod j)

/-- The short original owner block is physically short and leaves at least
ten original owners outside it.  This is the four-rod cutoff used by both
B13 and B14, with the entire responsibility budget counted once. -/
theorem short_outer_block_bound (hR : R≤(upperRadius : ℝ))
    (f : D.Face) {i j : Fin D.B}
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val)
    (hshort : (D.outerBlock i j).card≤8) :
    D.outerArc i j<(B14Outer.Data.C4 : ℝ) ∧
      (D.outerBlock i j).card+10≤D.B := by
  let c : ℝ := B14Outer.Data.C4
  have hc : 0<c ∧ c<1/2 := by norm_num [c,B14Outer.Data.C4]
  have hρ : 2*D.rho<Real.sin (Real.pi*c) := by
    have hh := D.rho_lt.trans_le hR
    have hs := DiskCovering.N21.Lower.Classification.B14Outer.sin_four_gt
    change 2*(upperRadius : ℝ)<Real.sin (Real.pi*c) at hs
    linarith
  have hbound := D.outerArc_card_bound hR i j
  have hshortR : ((D.outerBlock i j).card : ℝ)≤8 := by exact_mod_cast hshort
  have hA : 0≤(boundaryArcCap : ℝ) := by norm_num [boundaryArcCap]
  have h8 := mul_le_mul_of_nonneg_right hshortR hA
  have hlong : c+8*(boundaryArcCap : ℝ)<1 := by
    norm_num [c,B14Outer.Data.C4,boundaryArcCap]
  have hsmall : D.outerArc i j<c := by
    rcases DiskCovering.N21.Lower.Classification.OuterCapGeometry.chord_short_side (D.outerArc_bounds i j)
      D.radius_nonneg hc hρ (D.actual_four_rod_bound f hi hj) with hs | hs
    · exact hs
    · linarith
  refine ⟨hsmall,?_⟩
  let T : Finset (Fin D.B) := Finset.univ\D.outerBlock i j
  have hTcard : T.card=D.B-(D.outerBlock i j).card := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hsub : (D.outerBlock i j).card≤D.B :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  by_contra hn
  have hT : T.card≤9 := by omega
  have hTsum : (∑ k∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) k)≤9*(boundaryArcCap : ℝ) := by
    calc
      _ ≤ ∑ _k∈T,(boundaryArcCap : ℝ) :=
        Finset.sum_le_sum (fun k _=>(D.arc_lt_cap hR k).le)
      _ = (T.card : ℝ)*(boundaryArcCap : ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hA
  have hsum : (∑ k∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) k)=1-D.outerArc i j := by
    change (∑ k∈(Finset.univ\D.outerBlock i j),(Energy.Analytic.RadialStrictVoronoiCover.arc D) k)=1-D.outerArc i j
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
    rfl
  have h9 : c+9*(boundaryArcCap : ℝ)<1 := by
    norm_num [c,B14Outer.Data.C4,boundaryArcCap]
  linarith

/-- Every real outer pair in a face has one of its two original intervals
bounded as above.  No preferred cut or orientation is assumed. -/
theorem actual_outer_pair_short (hR : R≤(upperRadius : ℝ)) (hB : D.B≤14)
    (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    (D.outerArc i j<(B14Outer.Data.C4 : ℝ) ∧ (D.outerBlock i j).card+10≤D.B) ∨
    (D.outerArc j i<(B14Outer.Data.C4 : ℝ) ∧ (D.outerBlock j i).card+10≤D.B) := by
  rcases DiskCovering.N21.Lower.Classification.OuterCapGeometry.choose_short_block hB i j hij with hs | hs
  · exact Or.inl (D.short_outer_block_bound hR f hi hj hs)
  · exact Or.inr (D.short_outer_block_bound hR f hj hi hs)

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
