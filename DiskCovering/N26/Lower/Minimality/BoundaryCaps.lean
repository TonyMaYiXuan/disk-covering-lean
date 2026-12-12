module

public import DiskCovering.N26.Lower.Minimality.TwentyFive
public import DiskCovering.N26.Lower.Minimality.RawRows
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
meta import DiskCovering.N26.Lower.Minimality.TwentyFive
meta import DiskCovering.N26.Lower.Minimality.RawRows
meta import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.BoundaryCaps26
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

private theorem row16 {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (i : Fin B.count) : -4+16*θ B i ≤ W B i := by
  have H := DiskCovering.N26.Lower.Minimality.RawRows.edge_price B h hρ i (price := 16) (L := -4) (b := 0) (by norm_num)
    (by norm_num) (fun hy hz => by simpa using (extended_raw_prices hy hz).1)
  simpa only [Rat.cast_neg,Rat.cast_ofNat,zero_mul,zero_div,sub_zero] using H

private theorem row18 {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (i : Fin B.count) : -4895/1000+18*θ B i ≤ W B i := by
  have H := DiskCovering.N26.Lower.Minimality.RawRows.edge_price B h hρ i (price := 18) (L := -4895/1000) (b := 0) (by norm_num)
    (by norm_num) (fun hy hz => by simpa using (extended_raw_prices hy hz).2)
  simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,zero_mul,zero_div,sub_zero] using H

private theorem owner_positive {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (i : Fin B.count) :
    0 < length (c (B.owner i)) := lt_of_lt_of_le (by norm_num [workingUpper]) (owner_bounds_at_cap B h hρ i).1

theorem short_segment {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hn : n≤26) (hb : B.count=14 ∨ B.count=15)
    (S : Finset (Fin B.count)) (hs : (∑ i∈S,θ B i)≤63/100) : S.card≤2 := by
  by_contra! large
  let T := Finset.univ \ S
  have single (i : Fin B.count) (hi : i∈S) : θ B i ≤ 63/100 :=
    (Finset.single_le_sum (fun j (_ : j∈S) => DiskCovering.N26.Lower.Minimality.RawRows.nonnegative_angle B h hρ j) hi).trans hs
  have small := Finset.sum_le_sum (s := S) (fun i hi => DiskCovering.N26.Lower.Minimality.RawRows.short_area B h hρ i (single i hi))
  have ordinary := Finset.sum_le_sum (s := T) (fun i _ => row16 B h hρ i)
  have ht := Finset.sum_sdiff (f := θ B) (Finset.subset_univ S)
  have hw := Finset.sum_sdiff (f := W B) (Finset.subset_univ S)
  change (∑ i∈T,θ B i)+(∑ i∈S,θ B i)=_ at ht
  change (∑ i∈T,W B i)+(∑ i∈S,W B i)=_ at hw
  rw [←Finset.mul_sum] at small
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at ordinary
  have total : (∑ i,θ B i)=2*Real.pi := DiskCovering.N26.Lower.Minimality.RawRows.angle_total B h hρ
  have U : (∑ i,W B i) ≤ (Fintype.card (VoronoiFace c):ℝ)*A := DiskCovering.N26.Lower.Minimality.RawRows.total_cost B h hρ
  have nt : T.card=B.count-S.card := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin]
  have F := DiskCovering.N26.Lower.Minimality.RawRows.count_faces B h hρ
  rcases hb with H|H
  · have a : (Fintype.card (VoronoiFace c):ℝ)≤36 := by exact_mod_cast (show Fintype.card (VoronoiFace c)≤36 by omega)
    have b : (T.card:ℝ)≤11 := by exact_mod_cast (show T.card≤11 by omega)
    nlinarith only [ht,hw,small,ordinary,total,U,hs,b,mul_le_mul_of_nonneg_right a area_bounds.1,area_bounds.2,Real.pi_gt_d20]
  · have a : (Fintype.card (VoronoiFace c):ℝ)≤35 := by exact_mod_cast (show Fintype.card (VoronoiFace c)≤35 by omega)
    have b : (T.card:ℝ)≤12 := by exact_mod_cast (show T.card≤12 by omega)
    nlinarith only [ht,hw,small,ordinary,total,U,hs,b,mul_le_mul_of_nonneg_right a area_bounds.1,area_bounds.2,Real.pi_gt_d20]

theorem adjacent_span {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hn : n≤26) (hb : B.count=14 ∨ B.count=15)
    (i j : Fin B.count) (adj : VoronoiAdjacent c (B.owner i) (B.owner j)) : inTwo i j := by
  let k := (j.val+B.count-i.val)%B.count
  have hk : k<B.count := Nat.mod_lt _ B.count_pos
  have eq : shift i k=j := by
    apply Fin.ext
    rw [shift,finRotate_iterate_val]
    dsimp only [k]
    rw [Nat.add_mod_mod,show i.val+(j.val+B.count-i.val)=B.count+j.val by have := i.isLt; omega]
    simp [Nat.mod_eq_of_lt j.isLt]
  obtain ⟨_,p,hp,hq⟩ := adj
  have d := edgeLength_le_of_common_disk workingUpper_pos.le (cell_distance_le (covers_mono_radius h.covering hρ) hp)
    (cell_distance_le (covers_mono_radius h.covering hρ) hq)
  have ds := mul_self_le_mul_self (length_nonneg _) d
  have e : (edgeLength (c (B.owner i)) (c (B.owner j)))^2 = sqDist (c (B.owner i)) (c (B.owner j)) := length_sq _
  apply two_steps_from_resources B (DiskCovering.N26.Lower.Minimality.RawRows.angle_total B h hρ) (DiskCovering.N26.Lower.Minimality.RawRows.nonnegative_angle B h hρ)
    (owner_positive B h hρ) (fun z => (DiskCovering.N26.Lower.Minimality.RawRows.radii B h hρ z).1) (short_segment B h hρ hn hb) i hk.le
  rw [eq]
  apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
  rw [←e,pow_two]
  exact ds.trans_eq (by ring)

/-- At B14 and B15 every true all-owner face is one original two-step ear. -/
theorem shape {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hn : n≤26) (hb : B.count=14 ∨ B.count=15)
    (f : VoronoiFace c) (all : ∀ v∈f.val,v∈unitBoundaryCells c) :
    ∃ i, f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))} := by
  apply owner_face_is_single_ear_of_span B (by rcases hb with hh|hh; exact Or.inl hh; exact Or.inr (Or.inl hh)) f all
  intro i j hi hj
  by_cases e : i=j
  · subst j
    dsimp only [inTwo]
    left
    rw [show i.val+B.count-i.val=B.count by omega,Nat.mod_self]
    decide
  · apply adjacent_span B h hρ hn hb i j
    exact ⟨B.owner_injective.ne e,f.witness,f.witness_mem h.no_three_collinear _ hi,
      f.witness_mem h.no_three_collinear _ hj⟩

theorem ear_row {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hb : B.count=14 ∨ B.count=15)
    (f : VoronoiFace c) (i : Fin B.count)
    (he : f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))})
    {t : ℝ} (ht : 495/100 ≤ t) :
    t*(θ B i+θ B (B.next i))-(t-495/100)*(624/1000) ≤
      W B i+W B (B.next i)-area f/workingUpper^2 := by
  let j := B.next i
  let k := B.next j
  let δ := θ B i+θ B j
  have h2 : 2 ≤ B.count := by omega
  have ids : shift i 2=k := by rw [show 2=1+1 by decide,shift_succ B,show 1=0+1 by decide,shift_succ B]; rfl
  have spans : (∑ a∈segment i 2,θ B a)=δ := by
    rw [segment_sum (θ B) i 2 h2,show 2=1+1 by decide,Finset.sum_range_succ,Finset.sum_range_one]
    rw [show shift i 1=j by rw [show 1=0+1 by decide,shift_succ B]; rfl]
    rfl
  have eq := normalized_chord_from_positive B (owner_positive B h hρ) i h2
  dsimp only at eq
  rw [ids,spans] at eq
  have hu (a) (ha : a∈f.val) := cell_distance_le (covers_mono_radius h.covering hρ) (f.witness_mem h.no_three_collinear a ha)
  have rods := edgeLength_le_of_common_disk workingUpper_pos.le
    (hu (B.owner i) (by rw [he]; simp)) (hu (B.owner k) (by rw [he]; simp [k,j]))
  have zz : (edgeLength (c (B.owner i)) (c (B.owner k)))^2 = sqDist (c (B.owner i)) (c (B.owner k)) :=
    length_sq _
  have dist : sqDist (c (B.owner i)) (c (B.owner k))/workingUpper^2 ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
    rw [←zz,pow_two]
    exact (mul_self_le_mul_self (length_nonneg _) rods).trans_eq (by ring)
  rw [eq] at dist
  have pos : 0 ≤ δ := add_nonneg (DiskCovering.N26.Lower.Minimality.RawRows.nonnegative_angle B h hρ i) (DiskCovering.N26.Lower.Minimality.RawRows.nonnegative_angle B h hρ j)
  have hδ : δ ≤ Real.pi := by
    have x := owner_range_at_cap B h hρ i
    have y := owner_range_at_cap B h hρ j
    dsimp only [δ,θ]
    linarith only [x.1.2,x.2,y.1.2,y.2]
  have short := chord_short_span_sharp (DiskCovering.N26.Lower.Minimality.RawRows.radii B h hρ i).1 (DiskCovering.N26.Lower.Minimality.RawRows.radii B h hρ k).1 ⟨pos,hδ⟩ dist
  have floor := short_sector (DiskCovering.N26.Lower.Minimality.RawRows.radii B h hρ i).1 (DiskCovering.N26.Lower.Minimality.RawRows.radii B h hρ k).1 ⟨pos,by linarith⟩
  have bpos := owner_positive B h hρ j
  have areaF := ear_area_at B h (hρ.trans_lt workingUpper_lt_half) (by rcases hb with H|H; exact Or.inl H; exact Or.inr (Or.inl H)) i f he
  have H : W B i+W B j-area f/workingUpper^2 = r B i*r B k*Real.sin δ/2 := by
    have c₀ := skip_cross (a := c (B.owner i)) (b := c (B.owner j)) (c := c (B.owner k)) bpos
    have c₁ : cross (c (B.owner k)) (c (B.owner i)) = -cross (c (B.owner i)) (c (B.owner k)) := by dsimp [cross]; ring
    change area f=(_+_+cross (c (B.owner k)) (c (B.owner i)))/2 at areaF
    rw [areaF,c₁,c₀]
    dsimp only [W,j,k,r,δ,θ]
    field_simp [workingUpper_pos.ne']
    ring
  change t*δ-(t-495/100)*(624/1000) ≤ W B i+W B j-area f/workingUpper^2
  rw [H]
  nlinarith only [floor,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr short)]

def allOwnerFaces {n : ℕ} (c : Fin n → Point) : Finset (VoronoiFace c) :=
  Finset.univ.filter (fun f => ∀ v∈f.val,v∈unitBoundaryCells c)

/-- Remove any selected genuine ear family. Each root and every missed
triangle is priced once even for ears meeting at one original boundary owner. -/
theorem ear_set_budget {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hn : n≤26) (hb : B.count=14 ∨ B.count=15)
    (E : Finset (VoronoiFace c)) (he : E⊆allOwnerFaces c) (t L : ℝ)
    (ht : 495/100≤t) (normal : ∀ i, L+t*θ B i≤W B i) :
    2*Real.pi*t + ((B.count-2*E.card:ℕ):ℝ)*L - (E.card:ℝ)*(t-495/100)*(624/1000) ≤
      ((Fintype.card (VoronoiFace c)-E.card:ℕ):ℝ)*A := by
  let a := fun f : VoronoiFace c => if hf : f∈E then
    (shape B h hρ hn hb f (Finset.mem_filter.mp (he hf)).2).choose else (⟨0,B.count_pos⟩ : Fin B.count)
  have af (f) (hf : f∈E) : f.val={B.owner (a f),B.owner (B.next (a f)),B.owner (B.next (B.next (a f)))} := by
    dsimp only [a]
    rw [dite_eq_left hf]
    exact (shape B h hρ hn hb f (Finset.mem_filter.mp (he hf)).2).choose_spec
  let P := fun f : VoronoiFace c => ({a f,B.next (a f)} : Finset (Fin B.count))
  let S := E.biUnion P
  let T := Finset.univ \ S
  let J := Finset.univ \ E
  let d := fun f : VoronoiFace c => area f/workingUpper^2
  have ne (f) : a f≠B.next (a f) := fun e => (B.neighbor_labels_ne (by omega) (a f)) (congrArg B.owner e)
  have edge (f) (hf : f∈E) (i) (hi : i∈P f) :
      (B.owner i,B.owner (B.next i))∈directedEdges (positiveTriangle f) := by
    change i∈({a f,B.next (a f)} : Finset _) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed B h (hρ.trans_lt workingUpper_lt_half) _ f <;> rw [af f hf] <;> simp
  have dis : (↑E : Set (VoronoiFace c)).PairwiseDisjoint P := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro i fi gi
    exact hfg (directed_edge_unique h f g _ (edge f hf i fi) (edge g hg i gi))
  have roots (v : Fin B.count → ℝ) : (∑ i∈S,v i) = ∑ f∈E,(v (a f)+v (B.next (a f))) := by
    dsimp only [S]
    rw [Finset.sum_biUnion dis]
    simp [P,ne]
  have Sc : S.card=2*E.card := by
    have r := roots (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at r
    exact_mod_cast (show (S.card:ℝ)=2*(E.card:ℝ) by linarith)
  have Tc : T.card=B.count-2*E.card := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,Sc]
  have Jc : J.card=Fintype.card (VoronoiFace c)-E.card := by
    dsimp only [J]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ]
  have charges := Finset.sum_le_sum (s := E) (fun f hf => ear_row B h hρ hb f (a f) (af f hf) ht)
  change (∑ f∈E,(t*(θ B (a f)+θ B (B.next (a f)))-(t-495/100)*(624/1000))) ≤
    ∑ f∈E,(W B (a f)+W B (B.next (a f))-d f) at charges
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    ←roots (θ B),←roots (W B)] at charges
  have ordinary := Finset.sum_le_sum (s := T) (fun i _ => normal i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Tc,←Finset.mul_sum] at ordinary
  have partition (v : Fin B.count → ℝ) : (∑ i∈T,v i)+(∑ i∈S,v i)=∑ i,v i :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have angles := partition (θ B)
  rw [show (∑ i,θ B i)=2*Real.pi from DiskCovering.N26.Lower.Minimality.RawRows.angle_total B h hρ] at angles
  have areas := partition (W B)
  rw [show (∑ i,W B i)=∑ f,d f from DiskCovering.N26.Lower.Minimality.RawRows.shoelace B h hρ] at areas
  have faces : (∑ f∈J,d f)+(∑ f∈E,d f)=∑ f,d f := Finset.sum_sdiff (Finset.subset_univ E)
  have upper := Finset.sum_le_sum (s := J) (fun f _ => (show d f≤A from DiskCovering.N26.Lower.Minimality.RawRows.face_cost h hρ f))
  rw [Finset.sum_const,nsmul_eq_mul,Jc] at upper
  nlinarith only [charges,ordinary,areas,faces,upper,congrArg (fun z : ℝ => t*z) angles]

/-- No original all-owner triangle survives at B14 on the full 26-site budget. -/
theorem fourteen_no_owner_face {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hn : n≤26) (hb : B.count=14) : allOwnerFaces c=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  have hh := ear_set_budget B h hρ hn (Or.inl hb) {f} (Finset.singleton_subset_iff.mpr hf) 16 (-4)
    (by norm_num) (row16 B h hρ)
  have count := DiskCovering.N26.Lower.Minimality.RawRows.count_faces B h hρ
  have F : ((Fintype.card (VoronoiFace c)-1 : ℕ):ℝ) ≤ 35 := by
    exact_mod_cast (show Fintype.card (VoronoiFace c)-1 ≤ 35 by omega)
  rw [hb,Finset.card_singleton] at hh
  norm_num only [Nat.reduceMul,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_right F area_bounds.1,area_bounds.2,Real.pi_gt_d20]

/-- B15 supports at most one original ear on the full 26-site budget. -/
theorem fifteen_at_most_one_owner_face {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hn : n≤26) (hb : B.count=15) :
    (allOwnerFaces c).card≤1 := by
  by_contra! large
  have pos : (allOwnerFaces c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨f,hf⟩ := pos
  have he : 0 < ((allOwnerFaces c).erase f).card := by rw [Finset.card_erase_of_mem hf]; omega
  obtain ⟨g,hg⟩ := Finset.card_pos.mp he
  obtain ⟨gf,hg'⟩ := Finset.mem_erase.mp hg
  have sub : ({f,g} : Finset _) ⊆ allOwnerFaces c := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hh := ear_set_budget B h hρ hn (Or.inr hb) {f,g} sub 18 (-4895/1000) (by norm_num) (row18 B h hρ)
  have count := DiskCovering.N26.Lower.Minimality.RawRows.count_faces B h hρ
  have F : ((Fintype.card (VoronoiFace c)-2 : ℕ):ℝ) ≤ 33 := by
    exact_mod_cast (show Fintype.card (VoronoiFace c)-2 ≤ 33 by omega)
  have ct : ({f,g} : Finset _).card=2 := by simp [gf.symm]
  rw [hb,ct] at hh
  norm_num only [Nat.reduceMul,Nat.reduceSub,Nat.cast_ofNat] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_right F area_bounds.1,area_bounds.2,Real.pi_gt_d20]

private theorem fourteen_offsets :
    ∀ i j : Fin 14, i≠j → inTwo i j →
      j=finRotate 14 i ∨ i=finRotate 14 j ∨
        j=finRotate 14 (finRotate 14 i) ∨ i=finRotate 14 (finRotate 14 j) := by
  native_decide

private theorem no_two_step {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R≤workingUpper) (hm : D.m≤26) (hb : D.B=14) (i : Fin D.B) :
    ¬VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next (D.boundary.next i)))
      (D.boundary.owner i) := by
  intro edge
  obtain ⟨f,_,_,shape,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces D.boundary D.normalizedCover D.rho_half
    D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) i edge
  have own (k : Fin D.B) : D.boundary.owner k∈unitBoundaryCells D.center :=
    (D.owner_iff _).2 ⟨k,rfl⟩
  have mem : f∈allOwnerFaces D.center := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro v hv
    rw [shape] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> exact own _
  rw [fourteen_no_owner_face D.boundary D.normalizedCover (D.rho_lt.trans_le hR).le hm hb] at mem
  exact Finset.notMem_empty _ mem

/-- At fourteen owners every actual Voronoi adjacency between original
boundary owners is an original consecutive pair. -/
theorem fourteen_no_owner_chord {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R≤workingUpper) (hm : D.m≤26) (hb : D.B=14)
    (i j : Fin D.B) (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    j=D.boundary.next i ∨ i=D.boundary.next j := by
  have ne : i ≠ j := fun e => edge.1 (congrArg D.boundary.owner e)
  have close := adjacent_span D.boundary D.normalizedCover (D.rho_lt.trans_le hR).le hm (Or.inl hb) i j edge
  have H {b : ℕ} (hb : b=14) (i j : Fin b) : i≠j → inTwo i j →
      j=finRotate b i ∨ i=finRotate b j ∨ j=finRotate b (finRotate b i) ∨ i=finRotate b (finRotate b j) := by
    subst b
    exact fourteen_offsets _ _
  have four := H hb i j ne close
  simp only [←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at four
  rcases four with hi|hj|hi|hj
  · exact Or.inl hi
  · exact Or.inr hj
  · subst j
    exact False.elim (no_two_step D hR hm hb i edge.symm)
  · subst i
    exact False.elim (no_two_step D hR hm hb j edge)

def earStarts {m : ℕ} {c : Fin m → Point} (B : BoundaryCycle c) : Finset (Fin B.count) :=
  Finset.univ.filter (fun i => VoronoiAdjacent c (B.owner (B.next (B.next i))) (B.owner i))

private theorem distinguish15 :
    ∀ i j : Fin 15, ({i,finRotate 15 i,finRotate 15 (finRotate 15 i)} : Finset (Fin 15)) =
      {j,finRotate 15 j,finRotate 15 (finRotate 15 j)} → i=j := by native_decide

/-- The unique possible B15 ear is identified by its true original start
index, independently of how any remaining central faces are encoded. -/
theorem fifteen_at_most_one_two_step_chord {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hR : R≤workingUpper) (hm : D.m≤26) (hb : D.B=15) :
    (earStarts D.boundary).card≤1 := by
  let B := D.boundary
  let S := earStarts B
  let V := fun i : Fin D.B => ({B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))} : Finset (Fin D.m))
  let faces := allOwnerFaces D.center
  have mem (i : Fin D.B) (hi : i∈S) : ∃ f∈faces, f.val=V i := by
    obtain ⟨f,_,_,shape,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces B D.normalizedCover D.rho_half
      D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) i (Finset.mem_filter.mp hi).2
    refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,shape⟩
    intro z hz
    rw [shape] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact (B.owner_range _).2 ⟨_,rfl⟩
  have inj : Function.Injective V := by
    intro i j eq
    let T := fun i : Fin D.B => ({i,B.next i,B.next (B.next i)} : Finset (Fin D.B))
    have im (k) : (T k).image B.owner = V k := by simp [T,V]
    have HI : (T i).image B.owner=(T j).image B.owner := by rw [im,im,eq]
    have TI : T i=T j := by
      ext u
      simpa only [Finset.mem_image,B.owner_injective.eq_iff,exists_eq_right] using
        (show B.owner u∈(T i).image B.owner ↔ B.owner u∈(T j).image B.owner by rw [HI])
    have H {b : ℕ} (hb : b=15) (i j : Fin b) :
        ({i,finRotate b i,finRotate b (finRotate b i)} : Finset _) =
          {j,finRotate b j,finRotate b (finRotate b j)} → i=j := by subst b; exact distinguish15 _ _
    apply H hb
    simpa only [T,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)] using TI
  have sub : S.image V ⊆ faces.image Subtype.val := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨f,hf,eq⟩ := mem i hi
    exact Finset.mem_image.mpr ⟨f,hf,eq⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ Subtype.val_injective] at card
  exact card.trans (fifteen_at_most_one_owner_face B D.normalizedCover (D.rho_lt.trans_le hR).le hm hb)

end
end DiskCovering.N26.Lower.Minimality.BoundaryCaps26
