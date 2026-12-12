module

public import DiskCovering.N30.Lower.Classification.ShortCapsFilling

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def compareWeight (a b : ℕ) : ℝ := if a<b then 1 else if b<a then -1 else 0

theorem compare_antisymm (a b : ℕ) : compareWeight a b+compareWeight b a=0 := by
  unfold compareWeight
  split_ifs <;> norm_num
  omega

private theorem compare_triangle (a b c : ℕ) :
    compareWeight a b+compareWeight b c+compareWeight c a ≤ 1 := by
  unfold compareWeight
  split_ifs <;> norm_num <;> omega

theorem face_compare (f : D.Face) (rank : Fin D.m → ℕ) :
    (∑ e∈directedEdges (positiveTriangle f),compareWeight (rank e.1) (rank e.2)) ≤ 1 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  change (∑ e∈directedEdges t,compareWeight (rank e.1) (rank e.2)) ≤ 1
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  linarith only [compare_triangle (rank t.a) (rank t.b) (rank t.c)]

/-- Rank a short arc in its original direction. Every site outside its owners may be assigned
the last rank, including the actual middle of the separator. -/
theorem exists_ranks {i : Fin D.B} {k : ℕ} (hk : k<D.B) (P : Bridge D i (path D i k)) :
    ∃ rank : Fin D.m → ℕ, (∀ t ≤ k, rank (D.boundary.owner (path D i t))=t) ∧
      rank P.middle = k+1 := by
  let site := fun t : ℕ => D.boundary.owner (path D i t)
  let rank := fun u : Fin D.m => if h : ∃ j : Fin (k+1),site j.val=u then (Classical.choose h).val else k+1
  have hinj {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (h : site a = site b) : a=b :=
    path_injOn D i (show k+1 ≤ D.B by omega) (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega)) (D.boundary.owner_injective h)
  have hsite {a : ℕ} (ha : a ≤ k) : rank (site a) = a := by
    have h : ∃ j : Fin (k+1), site j.val=site a := ⟨⟨a,by omega⟩,rfl⟩
    dsimp only [rank]
    rw [dite_eq_left h]
    exact hinj (by have := (Classical.choose h).isLt; omega) ha (Classical.choose_spec h)
  have hmid : rank P.middle = k+1 := by
    dsimp only [rank]
    apply dite_eq_right
    rintro ⟨j,hj⟩
    have h := (Finset.mem_sdiff.mp P.inside).2
    exact h (hj ▸ D.boundary.owner_boundary (path D i j.val))
  exact ⟨rank,fun _ h => hsite h,hmid⟩

theorem rank_integral {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k < D.B)
    (P : Bridge D i (path D i k)) (rank : Fin D.m → ℕ)
    (hsite : ∀ {t}, t ≤ k → rank (D.boundary.owner (path D i t))=t)
    (hmid : rank P.middle = k+1) :
    (∑ f∈capFaces D P,∑ e∈directedEdges (positiveTriangle f),
      compareWeight (rank e.1) (rank e.2)) = (k:ℝ) := by
  let site := fun t : ℕ => D.boundary.owner (path D i t)
  let v := fun e : Fin D.m × Fin D.m => compareWeight (rank e.1) (rank e.2)
  have hsum : (∑ t∈steps D i k,v (outerPair D t))=(k:ℝ) := by
    rw [steps,Finset.sum_image (path_injOn D i hk.le)]
    calc
      _ = ∑ _t∈Finset.range k,(1:ℝ) := by
        apply Finset.sum_congr rfl
        intro t htt
        have ht := Finset.mem_range.mp htt
        change compareWeight (rank (site t)) (rank (D.boundary.owner (D.boundary.next (path D i t)))) = 1
        rw [←path_step]
        change compareWeight (rank (site t)) (rank (site (t+1)))=1
        rw [hsite ht.le,hsite (show t+1 ≤ k by omega)]
        simp [compareWeight]
      _ = _ := by simp
  have hlo : rank (D.boundary.owner i)=0 := hsite (Nat.zero_le k)
  have hhi : rank (D.boundary.owner (path D i k))=k := hsite le_rfl
  have hl : v (D.boundary.owner i,P.middle)=1 := by simp [v,compareWeight,hlo,hmid]
  have hr : v (P.middle,D.boundary.owner (path D i k))= -1 := by simp [v,compareWeight,hhi,hmid]
  have hs := cap_integral D hk₀ hk P v (fun a b=>compare_antisymm _ _)
  rw [hsum,hl,hr] at hs
  linarith only [hs]

theorem rank_budget {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k < D.B)
    (P : Bridge D i (path D i k)) (rank : Fin D.m → ℕ)
    (hsite : ∀ {t}, t ≤ k → rank (D.boundary.owner (path D i t))=t)
    (hmid : rank P.middle=k+1) (T : Finset D.Face) (hT : T ⊆ capFaces D P)
    (hzero : ∀ f∈T, (∑ e∈directedEdges (positiveTriangle f),compareWeight (rank e.1) (rank e.2))=0) :
    k+T.card ≤ (capFaces D P).card := by
  let w := fun f : D.Face => ∑ e∈directedEdges (positiveTriangle f),compareWeight (rank e.1) (rank e.2)
  have hz : (∑ f∈T,w f) = 0 := Finset.sum_eq_zero hzero
  have hh := Finset.sum_sdiff hT (f:=w)
  have hbound := Finset.sum_le_sum (s:=capFaces D P \ T) (fun f _=>face_compare D f rank)
  have hint := rank_integral D hk₀ hk P rank hsite hmid
  change (∑ f∈capFaces D P,w f)=(k:ℝ) at hint
  rw [hz,add_zero,hint] at hh
  change (∑ f∈capFaces D P \ T,w f) ≤ _ at hbound
  simp only [hh,Finset.sum_const,nsmul_eq_mul,mul_one] at hbound
  have hnat : k ≤ (capFaces D P \ T).card := by exact_mod_cast hbound
  have hc := Finset.card_sdiff_add_card_eq_card hT
  omega

theorem span_le_cap_faces {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k < D.B)
    (P : Bridge D i (path D i k)) : k ≤ (capFaces D P).card := by
  obtain ⟨h,ha,hb⟩ := exists_ranks D hk P
  simpa using rank_budget D hk₀ hk P h (fun {t} => ha t) hb ∅ (Finset.empty_subset _)
    (by simp)

/-- Uniform true-outer-edge span restriction on 16--18 owner diagrams. This statement
does not require a supplied list of cap faces, cap point count or block-tree type. -/
theorem actual_span_bounds {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk : k ≤ 11) (hB : 16 ≤ D.B ∧ D.B ≤ 18) (hN : D.m ≤ 30)
    (P : Bridge D i (path D i k)) (hU : D.rho < upperRadius) :
    k ≤ 4 ∧ (D.B=16 → k ≤ 3) ∧ (D.B=17 → D.m≤29 → k ≤ 3) := by
  by_cases hz : k=0
  · omega
  have hpos : 0<k := by omega
  have hproper : k<D.B := by omega
  have hlong := twelve_edges D ht hU P
  have hcap := span_le_cap_faces D hpos hproper P
  have hf := (diagram_faces D).2
  have hcard : (outsideFaces D P).card + (capFaces D P).card = D.faces.card := by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have h12 (h : l=12) : 38 < (outsideFaces D P).card := by
    have hh := outside_faces_count D ht hpos hproper hk P hU 0 (by simpa using h)
    norm_num [Price.single] at hh
    exact_mod_cast hh
  have h13 (h : l=13) : 35 < (outsideFaces D P).card := by
    have hh := outside_faces_count D ht hpos hproper hk P hU 1 (by simpa using h)
    norm_num [Price.single] at hh
    exact_mod_cast hh
  by_cases he : l=12
  · have := h12 he
    omega
  by_cases he' : l=13
  · have := h13 he'
    omega
  omega

end
end DiskCovering.N30.Lower.Classification.ShortCaps
