module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
public import DiskCovering.N28.Root.ComparisonRadius
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (cross vsmul)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation
open Geometry.Radial.BoundaryCenterWinding
noncomputable section

/-- Three consecutive directed rim edges cannot form a closed triangle on
these owner cycles. A face may contain two rim edges. -/
private theorem not_three_rim {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hB : C.count = 16 ∨ C.count = 17 ∨ C.count = 18) (a b d : Fin n) :
    ¬ ((a,b) ∈ outerEdges C ∧ (b,d) ∈ outerEdges C ∧ (d,a) ∈ outerEdges C) := by
  rintro ⟨h₁,h₂,h₃⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h₁
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h₃
  have e₁ : C.next i = j := C.owner_injective ((congrArg Prod.snd hi).trans (congrArg Prod.fst hj).symm)
  have e₂ : C.next j = k := C.owner_injective ((congrArg Prod.snd hj).trans (congrArg Prod.fst hk).symm)
  have e₃ : C.next k = i := C.owner_injective ((congrArg Prod.snd hk).trans (congrArg Prod.fst hi).symm)
  have e : C.next (C.next (C.next i)) = i := by rw [e₁,e₂,e₃]
  have h := congrArg Fin.val e
  change (((i.val+1)%C.count+1)%C.count+1)%C.count = i.val at h
  simp only [Nat.mod_add_mod] at h
  have hi := i.isLt
  have hcount : 3 < C.count := by omega
  by_cases hw : i.val + 1 + 1 + 1 < C.count
  · rw [Nat.mod_eq_of_lt hw] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

def scaled (r : ℝ) (p : Point) : Point := vsmul r⁻¹ p
def edgePrice (r : ℝ) (a b : Point) : ℝ :=
  cross (scaled r a) (scaled r b)/2 + tax (sqDist (scaled r a) (scaled r b))

def boundaryTax {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) (r : ℝ) (e : Fin n × Fin n) :=
  if e ∈ outerEdges C then tax (sqDist (scaled r (c e.1)) (scaled r (c e.2))) else 0

def paidEdge {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) (r : ℝ) (e : Fin n × Fin n) :=
  cross (scaled r (c e.1)) (scaled r (c e.2))/2 + boundaryTax C r e - boundaryTax C r e.swap

def paidFace {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) (r : ℝ) (f : VoronoiFace c) :=
  ∑ e ∈ directedEdges (positiveTriangle f),paidEdge C r e

private theorem cost_reverse {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hhalf : r<1/2) {e : Fin n × Fin n}
    (he : e ∈ allEdges Finset.univ (fun f : VoronoiFace c => directedEdges (positiveTriangle f))) :
    boundaryTax C r e.swap=0 := by
  apply ite_eq_right
  intro ho
  rw [← full_boundary_eq_outer C hn hhalf] at ho
  exact (Finset.mem_filter.mp ho).2 (by simpa using he)

theorem paidFace_le_of_count {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0<r) (hhalf : r<1/2) (hB : C.count=16 ∨ C.count=17 ∨ C.count=18)
    (f : VoronoiFace c) : paidFace C r f ≤ A := by
  classical
  let p (i : Fin n) := scaled r (c i)
  let E (f : VoronoiFace c) := directedEdges (positiveTriangle f)
  let cost (e : Fin n × Fin n) := if e ∈ outerEdges C then tax (sqDist (p e.1) (p e.2)) else 0
  let v (e : Fin n × Fin n) := cross (p e.1) (p e.2)/2 + cost e - cost e.swap
  have hno {e : Fin n × Fin n} (he : e ∈ allEdges Finset.univ E) : cost e.swap = 0 :=
    cost_reverse C hn hhalf he
  let t := positiveTriangle f
  have ht := positiveTriangle_valid hn f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  have rod (i : Fin n) (hi : i ∈ t.vertices) : sqDist (scaled r f.witness) (p i) ≤ 1 := by
    have hf := cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear i
      (by rw [← positiveTriangle_vertices f]; exact hi))
    calc
      _ = r⁻¹^2 * sqDist f.witness (c i) := sqDist_scale _ _ _
      _ ≤ r⁻¹^2 * r^2 := mul_le_mul_of_nonneg_left hf (sq_nonneg _)
      _ = 1 := by field_simp [hr.ne']
  have hpay := pays_rim
    (rod t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (rod t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (rod t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    _ _ _ (not_three_rim C hB t.a t.b t.c)
  have hz (e) (he : e ∈ E f) : cost e.swap = 0 := hno
    (Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,he⟩)
  have ha' := hz (t.a,t.b) (by simp [E,t,directedEdges])
  have hb' := hz (t.b,t.c) (by simp [E,t,directedEdges])
  have hc' := hz (t.c,t.a) (by simp [E,t,directedEdges])
  change (∑ e ∈ directedEdges t,v e) ≤ _
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton] 
  simp only [v,ha',hb',hc',sub_zero]
  dsimp only [faceArea] at hpay
  dsimp only [cost,Prod.fst,Prod.snd]
  linarith only [hpay]

theorem paidFace_le {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0<r) (hhalf : r<1/2) (hB : C.count=16 ∨ C.count=17)
    (f : VoronoiFace c) : paidFace C r f≤A :=
  paidFace_le_of_count C hn hr hhalf (hB.imp_right Or.inl) f

theorem sum_paid {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hhalf : r<1/2) :
    (∑ f : VoronoiFace c,paidFace C r f) = ∑ i,edgePrice r (c (C.owner i)) (c (C.owner (C.next i))) := by
  classical
  let p (i : Fin n) := scaled r (c i)
  let E (f : VoronoiFace c) := directedEdges (positiveTriangle f)
  let cost (e : Fin n × Fin n) := if e ∈ outerEdges C then tax (sqDist (p e.1) (p e.2)) else 0
  let v (e : Fin n × Fin n) := cross (p e.1) (p e.2)/2 + cost e - cost e.swap
  have hno {e : Fin n × Fin n} (he : e ∈ allEdges Finset.univ E) : cost e.swap = 0 :=
    cost_reverse C hn hhalf he
  have hsum := sum_faces_eq_boundary (Finset.univ : Finset (VoronoiFace c))
    E v (fun f _ g _ e hf hg => directed_edge_unique hn f g e hf hg)
    (fun e _ => by dsimp only [v,Prod.swap_swap,cross,Prod.swap]; ring)
  change _ = ∑ e ∈ boundaryEdges Finset.univ (fun f => directedEdges (positiveTriangle f)), v e at hsum
  rw [full_boundary_eq_outer C hn hhalf, outerEdges, Finset.sum_image] at hsum
  · have hcst (i : Fin C.count) : v (C.owner i,C.owner (C.next i)) =
        edgePrice r (c (C.owner i)) (c (C.owner (C.next i))) := by
      let e := (C.owner i,C.owner (C.next i))
      have ho : e ∈ outerEdges C := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have he : e ∈ allEdges Finset.univ E := by
        rw [← full_boundary_eq_outer C hn hhalf] at ho
        exact (Finset.mem_filter.mp ho).1
      change cross (p e.1) (p e.2)/2 + cost e - cost e.swap = _
      rw [hno he,sub_zero]
      simp only [cost,ite_eq_left ho]
      rfl
    simp_rw [hcst] at hsum
    exact hsum
  · intro i _ j _ hij
    exact C.owner_injective (congrArg Prod.fst hij)

theorem budget {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (hhalf : r < 1/2) (h17 : C.count = 17) :
    (∑ i, edgePrice r (c (C.owner i)) (c (C.owner (C.next i)))) ≤
      ((voronoiFaces c).card : ℝ)*A := by
  rw [← sum_paid C hn hhalf]
  calc
    _ ≤ ∑ _f : VoronoiFace c,A := Finset.sum_le_sum (fun f _ => paidFace_le C hn hr hhalf (Or.inr h17) f)
    _ = _ := by simp

def delta {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) (i : Fin C.count) : ℝ :=
  2*Real.pi*Classification.OwnerJensen.edgeTurn C i

/-- Once the full-domain local support has been derived for the realized
adjacent centers, the face accounting rules out every 17-owner cover with
at most 27 labels. This interface states the remaining analytic premise. -/
theorem exclude_of_edge_support {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) (hn27 : n ≤ 27) (h17 : C.count = 17)
    (hsupport : ∀ i, (389/50:ℝ)*delta C i-1/5 ≤
      edgePrice upperRadius (c (C.owner i)) (c (C.owner (C.next i)))) : False := by
  have hr : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hf := face_count C hn hh
  have hf35 : (voronoiFaces c).card ≤ 35 := by omega
  have h35 : ((voronoiFaces c).card : ℝ) ≤ 35 := by exact_mod_cast hf35
  have hs := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsupport i)).trans
    (budget C hn hr hh h17)
  have hw : ∑ i, Classification.OwnerJensen.edgeTurn C i = 1 := boundary_centers_turn_one C hn hh
  have hd : ∑ i, delta C i = 2*Real.pi := by simp only [delta,← Finset.mul_sum,hw,mul_one]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hd,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,h17] at hs
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbudget := hs.trans (mul_le_mul_of_nonneg_right h35 hA)
  have h3 : Real.sqrt 3 < 173206/100000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp [A] at hbudget
  norm_num at hbudget
  linarith only [hbudget,h3,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
