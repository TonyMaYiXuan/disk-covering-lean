module

public import DiskCovering.N28.Lower.Minimality.EarCut16
public import DiskCovering.N28.Lower.Minimality.OwnerBudget16

@[expose] public section

/-! Remove the single original owner ear and pay the opposite original face
with the chord length. The remaining perimeter charges stay on their own
actual edges. -/
namespace DiskCovering.N28.Lower.Minimality.EarTrim16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N28.Lower.Minimality.FiveStarSettlement (edgeSquare faceArea scaled_cross scaled_square face_from_side)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax (A scaled delta)
open DiskCovering.N28.Lower.Minimality.EarCut16 (turn chordCost chordSquare)
open scoped BigOperators Classical

noncomputable section

variable {d : Fin 27 → Point} (C : BoundaryCycle d)

def edgeTax (tax : ℝ → ℝ) (e : Fin 27 × Fin 27) : ℝ :=
  if e∈outerEdges C then tax (edgeSquare d e.1 e.2) else 0

def paid (tax : ℝ → ℝ) (f : VoronoiFace d) : ℝ :=
  faceArea f + ∑ e∈directedEdges (positiveTriangle f),edgeTax C tax e

def edgeCost (tax : ℝ → ℝ) (i : Fin C.count) : ℝ :=
  cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i)))) / 2 +
    tax (edgeSquare d (C.owner i) (C.owner (C.next i)))

private theorem sum_paid (hn : NormalizedCover d upperRadius) (hr : upperRadius<1/2) (tax : ℝ→ℝ) :
    ∑ f : VoronoiFace d,paid C tax f = ∑ i,edgeCost C tax i := by
  have taxes := DiskCovering.N28.Lower.Minimality.OwnerBudget16.sum_outer_charge C hn hr (outerEdges C) (fun _ h => h)
    (fun e => tax (edgeSquare d e.1 e.2))
  rw [outerEdges,Finset.sum_image] at taxes
  swap
  · intro i _ j _ eq
    exact C.owner_injective (congrArg Prod.fst eq)
  have geometric : ∑ f : VoronoiFace d,faceArea f =
      ∑ i,cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i)))) / 2 := by
    simp only [faceArea,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,scaled_cross,←Finset.sum_div]
    rw [Classification.FaceBudget.owner_eq_faces C hn hr]
    ring
  simp only [paid,edgeCost,Finset.sum_add_distrib]
  rw [geometric]
  congr 1

private theorem back_charge (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    (i : Fin C.count) (ear back : VoronoiFace d) (hne : ear≠back)
    (ea : ear.val={C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))})
    (side : (C.owner i,C.owner (C.next (C.next i)))∈directedEdges (positiveTriangle back))
    (tax : ℝ→ℝ) : paid C tax back = faceArea back := by
  obtain ⟨_,_,h₀,h₂,_⟩ := directed_edge_owners hn _ side
  unfold paid
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro e he
  apply ite_eq_right
  intro ho
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ho
  rw [←hj] at he
  obtain ⟨_,_,ha,hb,_⟩ := directed_edge_owners hn _ he
  exact DiskCovering.N28.Lower.Minimality.OwnerChords16.back_no_outer h16 (DiskCovering.N28.Lower.Minimality.OwnerChords16.no_long hn h16) i ear back hne ea h₀ h₂ j ha hb

/-- A genuine cut ear gives a perimeter total with exactly its two boundary
edges removed. The opposite original face supplies the chord budget. -/
theorem trimmed_budget (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    (i : Fin C.count) (ear back : VoronoiFace d) (hne : ear≠back)
    (ea : ear.val={C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))})
    (side : (C.owner i,C.owner (C.next (C.next i)))∈directedEdges (positiveTriangle back))
    (tax : ℝ→ℝ) (hpay : ∀ f,paid C tax f ≤ A)
    (hback : faceArea back + chordSquare C i/2 ≤ 1549/500) :
    (∑ j∈(Finset.univ.erase i).erase (C.next i),edgeCost C tax j) +
      chordCost C i+chordSquare C i/2 ≤ 34*A+1549/500 := by
  have hr : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  let a := C.owner i
  let b := C.owner (C.next i)
  let c := C.owner (C.next (C.next i))
  have ha : a∈ear.val := by change C.owner i∈ear.val; rw [ea]; simp
  have hb : b∈ear.val := by change C.owner (C.next i)∈ear.val; rw [ea]; simp
  have hc : c∈ear.val := by change C.owner (C.next (C.next i))∈ear.val; rw [ea]; simp
  have d₀ : (a,b)∈directedEdges (positiveTriangle ear) := boundary_face_directed C hn hr i ear ha hb
  have d₁ : (b,c)∈directedEdges (positiveTriangle ear) := boundary_face_directed C hn hr (C.next i) ear hb hc
  have hca : c≠a := C.owner_injective.ne (C.next_next_ne_self (by omega) i)
  have hcb : c≠b := (C.neighbor_labels_ne (by omega) (C.next i)).symm
  have d₂ : (c,a)∈directedEdges (positiveTriangle ear) :=
    (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid hn ear) d₀
      (by rw [positiveTriangle_vertices]; exact hc) hca hcb).2
  have abs_d₂ : (c,a)∉outerEdges C := by
    intro ht
    have he : (a,c) ∈ allEdges Finset.univ (fun f : VoronoiFace d => directedEdges (positiveTriangle f)) :=
      Finset.mem_biUnion.mpr ⟨back,Finset.mem_univ _,side⟩
    rw [←full_boundary_eq_outer C hn hr] at ht
    exact (Finset.mem_filter.mp ht).2 he
  have pe : directedEdges (positiveTriangle ear) = {(a,b),(b,c),(c,a)} := by
    symm
    apply Finset.eq_of_subset_of_card_le (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro d₀ (And.intro d₁ d₂))
    let t := positiveTriangle ear
    have card : (directedEdges t).card ≤ 3 := by
      unfold directedEdges
      have hp := Finset.card_insert_le (t.b,t.c) ({(t.c,t.a)} : Finset (Fin 27×Fin 27))
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (by simpa using hp))
    have n₀ : (a,b)≠(b,c) := fun eq => C.neighbor_labels_ne (by omega) i (congrArg Prod.fst eq)
    have n₁ : (a,b)≠(c,a) := fun eq => hca (congrArg Prod.fst eq).symm
    have n₂ : (b,c)≠(c,a) := fun eq => hcb (congrArg Prod.fst eq).symm
    simpa [Finset.card_insert_of_notMem,n₀,n₁,n₂] using card
  have ear_area : faceArea ear =
      cross (scaled upperRadius (d a)) (scaled upperRadius (d b))/2 +
      cross (scaled upperRadius (d b)) (scaled upperRadius (d c))/2 - chordCost C i := by
    unfold faceArea Geometry.UnitDiskVoronoi.VoronoiStarArea.area
    rw [pe]
    have n₀ : (a,b)≠(b,c) := fun eq => C.neighbor_labels_ne (by omega) i (congrArg Prod.fst eq)
    have n₁ : (a,b)≠(c,a) := fun eq => hca (congrArg Prod.fst eq).symm
    have n₂ : (b,c)≠(c,a) := fun eq => hcb (congrArg Prod.fst eq).symm
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,n₀,n₁,n₂,or_self,
      not_false_eq_true,Finset.sum_singleton,scaled_cross,chordCost]
    change _ = _ + _ - cross (d a) (d c) / upperRadius^2 / 2
    dsimp [cross]
    ring
  have ear_paid : paid C tax ear = edgeCost C tax i+edgeCost C tax (C.next i)-chordCost C i := by
    have o₀ : (a,b)∈outerEdges C := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have o₁ : (b,c)∈outerEdges C := Finset.mem_image.mpr ⟨C.next i,Finset.mem_univ _,rfl⟩
    have n₀ : (a,b)≠(b,c) := fun eq => C.neighbor_labels_ne (by omega) i (congrArg Prod.fst eq)
    have n₁ : (a,b)≠(c,a) := fun eq => hca (congrArg Prod.fst eq).symm
    have n₂ : (b,c)≠(c,a) := fun eq => hcb (congrArg Prod.fst eq).symm
    unfold paid
    rw [pe,ear_area]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,n₀,n₁,n₂,or_self,
      not_false_eq_true,Finset.sum_singleton,edgeTax,ite_eq_left o₀,ite_eq_left o₁,ite_eq_right abs_d₂,add_zero]
    change _ =
      (cross (scaled upperRadius (d a)) (scaled upperRadius (d b))/2+tax (edgeSquare d a b)) +
      (cross (scaled upperRadius (d b)) (scaled upperRadius (d c))/2+tax (edgeSquare d b c)) - _
    ring
  let F : Finset (VoronoiFace d) := (Finset.univ.erase ear).erase back
  let O : Finset (Fin C.count) := (Finset.univ.erase i).erase (C.next i)
  have fi : (Finset.univ : Finset (VoronoiFace d)).card=36 := by
    have hf := face_count C hn hr
    have he : (voronoiFaces d).card=36 := by omega
    simpa only [Finset.card_univ,Fintype.card_coe] using he
  have fb : back ∈ Finset.univ.erase ear := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have fj : C.next i ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨C.next_ne_self (by omega) i,Finset.mem_univ _⟩
  have fcard : F.card=34 := by
    unfold F
    rw [Finset.card_erase_of_mem fb,Finset.card_erase_of_mem (Finset.mem_univ _),fi]
  have fsum : (∑ f∈F,paid C tax f)+paid C tax back+paid C tax ear=∑ f,paid C tax f := by
    unfold F
    rw [Finset.sum_erase_add _ _ fb,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have osum : (∑ j∈O,edgeCost C tax j)+edgeCost C tax (C.next i)+edgeCost C tax i=∑ j,edgeCost C tax j := by
    unfold O
    rw [Finset.sum_erase_add _ _ fj,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have bound : (∑ f∈F,paid C tax f)≤34*A := by
    simpa [fcard] using (Finset.sum_le_sum (s:=F) (fun f _ => hpay f))
  rw [sum_paid C hn hr, ← osum,ear_paid,back_charge C hn h16 i ear back hne ea side] at fsum
  change (∑ j∈O,edgeCost C tax j)+_+_≤_
  linarith only [fsum,bound,hback]

end
end DiskCovering.N28.Lower.Minimality.EarTrim16
