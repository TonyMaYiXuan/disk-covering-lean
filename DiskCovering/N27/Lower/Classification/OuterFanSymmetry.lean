module

public import DiskCovering.N27.Lower.Classification.ActualOuterProduct
meta import DiskCovering.N27.Lower.Classification.ActualOuterProduct
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section


/-! The small symmetry needed when the ONE common owner frame reverses
an outer sector. The shell head stays fixed and the complete closed owner
arc is reversed. This finite gate also binds every transformed triangle's
three physical labels, rather than checking only a Catalan count. -/
namespace DiskCovering.N27.Lower.Classification.OuterFanSymmetry

open DiskCovering.N27.Lower.Classification.OuterFanGrammar DiskCovering.N27.Lower.Classification.OuterFanProduct
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def headReverse {n : ℕ} (i : Fin n) : Fin n := finRotate n i.rev

def flipTriangle {n : ℕ} (t : Triangle n) : Triangle n :=
  if t.1.val=0 then (t.1,headReverse t.2.2,headReverse t.2.1)
  else (headReverse t.2.2,headReverse t.2.1,headReverse t.1)

def flipFaces {n : ℕ} (F : Faces n) : Faces n := F.image flipTriangle

def symmetryCheck (n : ℕ) : Bool :=
  decide (∀ i : Fin n,
    headReverse (headReverse i)=i ∧
      (headReverse i).val=(if i.val=0 then 0 else n-i.val)) &&
  (catalog n).checkAll (fun F =>
    decide (flipFaces F ∈ catalog n) &&
    F.checkAll (fun t =>
      decide (vertices id (flipTriangle t) = (vertices id t).image headReverse)))

theorem symmetry_checked : symmetryCheck 3=true ∧ symmetryCheck 4=true ∧
    symmetryCheck 5=true ∧ symmetryCheck 6=true ∧ symmetryCheck 7=true := by native_decide

theorem checked {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) : symmetryCheck n=true := by
  have hn : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact symmetry_checked.1
  · exact symmetry_checked.2.1
  · exact symmetry_checked.2.2.1
  · exact symmetry_checked.2.2.2.1
  · exact symmetry_checked.2.2.2.2

theorem headReverse_involutive {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) (i : Fin n) :
    headReverse (headReverse i)=i :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (checked hn3 hn7)).1 i).1

theorem headReverse_val {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) (i : Fin n) :
    (headReverse i).val=(if i.val=0 then 0 else n-i.val) :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (checked hn3 hn7)).1 i).2

theorem flipped_mem_catalog {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (F : Faces n) (hF : F ∈ catalog n) : flipFaces F ∈ catalog n := by
  have h := (Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp (checked hn3 hn7)).2 F hF
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem flipped_vertices {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (F : Faces n) (hF : F ∈ catalog n) (t : Triangle n) (ht : t ∈ F) :
    vertices id (flipTriangle t) = (vertices id t).image headReverse := by
  have h := (Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp (checked hn3 hn7)).2 F hF
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp h).2 t ht)

theorem table_flip {α : Type*} [DecidableEq α] {n : ℕ}
    (hn3 : 3 ≤ n) (hn7 : n ≤ 7) (φ : Fin n → α)
    (F : Faces n) (hF : F ∈ catalog n) :
    table φ (flipFaces F) = table (φ ∘ headReverse) F := by
  unfold table flipFaces
  rw [Finset.image_image]
  apply Finset.image_congr
  intro t ht
  have h := congrArg (fun A : Finset (Fin n) => A.image φ)
    (flipped_vertices hn3 hn7 F hF t ht)
  simpa only [vertices,Finset.image_insert,Finset.image_singleton,
    Function.comp_apply,id_eq] using h

/-- A local label identity for one common frame is sufficient to
transport the complete Catalan sector, including its ORIGINAL physical
face set. The actual canonical-frame caller must prove hlabel; no
independent frame is selected by this theorem. -/
theorem transport_catalog {α β : Type*} [DecidableEq α] {n : ℕ}
    (hn3 : 3 ≤ n) (hn7 : n ≤ 7) (physical : β → α)
    (canonical : Fin n → β) (actual : Fin n → α) (reverse : Bool)
    (hlabel : ∀ i, physical (canonical i) =
      actual (if reverse then headReverse i else i))
    (F : Faces n) (hF : F ∈ catalog n) :
    ∃ G ∈ catalog n, table (physical ∘ canonical) G = table actual F := by
  cases reverse
  · refine ⟨F,hF,?_⟩
    have he : physical ∘ canonical = actual := by
      funext i
      simpa only [Function.comp_apply, Bool.false_eq_true, ite_false] using hlabel i
    rw [he]
  · refine ⟨flipFaces F,flipped_mem_catalog hn3 hn7 F hF,?_⟩
    rw [table_flip hn3 hn7 (physical ∘ canonical) F hF]
    have he : (physical ∘ canonical) ∘ headReverse = actual := by
      funext i
      have hi := hlabel (headReverse i)
      simpa only [Function.comp_apply,ite_true,headReverse_involutive hn3 hn7] using hi
    rw [he]







end DiskCovering.N27.Lower.Classification.OuterFanSymmetry
