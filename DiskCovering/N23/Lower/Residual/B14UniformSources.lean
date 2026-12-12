module

public import DiskCovering.N23.Lower.Residual.B14CentralCatalogue
public import DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
meta import DiskCovering.N23.Lower.Residual.B14CentralCatalogue
meta import DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-! The thirty original full uniform-annulus source rows.  This light
module checks only literal face incidence.  Their matrix certificates are
imported later, through `Directory.all_sources_certified`.  In particular,
the source format check is never used as a geometric exclusion theorem. -/
namespace DiskCovering.N23.Lower.Residual.B14UniformSources
open DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
open scoped Classical

def uniformFan : Fan := fun _ => 2

def centralVertices (t : Finset (Fin 9)) : Finset ℕ := t.image (fun v => 14+v.val)

def matchCheck (q : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Diagram) (s : Source) : Bool :=
  decide (s.section=1 ∧ s.boundary=14 ∧ s.centers=23 ∧
    s.fans=[2,2,2,2,2,2,2]) &&
  s.faces.all (fun t => decide (t.1<23 ∧ t.2.1<23 ∧ t.2.2<23) &&
    ((roles uniformFan).any (fun r => decide (vertices t=vertices (r.face uniformFan))) ||
      decide (∃ u∈q,vertices t=centralVertices u)))

structure Matching (q : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Diagram) (s : Source) : Prop where
  boundary : s.boundary=14
  centers : s.centers=23
  face : ∀ t∈s.faces, t.1<23 ∧ t.2.1<23 ∧ t.2.2<23 ∧
    ((∃ r∈roles uniformFan, vertices t=vertices (r.face uniformFan)) ∨
      ∃ u∈q,vertices t=centralVertices u)

theorem matchCheck_sound {q : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Diagram} {s : Source}
    (h : matchCheck q s=true) : Matching q s := by
  rw [matchCheck,Bool.and_eq_true_iff] at h
  obtain ⟨_,hb,hc,_⟩:=of_decide_eq_true h.1
  refine ⟨hb,hc,?_⟩
  intro t ht
  have hf:=List.all_eq_true.mp h.2 t ht
  rw [Bool.and_eq_true_iff] at hf
  obtain ⟨ha,hb,hc⟩:=of_decide_eq_true hf.1
  refine ⟨ha,hb,hc,?_⟩
  rcases Bool.or_eq_true_iff.mp hf.2 with hr | hu
  · obtain ⟨r,hr,he⟩:=List.any_eq_true.mp hr
    exact Or.inl ⟨r,hr,of_decide_eq_true he⟩
  · exact Or.inr (of_decide_eq_true hu)

def sourceCheck : Bool :=
  DiskCovering.N23.Lower.Residual.B14CentralCatalogue.representatives.checkAll fun q => DiskCovering.N23.Lower.Residual.Directory.sources.any (matchCheck q)

theorem source_checked : sourceCheck=true := by native_decide

theorem matched (q : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Diagram)
    (hq : q∈DiskCovering.N23.Lower.Residual.B14CentralCatalogue.representatives) :
    ∃ s∈DiskCovering.N23.Lower.Residual.Directory.sources,Matching q s := by
  have checked := source_checked
  unfold sourceCheck at checked
  have h := (Finset.checkAll_eq_true _ _).mp checked q hq
  obtain ⟨s,hs,hmatch⟩:=List.any_eq_true.mp h
  exact ⟨s,hs,matchCheck_sound hmatch⟩

/-- The source-to-actual label map.  The harmless value beyond 22 is
never consumed: `Matching.face` supplies the original bound for every
source face, and source centers themselves have type `Fin 23`. -/
def label (a : Symmetry) (swap : Bool) (v : ℕ) : ℕ :=
  if v<14 then a.label uniformFan v
  else 14+(DiskCovering.N23.Lower.Residual.B14CentralCatalogue.label a.shift a.reversed swap
    ⟨(v-14)%9,Nat.mod_lt _ (by decide)⟩).val

theorem label_outer (a : Symmetry) (swap : Bool) {v : ℕ} (hv : v<14) :
    label a swap v=a.label uniformFan v := by simp only [label,ite_eq_left hv]

theorem label_central (a : Symmetry) (swap : Bool) (v : Fin 9) :
    label a swap (14+v.val)=14+(DiskCovering.N23.Lower.Residual.B14CentralCatalogue.label a.shift a.reversed swap v).val := by
  simp only [label,ite_eq_right (show ¬14+v.val<14 by omega),Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt v.isLt]

theorem role_bound : ∀ r∈roles uniformFan,∀ v∈vertices (r.face uniformFan),v<21 := by
  native_decide

theorem role_transport_checked : ∀ shift : Fin 7,∀ rev swap : Bool,
    ∀ r∈roles uniformFan,∃ r'∈roles uniformFan,
      (vertices (r.face uniformFan)).image (label ⟨shift,rev⟩ swap)=
        vertices (r'.face uniformFan) := by native_decide

theorem role_transport (a : Symmetry) (swap : Bool) {r : Role}
    (hr : r∈roles uniformFan) :
    ∃ r'∈roles uniformFan,
      (vertices (r.face uniformFan)).image (label a swap)=vertices (r'.face uniformFan) :=
  role_transport_checked a.shift a.reversed swap r hr

theorem bad_central_face_rejected :
    matchCheck ∅ ⟨1,0,14,23,[2,2,2,2,2,2,2],0,[(0,7,8)]⟩=false := by native_decide

end DiskCovering.N23.Lower.Residual.B14UniformSources
