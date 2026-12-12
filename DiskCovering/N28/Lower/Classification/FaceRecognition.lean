module

public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Geometry.UnitDiskVoronoi.Faces

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.FaceRecognition
open Geometry.UnitDiskVoronoi
noncomputable section

/-- A permitted edge occurs in at least one triangle of the same labelled family. -/
def edge {n t : Nat} (table : Fin t → Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ k, a ∈ table k ∧ b ∈ table k
instance {n t : Nat} (table : Fin t → Finset (Fin n)) (a b : Fin n) :
    Decidable (edge table a b) := by unfold edge; infer_instance

def AllTriangles {n t : Nat} (table : Fin t → Finset (Fin n)) : Prop :=
  ∀ a b c : Fin n, a<b → b<c → edge table a b → edge table a c → edge table b c →
    ∃ k, table k={a,b,c}
instance {n t : Nat} (table : Fin t → Finset (Fin n)) : Decidable (AllTriangles table) := by
  unfold AllTriangles; infer_instance

/-- This is a statement solely about pairs in the original triangulation.
Boundary labeling is supplied separately by each actual responsibility cycle. -/
def EdgesMatch {n t : Nat} {d : Fin n → Point} (table : Fin t → Finset (Fin n))
    (labels : Equiv.Perm (Fin n)) : Prop :=
  ∀ (f : VoronoiFace d) (a b : Fin n), labels a ∈ f.val → labels b ∈ f.val →
    a ≠ b → edge table a b

private theorem mem_triangle {n t : Nat} (table : Fin t → Finset (Fin n))
    (ht : AllTriangles table) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : edge table a b) (eac : edge table a c) (ebc : edge table b c) :
    ∃ k, table k={a,b,c} := by
  have rev {i j : Fin n} : edge table i j → edge table j i := by
    rintro ⟨k,hi,hj⟩
    exact ⟨k,hj,hi⟩
  rcases lt_or_gt_of_ne hab with h₁ | h₁
  · rcases lt_or_gt_of_ne hbc with h₂ | h₂
    · exact ht a b c h₁ h₂ eab eac ebc
    · rcases lt_or_gt_of_ne hac with h₃ | h₃
      · obtain ⟨k,hk⟩ := ht a c b h₃ h₂ eac eab (rev ebc)
        exact ⟨k, hk.trans (by ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)⟩
      · obtain ⟨k,hk⟩ := ht c a b h₃ h₁ (rev eac) (rev ebc) eab
        exact ⟨k, hk.trans (by ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)⟩
  · rcases lt_or_gt_of_ne hac with h₂ | h₂
    · obtain ⟨k,hk⟩ := ht b a c h₁ h₂ (rev eab) ebc eac
      exact ⟨k, hk.trans (by ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)⟩
    · rcases lt_or_gt_of_ne hbc with h₃ | h₃
      · obtain ⟨k,hk⟩ := ht b c a h₃ h₂ ebc (rev eab) (rev eac)
        exact ⟨k, hk.trans (by ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)⟩
      · obtain ⟨k,hk⟩ := ht c b a h₃ h₁ (rev ebc) (rev eac) (rev eab)
        exact ⟨k, hk.trans (by ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)⟩

/-- Each labelled triangle is an actual face once every actual edge is admitted,
all three-cliques are exactly the listed triangles, and Euler gives the same count. -/
theorem recognize {n t : Nat} {d : Fin n → Point} (table : Fin t → Finset (Fin n))
    (ht : AllTriangles table) (labels : Equiv.Perm (Fin n)) (he : EdgesMatch (d:=d) table labels)
    (hc : (voronoiFaces d).card=t) :
    ∃ e : Fin t ≃ VoronoiFace d, ∀ k, (e k).val=(table k).map labels.toEmbedding := by
  classical
  have name (f : VoronoiFace d) : ∃ k, f.val=(table k).map labels.toEmbedding := by
    obtain ⟨a,b,c,hab,hac,hbc,hf⟩ := Finset.card_eq_three.mp f.card
    have ed (u v : Fin n) (hu : u ∈ f.val) (hv : v ∈ f.val) (hh : u≠v) :
        edge table (labels.symm u) (labels.symm v) :=
      he f _ _ (by simpa using hu) (by simpa using hv) (labels.symm.injective.ne hh)
    have ha : a ∈ f.val := by simp [hf]
    have hb : b ∈ f.val := by simp [hf]
    have hc' : c ∈ f.val := by simp [hf]
    obtain ⟨k,hk⟩ := mem_triangle table ht _ _ _ (labels.symm.injective.ne hab)
      (labels.symm.injective.ne hac) (labels.symm.injective.ne hbc)
      (ed a b ha hb hab) (ed a c ha hc' hac) (ed b c hb hc' hbc)
    exact ⟨k,by rw [hk,hf]; simp⟩
  choose idx hidx using name
  have hi : Function.Injective idx := by
    intro f g h
    apply Subtype.ext
    rw [hidx f,hidx g,h]
  have hcard : Fintype.card (VoronoiFace d)=Fintype.card (Fin t) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using hc
  let e := Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).2 ⟨hi,hcard⟩)
  refine ⟨e.symm, fun k => ?_⟩
  have he : idx (e.symm k) = k := e.apply_symm_apply k
  simpa only [he] using hidx (e.symm k)

end
end DiskCovering.N28.Lower.Classification.FaceRecognition
