module

public import DiskCovering.N28.Lower.Minimality.FourStar16
public import DiskCovering.N28.Lower.Classification.OwnerCycleRotation

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.TwoSideCapacity
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross vsmul)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {r : ℝ}

abbrev sides (f : VoronoiFace d) := directedEdges (positiveTriangle f)

structure Corner (f : VoronoiFace d) (i a b : Fin n) : Prop where
  ia : i ≠ a
  ib : i ≠ b
  ab : a ≠ b
  vertices : f.val = {i,a,b}
  edges : sides f = {(i,a),(a,b),(b,i)}

theorem outgoing (f : VoronoiFace d) {i : Fin n} (hi : i ∈ f.val) :
    ∃ a, (i,a) ∈ sides f := by
  rw [← positiveTriangle_vertices f] at hi
  simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h|h|h
  · exact ⟨(positiveTriangle f).b,by rw [h]; simp [sides,directedEdges]⟩
  · exact ⟨(positiveTriangle f).c,by rw [h]; simp [sides,directedEdges]⟩
  · exact ⟨(positiveTriangle f).a,by rw [h]; simp [sides,directedEdges]⟩

theorem corner_of_edge (hn : NormalizedCover d r) (f : VoronoiFace d)
    {i a : Fin n} (he : (i,a) ∈ sides f) : ∃ b, Corner f i a b := by
  let t := positiveTriangle f
  have hv := positiveTriangle_valid hn f
  have hvv : t.vertices=f.val := positiveTriangle_vertices f
  have hab : t.a≠t.b := hv.1.1
  have hbc : t.b≠t.c := hv.2.1.1
  have hca : t.c≠t.a := hv.2.2.1
  change (i,a) ∈ directedEdges t at he
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨t.c,hab,hca.symm,hbc,hvv.symm,rfl⟩
  · refine ⟨t.a,hbc,hab.symm,hca,?_,?_⟩
    · rw [← hvv]; ext k; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]; tauto
    · change directedEdges t = _; ext k; simp [directedEdges]; tauto
  · refine ⟨t.b,hca,hbc.symm,hab,?_,?_⟩
    · rw [← hvv]; ext k; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]; tauto
    · change directedEdges t = _; ext k; simp [directedEdges]; tauto

def area2 (f : VoronoiFace d) := ∑ e ∈ sides f, cross (d e.1) (d e.2)

theorem Corner.area {f : VoronoiFace d} {i a b : Fin n} (s : Corner f i a b) :
    area2 f = cross (d i) (d a)+cross (d a) (d b)+cross (d b) (d i) := by
  unfold area2
  rw [s.edges]
  have h₁ : (i,a) ≠ (a,b) := fun e => s.ia (congrArg Prod.fst e)
  have h₂ : (i,a) ≠ (b,i) := fun e => s.ib (congrArg Prod.fst e)
  have h₃ : (a,b) ≠ (b,i) := fun e => s.ab (congrArg Prod.fst e)
  simp [h₁,h₂,h₃,add_assoc]

def point (p : Point) := scaled upperRadius p
def value {n : ℕ} {d : Fin n → Point} (f : VoronoiFace d) := upperRadius⁻¹^2*(area2 f/2)
def ownerCost {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d) (j : Fin C.count) :=
  cross (point (d (C.owner j))) (point (d (C.owner (C.next j))))/2
def ownerZ {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d) (j : Fin C.count) :=
  sqDist (point (d (C.owner j))) (point (d (C.owner (C.next j))))

theorem scale_cross (a b : Point) : cross (point a) (point b) = upperRadius⁻¹^2*cross a b := by
  dsimp [point,scaled,vsmul,cross]; ring

theorem total {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius) :
    (∑ j,ownerCost C j)=∑ f : VoronoiFace d,value f := by
  have hf := Classification.FaceBudget.owner_eq_faces C hn (by norm_num [upperRadius,upperRadiusQ])
  simp only [ownerCost,scale_cross,value,mul_div_assoc,← Finset.mul_sum,← Finset.sum_div]
  rw [hf]; rfl

theorem face_max {n : ℕ} {d : Fin n → Point} (hn : NormalizedCover d upperRadius) (f : VoronoiFace d) : value f ≤ A := by
  have h := mul_le_mul_of_nonneg_left (Classification.FaceBudget.face_bound hn f) (sq_nonneg upperRadius⁻¹)
  change upperRadius⁻¹^2*area2 f ≤ _ at h
  have hu : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  have e : upperRadius⁻¹^2*(3*Real.sqrt 3/2*upperRadius^2)=2*A := by dsimp [A]; field_simp [hu]; ring
  rw [e] at h
  dsimp [value]; linarith only [h]

theorem side_data {n : ℕ} {d : Fin n → Point} (hn : NormalizedCover d upperRadius) {f : VoronoiFace d} {a b : Fin n}
    (he : (a,b)∈sides f) : ∃ x y : ℝ, 0≤sqDist (point (d a)) (point (d b)) ∧
      sqDist (point (d a)) (point (d b))≤4 ∧ x^2≤sqDist (point (d a)) (point (d b)) ∧
      y^2≤4*sqDist (point (d a)) (point (d b))-(sqDist (point (d a)) (point (d b)))^2 ∧ value f=x/2+y/4 := by
  obtain ⟨c,T⟩ := corner_of_edge hn f he
  have hu : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  have rod (k : Fin n) (hk : k∈f.val) : sqDist (point f.witness) (point (d k))≤1 := by
    have h := cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear k hk)
    calc
      _ = upperRadius⁻¹^2*sqDist f.witness (d k) := sqDist_scale _ _ _
      _ ≤ upperRadius⁻¹^2*upperRadius^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 1 := by field_simp [hu]
  have e : value f=faceArea (point (d a)) (point (d b)) (point (d c)) := by
    simp only [value,T.area,faceArea,scale_cross]; ring
  rw [e]
  exact one_edge_data (rod a (by rw [T.vertices]; simp)) (rod b (by rw [T.vertices]; simp))
    (rod c (by rw [T.vertices]; simp))

theorem excess {n : ℕ} {d : Fin n → Point} {α : Type} [Fintype α] (hn : NormalizedCover d upperRadius)
    (e : α ↪ VoronoiFace d) : (∑ f : VoronoiFace d,(value f-A))≤∑ t : α,(value (e t)-A) := by
  let E := Finset.univ.map e
  have hneg : (∑ f ∈ Finset.univ\E,(value f-A))≤0 :=
    Finset.sum_nonpos (fun f _ => sub_nonpos.mpr (face_max hn f))
  rw [←Finset.sum_sdiff E.subset_univ]
  simpa [E] using (add_le_add_right hneg (∑ f∈E,(value f-A)))

variable {d : Fin 27 → Point} {C : BoundaryCycle d}

open Classification.OwnerCycleRotation (shifted next_shift)

def owner (h16 : C.count=16) (a : Fin 16) : Fin 16 ↪ Fin 27 :=
  (shifted h16 a).toEmbedding.trans ⟨C.owner,C.owner_injective⟩

def pa (h16 : C.count=16) (a j : Fin 16) := point (d (owner h16 a j))

end
end DiskCovering.N28.Lower.Minimality.TwoSideCapacity
