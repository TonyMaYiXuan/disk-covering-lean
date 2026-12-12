module

public import DiskCovering.N14.Lower.Classification.OrientedIdentification

@[expose] public section

/-! A finite complete table of real faces is identified with the entire
prepared face set. The constructor proves the face bijection from actual
row witnesses, source-row distinctness and the actual face cardinality. -/
namespace DiskCovering.N14.Lower.Classification.TableIdentification
open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.ModelTransport
noncomputable section

variable {ρ : ℝ} {D : ActualBoundaryData ρ} {b f : ℕ} (M : Model b f)

def siteAt (site : Fin 14≃Fin D.prepared.m) (i : ℕ) : Fin D.prepared.m :=
  if hi : i<14 then site ⟨i,hi⟩ else site 0

theorem siteAt_fin (site : Fin 14≃Fin D.prepared.m) (i : Fin 14) : siteAt site i=site i := by
  simp only [siteAt,dite_eq_left i.isLt]

theorem siteAt_inj (site : Fin 14≃Fin D.prepared.m) {i j : ℕ}
    (hi : i<14) (hj : j<14) (h : siteAt site i=siteAt site j) : i=j := by
  simp only [siteAt,dite_eq_left hi,dite_eq_left hj] at h
  exact congrArg Fin.val (site.injective h)

def rowImage (site : Fin 14≃Fin D.prepared.m) (i : Fin f) : Finset (Fin D.prepared.m) :=
  (M.face i).toFinset.image (siteAt site)

structure Rows where
  valid : M.Valid
  site : Fin 14≃Fin D.prepared.m
  distinct : ∀i j : Fin f,(M.face i).toFinset=(M.face j).toFinset→i=j
  face_card : D.prepared.toPreparedCover.faces.card=f
  actual : ∀i : Fin f,∃F : D.prepared.toPreparedCover.Face,F.val=rowImage M site i

namespace Rows
variable {M} (R : Rows (D:=D) M)

include R in
theorem label_lt (i : Fin f) {v : ℕ} (hv : v∈M.face i) : v<14 :=
  of_decide_eq_true (List.all_eq_true.mp (R.valid.2.2.2 i).2.2 v hv)

def face (i : Fin f) : D.prepared.toPreparedCover.Face := Classical.choose (R.actual i)
theorem face_val (i : Fin f) : (R.face i).val=rowImage M R.site i :=
  Classical.choose_spec (R.actual i)

theorem mem_image (i : Fin f) {v : ℕ} (hv : v<14) :
    siteAt R.site v∈rowImage M R.site i ↔ v∈M.face i := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    have hw' := List.mem_toFinset.mp hw
    have hwe : w=v := siteAt_inj R.site (R.label_lt i hw') hv he
    simpa only [hwe] using hw'
  · intro h
    exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr h,rfl⟩

theorem face_injective : Function.Injective R.face := by
  intro i j hij
  apply R.distinct i j
  have he := congrArg Subtype.val hij
  rw [R.face_val,R.face_val] at he
  ext v
  simp only [List.mem_toFinset]
  constructor
  · intro hv
    have hlt := R.label_lt i hv
    have hm := (R.mem_image i hlt).2 hv
    rw [he] at hm
    exact (R.mem_image j hlt).1 hm
  · intro hv
    have hlt := R.label_lt j hv
    have hm := (R.mem_image j hlt).2 hv
    rw [← he] at hm
    exact (R.mem_image i hlt).1 hm

theorem face_surjective : Function.Surjective R.face := by
  classical
  have hcard : Fintype.card D.prepared.toPreparedCover.Face=f := by
    change Fintype.card {s // s∈voronoiFaces D.prepared.center}=f
    rw [Fintype.card_coe]
    exact R.face_card
  let S := Finset.univ.image R.face
  have hS : S.card=f := by
    rw [Finset.card_image_of_injective _ R.face_injective]
    simp
  have hSU : S=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
    simp only [Finset.card_univ,hcard,hS,le_refl])
  intro F
  have hF : F∈S := by rw [hSU]; exact Finset.mem_univ _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hF
  exact ⟨i,hi⟩

def equiv : Fin f≃D.prepared.toPreparedCover.Face :=
  Equiv.ofBijective R.face ⟨R.face_injective,R.face_surjective⟩

theorem incidence (i : Fin f) (v : Fin 14) :
    v.val∈M.face i ↔ R.site v∈(R.equiv i).val := by
  change v.val∈M.face i ↔ R.site v∈(R.face i).val
  rw [R.face_val,← siteAt_fin R.site v]
  exact (R.mem_image i v.isLt).symm

def identification (hsize : b=10 ∨ b=11) (hB : D.boundaryCount=b)
    (start : Fin D.boundaryCount) (reversed : Bool)
    (howner : ∀i : Fin b,R.site ⟨i.val,lt_of_lt_of_le i.isLt R.valid.2.1⟩=
      D.cycle.owner ⟨if reversed then (start.val+D.boundaryCount-i.val)%D.boundaryCount
        else (start.val+i.val)%D.boundaryCount,
        by split_ifs <;> exact Nat.mod_lt _ D.cycle.count_pos⟩)
    (houter : ∀i : Fin 14,i.val<b ↔ R.site i∈D.prepared.toPreparedCover.boundaryOwners) :
    OrientedModelIdentification D M where
  valid := R.valid
  size := hsize
  boundary_eq := hB
  site := R.site
  face := R.equiv
  start := start
  reversed := reversed
  owner := howner
  incidence := R.incidence
  outer_exact := houter

end Rows
end
end DiskCovering.N14.Lower.Classification.TableIdentification
