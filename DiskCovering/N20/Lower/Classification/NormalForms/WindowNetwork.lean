module

public import DiskCovering.N20.Lower.Classification.NormalForms.WindowsSound
public import DiskCovering.N20.Lower.Classification.NormalForms.WindowShape

@[expose] public section

/-! Adapter from an actual complete finite network to the geometric window
model.  A face-set equality binds all generated model faces to actual shared
witnesses.  No computed window or matrix condition is assumed. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
open Geometry.Basic (length_le_of_sq_le)

open Geometry.UnitDiskVoronoi Residual.Forest DiskCovering.N20.Lower.Classification.AngularGeometry DiskCovering.N20.Lower.Classification.CoreEnumeration DiskCovering.N20.Lower.Classification.LiteralTransport

def networkFaces {B F : ℕ} (G : Network 20 B F) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  Finset.univ.image (fun f : Fin F =>
    Finset.univ.image (fun j : Fin 3 => (G.face f j).val))

noncomputable def extendCenters (center : Fin 20 → Point) (i : ℕ) : Point :=
  if h : i < 20 then center ⟨i,h⟩ else (0,0)

theorem extendCenters_fin (center : Fin 20 → Point) (i : Fin 20) :
    extendCenters center i.val = center i := by simp [extendCenters,i.isLt]

noncomputable def modelOfNetwork {n k F : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (hn : 11 ≤ n ∧ n ≤ 13) (G : Network 20 (n+1) F)
    (x : Realization G r) (hr : 0 ≤ r)
    (howner : ∀ i, (G.owner i).val = i.val)
    (hangle : ∀ i, x.anchor i = boundaryPoint (fullAngle u i))
    (hfaces : model (n+1) k p ⊆ networkFaces G) :
    Realized n k p u r := by
  let center := extendCenters x.center
  have hpoint (a : ℤ) (i : Fin (n+1))
      (hi : i.val = (a%(n+1 : ℕ)).toNat) :
      boundaryPoint (lift u a) = x.anchor i := by
    rw [boundary_lift,←hi,phase_fin,←hangle]
  have hcenter (i : Fin (n+1)) : center i.val = x.center (G.owner i) := by
    change extendCenters x.center i.val = x.center (G.owner i)
    rw [←howner i,extendCenters_fin]
  refine ⟨center,?_,?_,?_⟩
  · intro a
    let i : Fin (n+1) := ⟨(a%(n+1 : ℕ)).toNat,residue_lt hn a⟩
    have hi : i.val = (a%(n+1 : ℕ)).toNat := rfl
    rw [hpoint a i hi,←hi,hcenter]
    exact length_le_of_sq_le hr (x.left_rod i)
  · intro a
    let i : Fin (n+1) := ⟨(a%(n+1 : ℕ)).toNat,residue_lt hn a⟩
    have hi : i.val = (a%(n+1 : ℕ)).toNat := rfl
    have hnext : (finRotate (n+1) i).val = ((a+1)%(n+1 : ℕ)).toNat := by
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hi]
      have hmod (m : ℕ) (hm : 11 ≤ m ∧ m ≤ 13) (z : ℤ) :
          ((z%(m+1 : ℕ)).toNat+1)%(m+1) = ((z+1)%(m+1 : ℕ)).toNat := by
        rcases hm with ⟨hl,hh⟩
        interval_cases m <;> omega
      exact hmod n hn a
    rw [hpoint a i hi,←hnext,hcenter]
    exact length_le_of_sq_le hr (x.right_rod i)
  · intro f hf
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp (hfaces hf)
    refine ⟨x.witness g,?_⟩
    intro v hv
    rw [←hg] at hv
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
    rw [←hj]
    change sqDist (x.witness g) (extendCenters x.center (G.face g j).val) ≤ r^2
    rw [extendCenters_fin]
    exact x.face_rod g j

@[simp] theorem modelOfNetwork_center {n k F : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (hn : 11 ≤ n ∧ n ≤ 13) (G : Network 20 (n+1) F)
    (x : Realization G r) (hr : 0 ≤ r)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hangle : ∀ i,x.anchor i=boundaryPoint (fullAngle u i))
    (hfaces : model (n+1) k p ⊆ networkFaces G) :
    (modelOfNetwork hn G x hr howner hangle hfaces).center=extendCenters x.center := rfl

theorem realized_of_network {n k F : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (hn : 11 ≤ n ∧ n ≤ 13) (G : Network 20 (n+1) F)
    (x : Realization G r) (hr : 0 ≤ r)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hangle : ∀ i,x.anchor i=boundaryPoint (fullAngle u i))
    (hfaces : model (n+1) k p ⊆ networkFaces G) :
    Nonempty (Realized n k p u r) :=
  ⟨modelOfNetwork hn G x hr howner hangle hfaces⟩

theorem windows_of_network {branch : Fin 5} {p : Parameter}
    (hp : Presentation branch p) {n F : ℕ}
    (hB : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary = n+1)
    {u : Fin n → ℝ} {r : ℝ} (G : Network 20 (n+1) F)
    (x : Realization G r) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (howner : ∀ i, (G.owner i).val = i.val)
    (hangle : ∀ i, x.anchor i = boundaryPoint (fullAngle u i))
    (hu : OrderedAngles u)
    (hfaces : model (n+1) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ⊆ networkFaces G) :
    ∃ M, DiskCovering.N20.Lower.Classification.NormalForms.Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M ∧
      DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary M (phase u) ∧
      M.size = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary := by
  have hb := branch_boundaries branch
  have hn : 11 ≤ n ∧ n ≤ 13 := by omega
  obtain ⟨y⟩ := realized_of_network hn G x hr howner hangle hfaces
  exact presentation_windows hp hB y hu hr hrU

end DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
