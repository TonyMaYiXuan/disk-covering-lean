module

public import DiskCovering.N24.Lower.B15.ForwardFrame
public import DiskCovering.N24.Lower.B15.SharpOriginalData
public import DiskCovering.N24.Lower.B15.SharpData
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N24.Lower.B15.ForwardFrame
meta import DiskCovering.N24.Lower.B15.SharpOriginalData
meta import DiskCovering.N24.Lower.B15.SharpData

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpOriginal
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.N24.Lower.B15.SharpMap

def row (i : Fin 10) : DiskCovering.N24.Lower.B15.SharpPacket.Row :=
  SharpData.Block000.rows[i.val]'(by rw [SharpData.Block000.count]; exact i.isLt)

/-- Undo the normalization of the physical boundary labels used in the 90-rod map. -/
def originalSite (r : DiskCovering.N24.Lower.B15.SharpPacket.Row) (j : Fin 24) : Fin 24 :=
  if j.val < 15 then ⟨(r.offset.val+15-j.val)%15,by omega⟩ else j

def faceCheck (i : Fin 10) (f : Fin 20) : Bool :=
  (faces i).any fun F => ((row i).toMap.face f).all fun s =>
    decide (originalSite (row i) s ∈ F)

private theorem faceChecks : ∀ i : Fin 10, (row i).sign = -1 ∧
    (Finset.univ : Finset (Fin 20)).checkAll (faceCheck i) = true := by native_decide

theorem bound_face (i : Fin 10) (f : Fin 20) :
    ∃ F ∈ faces i, ∀ s ∈ (row i).toMap.face f, originalSite (row i) s ∈ F := by
  have h := (Finset.checkAll_eq_true _ _).mp (faceChecks i).2 f (Finset.mem_univ f)
  obtain ⟨F, hF, inner⟩ := List.any_eq_true.mp h
  exact ⟨F,hF,fun s hs => of_decide_eq_true (List.all_eq_true.mp inner s hs)⟩

theorem row_checked (i : Fin 10) : (row i).toMap.check = true :=
  List.all_eq_true.mp SharpData.Block000.checked _ (by
    unfold row
    exact List.getElem_mem _)

noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B = 15)

/-- One embedding of the entire labelled target in the physical cover.
Boundary labels are read from one cut, in one common orientation. -/
structure Placement (i : Fin 10) where
  site : Fin 24 → Fin D.m
  cut : Fin 15
  reversed : Bool
  owner : ∀ j : Fin 15, site (j.castLE (by decide)) =
    D.boundary.owner (port D hb (if reversed then cut.val+15-j.val else cut.val+j.val))
  face : ∀ F ∈ faces i, ∃ w : D.Face, ∀ j ∈ F, site j ∈ w.val

theorem radius_le_of_table (i : Fin 10) (P : Placement D hb i) : radius ≤ D.rho := by
  let r := row i
  let site := fun j => P.site (originalSite r j)
  have owner (j : Anchor) :
      site (j.castLE (by decide)) = D.boundary.owner (port D hb
        (if P.reversed then P.cut.val+15-((r.offset.val+15-j.val)%15)
         else P.cut.val+((r.offset.val+15-j.val)%15))) := by
    let t : Anchor := ⟨(r.offset.val+15-j.val)%15,by omega⟩
    have eq : originalSite r (j.castLE (by decide)) = t.castLE (by decide) := by
      apply Fin.ext
      simp [originalSite,t,j.isLt]
    exact (congrArg P.site eq).trans (P.owner t)
  have framed : ∃ F : Frame D, F.site=site := by
    have hc := P.cut.isLt
    have ho := r.offset.isLt
    cases rev : P.reversed with
    | false =>
      let start : Anchor := ⟨(P.cut.val+r.offset.val)%15,by omega⟩
      have hs (j : Anchor) : site (j.castLE (by decide)) =
          D.boundary.owner (port D hb (start.val+15-j.val)) := by
        rw [owner,rev]
        apply congrArg D.boundary.owner
        apply Fin.ext
        change (P.cut.val+((r.offset.val+15-j.val)%15))%15 =
          (((P.cut.val+r.offset.val)%15)+15-j.val)%15
        have hj := j.isLt
        omega
      exact ⟨reverseFrame D hb start site hs,rfl⟩
    | true =>
      let start : Anchor := ⟨(P.cut.val+15-r.offset.val)%15,by omega⟩
      have hs (j : Anchor) : site (j.castLE (by decide)) =
          D.boundary.owner (port D hb (start.val+j.val)) := by
        rw [owner,rev]
        apply congrArg D.boundary.owner
        apply Fin.ext
        change (P.cut.val+15-((r.offset.val+15-j.val)%15))%15 =
          (((P.cut.val+15-r.offset.val)%15)+j.val)%15
        have hj := j.isLt
        omega
      exact ⟨forwardFrame D hb start site hs,rfl⟩
  obtain ⟨frame,hsite⟩ := framed
  apply sharp_exit D frame r.toMap (row_checked i)
  intro f
  obtain ⟨F,hF,hmem⟩ := bound_face i f
  obtain ⟨w,hw⟩ := P.face F hF
  refine ⟨w,?_⟩
  intro j hj
  rw [hsite]
  exact hw _ (hmem j hj)

theorem absent (hr : D.rho < radius) (i : Fin 10) : ¬ Nonempty (Placement D hb i) := by
  rintro ⟨P⟩
  exact (not_lt_of_ge (radius_le_of_table D hb i P)) hr

end
end DiskCovering.N24.Lower.B15.SharpOriginal
