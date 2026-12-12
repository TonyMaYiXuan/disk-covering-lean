module

public import DiskCovering.N16.Configuration

@[expose] public section

/-! Contacts and regularity for the original construction coordinates. -/

namespace DiskCovering.N16.Root
open Geometry.Basic (sqNorm)

open DiskCovering.N16.Root
noncomputable section

/-- Only the branch and denominator facts required to import the existing
construction. The new covering target is the normalized small radius. -/
structure ImportRegular (root : ExactRoot) : Prop where
  c_radicand : 0 ≤ 1-(root.R-s root.t-1)^2/4
  f_radicand : 0 ≤ 1-(root.R-h root.t-2)^2/4
  b_norm : (b root.t root.R)^2+(c root.t root.R)^2 ≠ 0
  c_norm : (f root.t root.R)^2+(g root.t root.R)^2 ≠ 0
  delta : delta root.t root.R ≠ 0

theorem import_squared_parameters (root : ExactRoot) (hr : ImportRegular root) :
    (c root.t root.R)^2 = 1-(root.R-s root.t-1)^2/4 ∧
      (f root.t root.R)^2 = 1-(root.R-h root.t-2)^2/4 :=
  ⟨Real.sq_sqrt hr.c_radicand,Real.sq_sqrt hr.f_radicand⟩

theorem import_outer_circles (root : ExactRoot) (hr : ImportRegular root) :
    sqNorm (pointW root) = root.R^2 ∧ sqNorm (pointV root) = root.R^2 :=
  ⟨(reflected_outer_incidence hr.b_norm).1,(reflected_upper_incidence hr.c_norm).1⟩

theorem import_I_contacts (root : ExactRoot) (hr : ImportRegular root) :
    sqDist (pointT root) (innerI root) = 1 ∧
    sqDist (pointU root) (innerI root) = 1 ∧
    sqDist (pointP root) (innerI root) = 1 ∧
    sqDist (pointZ root) (innerI root) = 1 ∧ sqDist pointO (innerI root) ≤ 1 := by
  have hc := (import_squared_parameters root hr).1
  have hi := inner_unit_identity root.t
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [pointT,innerI,sqDist]
  · dsimp [pointU,innerI,sqDist,b]
    nlinarith only [hc]
  · simp [pointP,innerI,sqDist]
  · dsimp [pointZ,innerI,sqDist]
    nlinarith only [hi]
  · dsimp [pointO,innerI,sqDist]
    nlinarith only [hi,sq_nonneg (h root.t)]

theorem import_J_contacts (root : ExactRoot) (hr : ImportRegular root) :
    sqDist (pointZ root) (innerJ root) = 1 ∧
    sqDist (pointP root) (innerJ root) = 1 ∧
    sqDist (pointL root) (innerJ root) = 1 ∧ sqDist (pointS root) (innerJ root) = 1 := by
  have hf := (import_squared_parameters root hr).2
  have hi := inner_unit_identity root.t
  refine ⟨?_,?_,?_,?_⟩
  · simp [pointZ,innerJ,sqDist]
  · dsimp [pointP,innerJ,sqDist]
    nlinarith only [hi]
  · dsimp [pointL,innerJ,sqDist,g]
    nlinarith only [hf]
  · norm_num [pointS,innerJ,sqDist]

theorem import_B_contacts (root : ExactRoot) (hr : ImportRegular root) :
    sqDist (pointT root) (outerB root) = 1 ∧
    sqDist (pointA root) (outerB root) = 1 ∧
    sqDist (pointW root) (outerB root) = 1 ∧ sqDist (pointU root) (outerB root) = 1 := by
  have hc := (import_squared_parameters root hr).1
  have ha : sqDist (pointA root) (outerB root) = 1 := by
    dsimp [pointA,outerB,sqDist,b]
    nlinarith only [hc]
  refine ⟨?_,ha,?_,?_⟩
  · dsimp [pointT,outerB,sqDist,b]
    nlinarith only [hc]
  · exact (reflected_outer_incidence hr.b_norm).2.trans ha
  · simp [pointU,outerB,sqDist]

theorem import_C_contacts (root : ExactRoot) (hr : ImportRegular root) :
    sqDist (pointS root) (outerC root) = 1 ∧
    sqDist (pointL root) (outerC root) = 1 ∧
    sqDist (pointV root) (outerC root) = 1 ∧ sqDist (pointE root) (outerC root) = 1 := by
  have hf := (import_squared_parameters root hr).2
  have he : sqDist (pointE root) (outerC root) = 1 := by
    dsimp [pointE,outerC,sqDist,g]
    nlinarith only [hf]
  refine ⟨?_,?_,?_,he⟩
  · dsimp [pointS,outerC,sqDist,g]
    nlinarith only [hf]
  · simp [pointL,outerC,sqDist]
  · exact (reflected_upper_incidence hr.c_norm).2.trans he

theorem import_Q_contacts (root : ExactRoot) (hr : ImportRegular root) :
    sqDist (pointP root) (centerQ root) = 1 ∧
    sqDist (pointW root) (centerQ root) = 1 ∧ sqDist (pointV root) (centerQ root) = 1 :=
  circumcenter_contacts hr.delta (import_outer_circles root hr).1
    (import_outer_circles root hr).2 root.stationary.1


end
end DiskCovering.N16.Root
