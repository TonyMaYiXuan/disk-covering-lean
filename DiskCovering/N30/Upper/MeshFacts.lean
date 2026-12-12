module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.FaceData
meta import DiskCovering.N30.Upper.FaceData

@[expose] public section

namespace DiskCovering.N30.Upper
open Root (radius)
open Geometry.Basic (InTriangle)

def outerSite (i : Fin 16) : Fin 30 := ⟨i.val, by omega⟩
def afterSite (i : Fin 16) : Fin 30 := outerSite (i+1)
def boundaryExpr (i : Fin 16) : PairExpr :=
  contactExpr (siteExpr (outerSite i)) (siteExpr (afterSite i))

noncomputable def boundaryPointAt (i : Fin 16) : Point :=
  pointAt Root.exactRoot (boundaryExpr i)

theorem slack_checked : ∀ k : Fin 8, ∀ j : Fin 3,
    (slackExpr (slackWitness k) (siteExpr ((siteFaces (slackFaceIndex k)).labels j))).positive = true := by
  native_decide

theorem slack_distance (k : Fin 8) (j : Fin 3) :
    sqDist (pointAt Root.exactRoot (slackWitness k))
      (centers ((siteFaces (slackFaceIndex k)).labels j)) < radius^2 := by
  have h := Formula.positive_sound Root.exactRoot_spec (slack_checked k j)
  rw [slack_value, site_binding] at h
  exact sub_pos.mp h

theorem slack_triangle_covered (k : Fin 8) {p : Point}
    (hp : InTriangle (centers (siteFaces (slackFaceIndex k)).a)
      (centers (siteFaces (slackFaceIndex k)).b) (centers (siteFaces (slackFaceIndex k)).c) p) :
    ∃ i : Fin 30, sqDist p (centers i) ≤ radius^2 := by
  let f := siteFaces (slackFaceIndex k)
  have ha : sqDist (pointAt Root.exactRoot (slackWitness k)) (centers f.a) ≤ radius^2 :=
    (slack_distance k 0).le
  have hb : sqDist (pointAt Root.exactRoot (slackWitness k)) (centers f.b) ≤ radius^2 :=
    (slack_distance k 1).le
  have hc : sqDist (pointAt Root.exactRoot (slackWitness k)) (centers f.c) ≤ radius^2 :=
    (slack_distance k 2).le
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness ha hb hc hp with h | h | h
  · exact ⟨f.a, h⟩
  · exact ⟨f.b, h⟩
  · exact ⟨f.c, h⟩

end DiskCovering.N30.Upper
