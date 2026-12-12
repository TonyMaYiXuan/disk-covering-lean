module

public import DiskCovering.N29.Lower.B17.Fan.ProductProbe
public import DiskCovering.N29.Lower.B17.Fan.Star

@[expose] public section

/-! Face-by-face bound and full link of each actual shell and deep center.
All faces are compared on the original 29 labels before the embedding is
applied. Cyclic orders come from their actual consecutive triples. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
open DiskCovering.N29.Lower.B17.B17Unit22 (faces)
open Geometry.Basic (length vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.FanTriangle

structure Payment where
  id : Nat
  a : Nat
  b : Nat
  c : Nat
  wa : Int
  wb : Int
  wc : Int
  da : Int
  db : Int
  dc : Int
  cap : ℚ
deriving DecidableEq, Inhabited

structure Link where
  center : Nat
  vertices : List Nat
  ids : List Nat
deriving DecidableEq, Inhabited

def actualFace (w : List Int) (k : Nat) := (fs w k).toFinset.image site
def tri (z u v : Fin 29) : Finset (Fin 29) := {z,u,v}
def Link.v (s : Link) (k : Nat) : Fin 29 := site (s.vertices.getD k 0)

def Link.valid (s : Link) (w : List Int) := let z := site s.center
  let k := s.ids.length
  decide (0<k ∧ s.v k=s.v 0 ∧
    (∀ i : Fin k, s.ids.getD i.val 99<39 ∧ actualFace w (s.ids.getD i.val 99)=tri z (s.v i.val) (s.v (i.val+1)) ∧
      z≠s.v i.val ∧ z≠s.v (i.val+1) ∧ s.v i.val≠s.v (i.val+1) ∧
      (i.val+1<k → s.v i.val≠s.v (i.val+2))))

private theorem images {n : Nat} (label : Fin 29 ↪ Fin n) (w : List Int) (k : Nat) :
    (actualFace w k).image label=labelledTriangle label (fs w k) := by
  simp only [actualFace,labelledTriangle,Finset.image_image,Function.comp_def]

noncomputable def Link.sweep (s : Link) (p : Nat→Point) :=
  Geometry.Rod.PositiveCycle.total (fun i => vsub (p (s.vertices.getD i 0)) (p s.center)) s.ids.length

theorem Link.actual_sweep {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (real : ∀ j : Fin 39, labelledTriangle label (fs w j.val) ∈ K.1) (s : Link) (ok : s.valid w=true) :
    2*Real.pi≤s.sweep (scaled d label) := by
  obtain ⟨hk,close,entries⟩ := of_decide_eq_true ok
  let z := site s.center
  let v := s.v
  have faces (i : Nat) (h : i<s.ids.length) : (tri z (v i) (v (i+1))).image label ∈ K.1 := by
    obtain ⟨id,eq,_⟩ := entries ⟨i,h⟩
    rw [←eq,images]
    exact real ⟨_,id⟩
  have hraw := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanStar.actual L freq (label z) (fun i => label (v i)) hk (congrArg label close)
    (fun i h => by simpa only [tri,Finset.image_insert,Finset.image_singleton] using faces i h)
    (fun i h => by
      obtain ⟨_,_,a,b,c,_⟩ := entries ⟨i,h⟩
      exact ⟨label.injective.ne a,label.injective.ne b,label.injective.ne c⟩)
    (fun i h => by
      obtain ⟨_,_,_,_,_,sep⟩ := entries ⟨i,by omega⟩
      exact label.injective.ne (sep h))
  have scale (x y : Point) : Geometry.Basic.VectorAngle.angle (vsmul (q:ℝ) x) (vsmul (q:ℝ) y)=Geometry.Basic.VectorAngle.angle x y := by
    have a := congrArg abs (Geometry.Basic.OrthogonalPhase.scale_turn (show (0:ℝ)<q by norm_num [q]) x y)
    rw [Geometry.Basic.SignedAngle.abs_turn,Geometry.Basic.SignedAngle.abs_turn] at a
    exact (div_left_inj₀ (show 2*Real.pi≠0 by positivity)).mp a
  have sub (x y : Point) : vsub (vsmul (q:ℝ) x) (vsmul (q:ℝ) y)=vsmul (q:ℝ) (vsub x y) := by
    ext <;> dsimp [vsub,vsmul] <;> ring
  unfold Link.sweep Geometry.Rod.PositiveCycle.total
  simpa only [Geometry.Rod.PositiveCycle.total,z,v,Link.v,scaled,sub,scale] using hraw

def Payment.valid (P : Payment) (w : List Int) := decide (P.id<39 ∧
  actualFace w P.id=tri (site P.a) (site P.b) (site P.c) ∧
  site P.a≠site P.b ∧ site P.a≠site P.c ∧ site P.b≠site P.c)

theorem Payment.actual_chart {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs w j.val) ∈ K.1)
    (P : Payment) (ok : P.valid w=true) : Chart (scaled d label P.a) (scaled d label P.b) (scaled d label P.c) := by
  obtain ⟨id,eq,a,b,c⟩ := of_decide_eq_true ok
  have h := real ⟨P.id,id⟩
  rw [← images,eq] at h
  simp only [tri,Finset.image_insert,Finset.image_singleton] at h
  exact Classification.B17Unit22.FanTriangle.actual L freq cap h (by simp) (by simp) (by simp)
    (label.injective.ne a) (label.injective.ne b) (label.injective.ne c)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral
