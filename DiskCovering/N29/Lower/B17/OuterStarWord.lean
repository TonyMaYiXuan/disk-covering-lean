module

public import DiskCovering.N29.Lower.B17.OuterStar
public import DiskCovering.N29.Lower.B17.Fan.RoleBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
open Geometry.Basic (cross length vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanCentral Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter
open scoped BigOperators

def tips := 1::ordinary
def prev (j : Nat) := if j=1 then 16 else j-1
def link (w : List Int) (j : Nat) : Link :=
  let e := (List.range' 1 38).filterMap (atStar w (chord j).1)
  let (v,f) := travel e e.length (chord j).2
  ⟨(chord j).1,v,f⟩
def valid (w : List Int) (j : Nat) :=
  let s := link w j
  let z := site s.center
  let k := s.ids.length
  decide (0<k ∧ s.vertices.getD 0 0=(chord j).2 ∧ s.vertices.getD 1 0=(fs w j).getD 0 0 ∧
    s.vertices.getD k 0=(chord (prev j)).1 ∧ (chord (prev j)).2=(chord j).1 ∧ prev j∈tips ∧
    ∀ i : Fin k,s.ids.getD i.val 99<39 ∧ actualFace w (s.ids.getD i.val 99)=Fan.B17Unit22.FanCentral.tri z (s.v i.val) (s.v (i.val+1)) ∧
      z≠s.v i.val ∧ z≠s.v (i.val+1) ∧ s.v i.val≠s.v (i.val+1) ∧ (i.val+1<k → s.v i.val≠s.v (i.val+2)))

noncomputable section
def forward (p : Nat→Point) (j : Nat) := Geometry.Basic.VectorAngle.angle (p (chord j).1) (vsub (p (chord j).2) (p (chord j).1))
def backward (p : Nat→Point) (j : Nat) := Geometry.Basic.VectorAngle.angle (vsub (p (chord j).1) (p (chord j).2)) (p (chord j).2)

private theorem scale_det {n : Nat} (d : Fin n→Point) (label : Fin 29 ↪ Fin n) (a b c : Nat) :
    cross (vsub (scaled d label b) (scaled d label a)) (vsub (scaled d label c) (scaled d label a))=
      (q:ℝ)^2*cross (vsub (d (label (site b))) (d (label (site a)))) (vsub (d (label (site c))) (d (label (site a)))) := by
  dsimp [scaled,vsmul,vsub,cross];ring

theorem angle_budget {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (good : outerRows T.word=true)
    {j : Nat} (on : j∈tips) (ok : valid T.word j=true) :
    2*Real.pi≤(link T.word j).sweep (scaled d T.label)+backward (scaled d T.label) (prev j)+forward (scaled d T.label) j := by
  let w := T.word
  let s := link w j
  let p := scaled d T.label
  let v (i : Nat) := s.vertices.getD i 0
  let z := (chord j).1
  let V (i : Nat) := T.label (site (v i))
  let Z := T.label (site z)
  have zz : s.center=z := rfl
  unfold valid at ok
  obtain ⟨nk,begin_,shell,last,same,pre,list⟩ := of_decide_eq_true ok
  change v 0=(chord j).2 at begin_
  change v 1=(fs w j).getD 0 0 at shell
  change v s.ids.length=(chord (prev j)).1 at last
  change (chord (prev j)).2=z at same
  have geom (i : Nat) (h : i<s.ids.length) : ({Z,V i,V (i+1)}:Finset (Fin n))∈D.labels.1 := by
    obtain ⟨id,face,_⟩ := list ⟨i,h⟩
    change actualFace w (s.ids.getD i 99)=Fan.B17Unit22.FanCentral.tri (site z) (s.v i) (s.v (i+1)) at face
    have given := T.faces_mem ⟨s.ids.getD i 99,id⟩
    change labelledTriangle T.label (fs w (s.ids.getD i 99))∈D.labels.1 at given
    have embed : (actualFace w (s.ids.getD i 99)).image T.label=labelledTriangle T.label (fs w (s.ids.getD i 99)) := by
      simp only [actualFace,labelledTriangle,Finset.image_image,Function.comp_def]
    rw [←embed,face] at given
    change ({T.label (site z),T.label (s.v i),T.label (s.v (i+1))}:Finset (Fin n))∈D.labels.1
    simpa only [Fan.B17Unit22.FanCentral.tri,Finset.image_insert,Finset.image_singleton] using given
  have oriented := orientation_of_word good L D.incidences.recurs T.order T.faces_mem on
  change 0<cross (vsub (p z) (p ((fs w j).getD 0 0))) (vsub (p (chord j).2) (p ((fs w j).getD 0 0))) at oriented
  have turn : 0<cross (vsub (p (v 0)) (p z)) (vsub (p (v 1)) (p z)) := by
    rw [begin_,shell];dsimp [cross,vsub] at oriented ⊢;nlinarith only [oriented]
  have qp : 0<(q:ℝ)^2 := by norm_num [q]
  have raw : 0<cross (vsub (d (V 0)) (d Z)) (vsub (d (V 1)) (d Z)) := by
    change 0<cross (vsub (scaled d T.label (v 0)) (scaled d T.label z)) (vsub (scaled d T.label (v 1)) (scaled d T.label z)) at turn
    rw [scale_det] at turn;exact pos_of_mul_pos_right turn qp.le
  have chain := actual_chain L D.incidences.recurs Z V raw geom (fun i h=>by
    obtain ⟨_,_,a,b,c,_⟩ := list ⟨i,h⟩
    exact ⟨T.label.injective.ne a,T.label.injective.ne b,T.label.injective.ne c⟩)
    (fun i h=>by
      have hi : i<s.ids.length := by omega
      obtain ⟨_,_,_,_,_,sep⟩ := list ⟨i,hi⟩
      exact T.label.injective.ne (sep h))
  let u (i : Nat) := vsub (p (v i)) (p z)
  have turns (i : Nat) (h : i<s.ids.length) : 0<cross (u i) (u (i+1)) := by
    dsimp only [u,p];rw [scale_det];exact mul_pos qp (chain i h)
  have ring_ := from_original w D.incidences.recurs L.covering hu T.arcs (Bool.and_eq_true_iff.mp good).1 T.faces_mem
  have right := consecutive_cross ring_ L T.order T.arcs on
  have left := consecutive_cross ring_ L T.order T.arcs pre
  change 0<cross (p (chord (prev j)).1) (p (chord (prev j)).2) at left
  rw [same] at left
  have old : 0<cross (u s.ids.length) (p z) := by
    dsimp only [u];rw [last];dsimp [vsub,cross] at left ⊢;nlinarith only [left]
  have new_ : 0<cross (p z) (u 0) := by
    dsimp only [u];rw [begin_];change 0<cross (p z) (p (chord j).2) at right
    dsimp [vsub,cross] at right ⊢;nlinarith only [right]
  have pooled := complete u s.ids.length (p z) turns old new_
  change 2*Real.pi≤Geometry.Rod.PositiveCycle.total u s.ids.length+Geometry.Basic.VectorAngle.angle (u s.ids.length) (p z)+Geometry.Basic.VectorAngle.angle (p z) (u 0) at pooled
  change 2*Real.pi≤Geometry.Rod.PositiveCycle.total u s.ids.length+_+_
  unfold backward forward
  rw [same]
  simpa only [u,last,begin_] using pooled
end
end DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
