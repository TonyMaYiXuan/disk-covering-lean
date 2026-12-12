module

public import DiskCovering.N29.Lower.B15.Bridge.Search
meta import DiskCovering.N29.Lower.B15.Bridge.Search

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem motion_inj : ∀ p : Pose,Function.Injective (motion p) := by native_decide
theorem faceEdges : ∀ p : Pose,∀ j : Fin 14,
    let f := (templates.get p.1).get j
    let a := motion p f.1
    let b := motion p f.2.1
    let c := motion p f.2.2
    a≠b ∧ b≠c ∧ c≠a ∧ namedEdge p a b=true ∧ namedEdge p b c=true ∧ namedEdge p c a=true := by native_decide

def namedFace (P : Pose) (u : Vertex→Fin n) (j : Fin 14) : Finset (Fin n) :=
  let t := (templates.get P.1).get j
  {u (motion P t.1),u (motion P t.2.1),u (motion P t.2.2)}

theorem chosen {u : Vertex→Fin n} (inj : Function.Injective u) (tri : Bool) (m : Word)
    (edges : ∀ x y,edge tri m x y=true ↔ Edge u D.labels.1 x y)
    (clique : ∀ x y z : Vertex,x≠y → y≠z → z≠x → Edge u D.labels.1 x y → Edge u D.labels.1 y z → Edge u D.labels.1 z x →
      Faces u (onBlock D.labels.1 Q) x y z)
    (size : (onBlock D.labels.1 Q).card=14) (p : Pose) («matches» : describes tri m p) :
    Finset.univ.image (namedFace p u)=onBlock D.labels.1 Q := by
  have included : Finset.univ.image (namedFace p u)⊆onBlock D.labels.1 Q := by
    rintro f were;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp were
    obtain ⟨xy,yz,zx,h₁,h₂,h₃⟩ := faceEdges p j
    exact clique _ _ _ xy yz zx ((edges _ _).mp ((«matches» _ _).trans h₁))
      ((edges _ _).mp ((«matches» _ _).trans h₂)) ((edges _ _).mp ((«matches» _ _).trans h₃))
  have faces_distinct : ∀ a : Fin 4,Function.Injective (fun j : Fin 14 =>
      let t := (templates.get a).get j
      ({t.1,t.2.1,t.2.2}:Finset Vertex)) := by native_decide
  have distinct : Function.Injective (namedFace p u) := by
    intro i j eq
    apply faces_distinct p.1
    apply Finset.image_injective (inj.comp (motion_inj p))
    simpa only [Finset.image_insert,Finset.image_singleton,Function.comp_apply,namedFace] using eq
  apply Finset.eq_of_subset_of_card_le included
  rw [size,Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_fin]

/-- The reflected/rotated label map recovers all fourteen real faces once the
actual shell/deep neighbor incidences have been read in the normalized order. -/
theorem routed {u : Vertex→Fin n} (inj : Function.Injective u) (tri : Bool) (m : Word)
    (edges : ∀ x y,edge tri m x y=true ↔ Edge u D.labels.1 x y)
    (clique : ∀ x y z : Vertex,x≠y → y≠z → z≠x → Edge u D.labels.1 x y → Edge u D.labels.1 y z → Edge u D.labels.1 z x →
      Faces u (onBlock D.labels.1 Q) x y z)
    (size : (onBlock D.labels.1 Q).card=14) (len : m.length=10)
    (eligible : ∀ k,0<k → k≤m.length → admissible tri (m.take k)=true) (endCheck : full tri m=true) :
    ∃ p : Pose,Finset.univ.image (namedFace p u)=onBlock D.labels.1 Q := by
  obtain ⟨p,matchP⟩ := lookup tri m len eligible endCheck
  exact ⟨p,chosen inj tri m edges clique size p matchP⟩
end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
