module

public import DiskCovering.N29.Lower.B17.Bridge.Normal

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def Reduced (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  let S := origins D hb
  let T := ownerSlots D hb z
  let c := fun j : Slot => realCell (length (scaled d (ownerAt D hb j)))
  ∃ a : Slot,∃ t : Fin 6,∃ e : Fin 3,∃ E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,∃ ori : Orientation D.labels,
    (∀ f,0<tripleArea d (ori.val f)) ∧ 2≤t.val ∧ t.val≤3 ∧ Fits T a t ∧ Describes S T a t ∧
    e.val=ears S (leftHalf S T a t)+ears S (rightHalf S T a t) ∧
    ∀ A : Tables,validate A t e=true → sourceCompatible A=true →
      (10000000*virtualCost D hb z p a t<(A.jump (c a) (c (finish a t)):ℝ)) ∨
      ∃ rev : Bool,∃ i∈(if rev then leftHalf S T a t else rightHalf S T a t),
        (i∈S ∨ ¬sampleCells (c i) (c (K11.Classification.SeventeenEleven.Ear.Many.next S i))) ∧ 10000000*ordinaryCost E ori i<
          (A.step (decide (i∈S)) (c (src S rev i)) (c (dst S rev i)):ℝ)

theorem reduced (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {z p : Fin n}
    (failure : LocalFailure D hb z p) : Reduced D hb z p := by
  obtain ⟨_,a,t,e,E,ori,pos,lt,ut,fit,wd,ears,run⟩ := failure
  refine ⟨a,t,e,E,ori,pos,lt,ut,fit,wd,ears,?_⟩
  intro A ok ck
  rcases run A ok with h|⟨i,m,wrong⟩|⟨i,m,wrong⟩
  · exact Or.inl h
  · exact Or.inr ⟨true,i,m,exclude_normal D hb M coarse cap E ori pos wd A ck true i m wrong,wrong⟩
  · exact Or.inr ⟨false,i,m,exclude_normal D hb M coarse cap E ori pos wd A ck false i m wrong,wrong⟩

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
