module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Energy
public import DiskCovering.N30.Lower.Classification.ThreeFan.Domain

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open Geometry.Basic (vsmul)

open TwoFan.Prices
open TwoFan.Prices.Radial (Q L M load group repeated next apertureCap usableCap extraRate)
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

structure Move where
  node : Fin 34→Fin 34
  edge : Fin 57→Fin 57
  angle : Data 9
  inverseAnchor : Fin 9→Fin 9

def Move.Valid (T : Move) : Prop :=
  T.angle.Valid ∧ (∀ i,T.inverseAnchor (T.angle.anchor i)=i) ∧ (∀ i,T.angle.anchor (T.inverseAnchor i)=i) ∧
    (∀ i,T.node (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i)=DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode (T.angle.anchor i)) ∧
    ∀ e,(T.node (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).1,T.node (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).2)=DiskCovering.N30.Lower.Classification.ThreeFan.rod (T.edge e)
instance (T : Move) : Decidable T.Valid := by unfold Move.Valid;infer_instance

def ownerSwap (T : Move) (r : Fin 10) : Fin 9≃Fin 9 :=
  if T.angle.reverse ∧ r≠0 then Equiv.swap (repeated r) (next (repeated r)) else Equiv.refl _

def owner (T : Move) (r : Fin 10) (j : Fin 9) := ownerSwap T r (T.angle.anchor j)

def Fits (T : Move) (B raw : Box) : Prop :=
    required B.role=required raw.role ∧
    (∀ j,low B j=low raw (owner T raw.role j) ∧ high B j=high raw (owner T raw.role j)) ∧
    (∀ j,gapCap B j=gapCap raw (T.angle.gap j)) ∧
    (∀ j,owner T raw.role (group B.role j)=group raw.role (T.angle.anchor j)) ∧
    (B.role≠0 → raw.role≠0 ∧ T.angle.gap (repeated B.role)=repeated raw.role ∧
      ((T.angle.anchor (repeated B.role)=repeated raw.role ∧
        T.angle.anchor (next (repeated B.role))=next (repeated raw.role)) ∨
       (T.angle.anchor (repeated B.role)=next (repeated raw.role) ∧
        T.angle.anchor (next (repeated B.role))=repeated raw.role)))
instance (T : Move) (B raw : Box) : Decidable (Fits T B raw) := by unfold Fits;infer_instance

noncomputable section

def Inside (S : DiskCovering.N30.Lower.Classification.ThreeFan.Metric) (B : Box) : Prop :=
  S.r=B.role ∧ (∀ i,(low B i:ℝ)≤S.a i ∧ S.a i≤(high B i:ℝ)) ∧
    (required B.role:ℝ)≤(∑ i,S.a i) ∧ ∀ i,S.g i≤(gapCap B i:ℝ)

theorem transported (S : DiskCovering.N30.Lower.Classification.ThreeFan.Metric) (raw : Box) (hin : Inside S raw) (T : Move)
    (hT : T.Valid) (c : Chart) (fit : Fits T c.box raw)
    (hg : Geometry c.box) (hc : AngularValid c) (hp : PriceValid c) : False := by
  obtain ⟨role,ranges,payment,steps⟩:=hin
  obtain ⟨req,mapped,caps,owners,same⟩:=fit
  let A:=T.angle
  let E : Fin 9≃Fin 9 := ⟨A.anchor,T.inverseAnchor,hT.2.1,hT.2.2.1⟩
  let t := fun i=>S.t (A.anchor i)
  let g := fun i=>S.g (A.gap i)
  let a := fun i=>S.a (owner T raw.role i)
  let z := fun i=>reflect A.reverse (S.z (T.node i))
  let phase:=(A.sign:ℝ)*(S.phase+anglePrefix S.g A.base)
  apply chart_excluded c hg hc hp z phase g a t
  · intro i;rw [caps];exact steps _
  · exact (A.sum_gap hT.1 S.g).trans S.wind
  · intro i;rw [(mapped i).1,(mapped i).2];exact ranges _
  · rw [req]
    have sm : ∑ i,a i=∑ j,S.a j:=Equiv.sum_comp (E.trans (ownerSwap T raw.role)) S.a
    rwa [sm]
  · intro i
    change load (S.a (owner T raw.role (group c.box.role i)))≤S.t (A.anchor i)
    rw [owners,←role]
    exact S.excess _
  · intro nz
    obtain ⟨actual,gap,ends⟩:=same nz
    have original := S.pair (fun e => actual (role.symm.trans e))
    rw [role] at original
    change (extraRate:ℝ)*(S.g (A.gap (repeated c.box.role)))^2≤
      S.t (A.anchor (repeated c.box.role))-load (S.a (owner T raw.role (group c.box.role (repeated c.box.role))))+
      (S.t (A.anchor (next (repeated c.box.role)))-load (S.a (owner T raw.role (group c.box.role (next (repeated c.box.role))))))
    rw [gap,owners,owners]
    rcases ends with ⟨u,v⟩|⟨u,v⟩
    · rwa [u,v]
    · rw [u,v]; linarith only [original]
  · intro i
    have h:=S.anchors (A.anchor i)
    have e : T.node (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i)=DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode (A.anchor i):=hT.2.2.2.1 i
    have sc (p : Point) (d : ℝ) : reflect A.reverse (vsmul d p)=vsmul d (reflect A.reverse p) := by
      cases A.reverse <;> simp [reflect,vsmul]
    change reflect A.reverse (S.z (T.node (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i)))=_
    rw [e,h]
    change reflect A.reverse (vsmul _ (circle _))=vsmul _ (circle _)
    rw [sc,circle_transport A hT.1 S.g S.wind]
  · intro e
    have h := hT.2.2.2.2 e
    have h₁ : T.node (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).1 = (DiskCovering.N30.Lower.Classification.ThreeFan.rod (T.edge e)).1 := congrArg Prod.fst h
    have h₂ : T.node (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).2 = (DiskCovering.N30.Lower.Classification.ThreeFan.rod (T.edge e)).2 := congrArg Prod.snd h
    change sqDist (reflect A.reverse _) (reflect A.reverse _)≤1
    rw [sqDist_reflect,h₁,h₂]
    exact S.rods _

end
end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
