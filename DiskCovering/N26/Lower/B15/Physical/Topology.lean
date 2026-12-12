module

public import DiskCovering.N26.Lower.Residual.FanTopology
public import DiskCovering.N26.Lower.B15.Physical.BoundaryFloor

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical
open DiskCovering.N26.Lower.Residual (Embedding FanPacket OriginalNode endpoints faceEdges orientPair pinEdges readFanAt siteEdges)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Exact.Kernels.AreaPrice DiskCovering.Geometry.UnitDiskVoronoi

open DiskCovering.N26.Lower.Residual.FanTopology (Label Face Faces)

def ring (f : ℕ → Label) : List (Label × Label) :=
  (List.range 15).map fun i => (f i,f ((i+1)%15))

def address (t : Faces) {n : ℕ} (i : Fin n) : Label :=
  if i.val<t.length then .witness i.val else
  if i.val<t.length+15 then .pin (i.val-t.length) else .site (i.val-t.length-15)

def allowed (t : Faces) : Label → Label → Bool
  | .pin i,.site j => decide (i<15 ∧ (j=i ∨ j=(i+1)%15))
  | .witness i,.site j => match t[i]? with
    | none => false
    | some f => decide (j=f.a ∨ j=f.b ∨ j=f.c)
  | _,_ => false

def expected {n : ℕ} (t : Faces) : Charge n → Bool
  | .rod i j => allowed t (address t i) (address t j)
  | .pinUnit i _ => match address t i with
    | .pin k => decide (k<15)
    | _ => false
  | .allFaces | .remainingFaces => true

def agrees {n : ℕ} (t : Faces) (p : FanPacket n) : Bool :=
  decide ((p.source.pins.map (endpoints (address t)))=ring Label.pin ∧
    (p.source.owners.map (endpoints (address t)))=ring Label.site ∧
    (p.source.selected.map (endpoints (address t)))=t.flatMap DiskCovering.N26.Lower.Residual.FanTopology.Face.edges ∧
    p.source.totalCount=35 ∧ p.source.remainingCount=35-t.length) &&
  p.prices.all (fun e => expected t e.2)

def boundTo (n : ℕ) (t : Faces) (code : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse code (readFanAt 35 n) with
  | some p => agrees t p
  | none => false

open scoped Classical
noncomputable section

structure Realization {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (t : Faces) where
  reverse : Bool
  node : Label → OriginalNode D
  used : Finset D.Face
  card : used.card=t.length
  pins : ((ring Label.pin).map (orientPair reverse ∘ endpoints node)).Perm (pinEdges D)
  owners : ((ring Label.site).map (orientPair reverse ∘ endpoints node)).Perm
    (siteEdges D (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary))
  triangles : ((t.flatMap DiskCovering.N26.Lower.Residual.FanTopology.Face.edges).map (orientPair reverse ∘ endpoints node)).Perm (faceEdges D used)
  pinNode : ∀ i<15, ∃ k, node (.pin i)=.pin k
  rods : ∀ i j, allowed t i j=true → DiskCovering.N26.Lower.Residual.OriginalNode.Incidence D (node i) (node j)

namespace Realization

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {t : Faces} (T : Realization D t)

theorem embedding_with_nodes {n : ℕ} (p : FanPacket n) (hp : agrees t p=true) (hb : D.B=15) :
    ∃ E : Embedding D p, E.reverse=T.reverse ∧ E.node=T.node ∘ address t := by
  obtain ⟨hgeo,hp⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨hpin,hown,hsel,ht,hr⟩ := of_decide_eq_true hgeo
  let f : Fin n → OriginalNode D := T.node ∘ address t
  have compose (e : Fin n × Fin n) :
      (orientPair T.reverse ∘ endpoints f) e =
      ((orientPair T.reverse ∘ endpoints T.node) ∘ endpoints (address t)) e := rfl
  have bind {xs : List (Fin n × Fin n)} {ys : List (Label × Label)}
      (h : xs.map (endpoints (address t))=ys) :
      xs.map (orientPair T.reverse ∘ endpoints f) = ys.map (orientPair T.reverse ∘ endpoints T.node) := by
    rw [←h,List.map_map]
    rfl
  refine ⟨{reverse := T.reverse,node := f,faces := T.used,pins := ?_,owners := ?_,selected := ?_,
           total := ?_,remaining := ?_,incident := ?_}, rfl, rfl⟩
  · rw [bind hpin]; exact T.pins
  · rw [bind hown]; exact T.owners
  · rw [bind hsel]; exact T.triangles
  · rw [ht,hb]
  · rw [hr,hb,T.card]
  · intro e he
    have rule := List.all_eq_true.mp hp e he
    cases hc : e.2 with
    | rod i j =>
      rw [hc] at rule
      exact Or.inl (T.rods _ _ rule)
    | pinUnit i negative =>
      rw [hc] at rule
      cases ha : address t i with
      | pin k =>
        have hk : k<15 := of_decide_eq_true (by simpa only [expected,ha] using rule)
        simpa [f,ha] using T.pinNode k hk
      | site k => simp [expected,ha] at rule
      | witness k => simp [expected,ha] at rule
    | allFaces | remainingFaces => trivial

include T in
theorem embedding {n : ℕ} (p : FanPacket n) (hp : agrees t p=true) (hb : D.B=15) :
    Nonempty (Embedding D p) := by
  obtain ⟨E,_,_⟩ := T.embedding_with_nodes p hp hb
  exact ⟨E⟩

end Realization
end
end DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical
