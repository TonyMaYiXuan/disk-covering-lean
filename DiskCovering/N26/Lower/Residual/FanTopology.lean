module

public import DiskCovering.N26.Lower.Residual.OriginalEmbedding

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.FanTopology
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Exact.Kernels.AreaPrice DiskCovering.Geometry.UnitDiskVoronoi

/-- Integer addresses distinguish a true face witness from any of its three
sites, also for an attachment that revisits a previously used site. -/
inductive Label where
  | pin (index : ℕ)
  | site (index : ℕ)
  | witness (index : ℕ)
  deriving Inhabited,DecidableEq

structure Face where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving Inhabited,DecidableEq

abbrev Faces := List Face

def Face.edges (f : Face) : List (Label × Label) :=
  [(.site f.a,.site f.b),(.site f.b,.site f.c),(.site f.c,.site f.a)]

def ring (f : ℕ → Label) : List (Label × Label) :=
  (List.range 14).map fun i => (f i,f ((i+1)%14))

def address (t : Faces) {n : ℕ} (i : Fin n) : Label :=
  if i.val<t.length then .witness i.val else
  if i.val<t.length+14 then .pin (i.val-t.length) else .site (i.val-t.length-14)

def allowed (t : Faces) : Label → Label → Bool
  | .pin i,.site j => decide (i<14 ∧ (j=i ∨ j=(i+1)%14))
  | .witness i,.site j => match t[i]? with
    | none => false
    | some f => decide (j=f.a ∨ j=f.b ∨ j=f.c)
  | _,_ => false

def expected {n : ℕ} (t : Faces) : Charge n → Bool
  | .rod i j => allowed t (address t i) (address t j)
  | .pinUnit i _ => match address t i with
    | .pin k => decide (k<14)
    | _ => false
  | .allFaces | .remainingFaces => true

def agrees {n : ℕ} (t : Faces) (p : FanPacket n) : Bool :=
  decide ((p.source.pins.map (endpoints (address t)))=ring Label.pin ∧
    (p.source.owners.map (endpoints (address t)))=ring Label.site ∧
    (p.source.selected.map (endpoints (address t)))=t.flatMap Face.edges ∧
    p.source.totalCount=36 ∧ p.source.remainingCount=36-t.length) &&
  p.prices.all (fun e => expected t e.2)

def boundTo (n : ℕ) (t : Faces) (code : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse code (readFan n) with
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
  triangles : ((t.flatMap Face.edges).map (orientPair reverse ∘ endpoints node)).Perm (faceEdges D used)
  pinNode : ∀ i<14, ∃ k, node (.pin i)=.pin k
  rods : ∀ i j, allowed t i j=true → DiskCovering.N26.Lower.Residual.OriginalNode.Incidence D (node i) (node j)

namespace Realization

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {t : Faces} (T : Realization D t)

include T in
theorem embedding {n : ℕ} (p : FanPacket n) (hp : agrees t p=true) (hb : D.B=14) :
    Nonempty (Embedding D p) := by
  unfold agrees at hp
  obtain ⟨hgeo,hp⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨hpin,hown,hsel,ht,hr⟩ := of_decide_eq_true hgeo
  let f : Fin n → OriginalNode D := T.node ∘ address t
  have bind {xs : List (Fin n × Fin n)} {ys : List (Label × Label)}
      (h : xs.map (endpoints (address t))=ys) :
      xs.map (orientPair T.reverse ∘ endpoints f) = ys.map (orientPair T.reverse ∘ endpoints T.node) := by
    rw [←h,List.map_map]
    rfl
  refine ⟨{reverse := T.reverse,node := f,faces := T.used,pins := ?_,owners := ?_,selected := ?_,
           total := ?_,remaining := ?_,incident := ?_}⟩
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
        have hk : k<14 := of_decide_eq_true (by simpa only [expected,ha] using rule)
        simpa [f,ha] using T.pinNode k hk
      | site k => simp [expected,ha] at rule
      | witness k => simp [expected,ha] at rule
    | allFaces | remainingFaces => trivial

include T in
theorem excludes {n : ℕ} {code : Exact.Certificate.CompactStream.Payload} (ok : checkFan n code=true)
    (same : boundTo n t code=true) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False := by
  obtain ⟨p,hp,hcheck⟩ := fan_sound ok
  have sig' : agrees t p=true := by simpa [boundTo,hp] using same
  obtain ⟨e⟩ := T.embedding p sig' hb
  exact e.excludes hm cap hb hcheck

end Realization
end
end DiskCovering.N26.Lower.Residual.FanTopology
