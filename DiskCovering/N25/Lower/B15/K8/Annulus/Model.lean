module

public import DiskCovering.N25.Lower.B15.K9.Exterior.DataModel
public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedRing

@[expose] public section

/-! Realize each positive star at one and the same original witness. A partial
map may identify centers. Only the distinct sites in a star need be adjacent. -/

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior
open DoubleFan.Balanced (Site Anchor)

inductive Star where
  | empty
  | single (a : Site)
  | edge (a b : Site)
  | triangle (a b c : Site)
  deriving Inhabited

def Star.members : Star → Finset Site
  | .empty => ∅
  | .single a => {a}
  | .edge a b => {a,b}
  | .triangle a b c => {a,b,c}

def Touch {ρ : ℝ} (C : Prepared25 ρ) (i j : Fin C.m) : Prop :=
  i = j ∨ VoronoiAdjacent C.center i j

def Star.Actual {ρ : ℝ} (C : Prepared25 ρ) (label : Site → Fin C.m) : Star → Prop
  | .empty | .single _ => True
  | .edge a b => Touch C (label a) (label b)
  | .triangle a b c => Touch C (label a) (label b) ∧
      Touch C (label b) (label c) ∧ Touch C (label c) (label a)

private theorem commonEdge {ρ : ℝ} (C : Prepared25 ρ) {a b : Fin C.m} (h : Touch C a b) :
    Common C {a,b} := by
  rcases h with rfl | h
  · simpa using K9.Exterior.NineExterior.Common.singleton C a
  · exact K9.Exterior.NineExterior.Common.pair h

theorem Star.common {ρ : ℝ} (C : Prepared25 ρ) (label : Site → Fin C.m)
    (s : Star) (realized : s.Actual C label) : Common C (s.members.image label) := by
  classical
  cases s with
  | empty => simpa [Star.members] using K9.Exterior.NineExterior.Common.empty C
  | single a => simpa [Star.members] using K9.Exterior.NineExterior.Common.singleton C (label a)
  | edge a b => simpa [Star.members] using commonEdge C realized
  | triangle a b c =>
    obtain ⟨h1,h2,h3⟩ := realized
    rcases h1 with ab | ab
    · simpa [Star.members,ab] using commonEdge C h2
    rcases h2 with bc | bc
    · simpa [Star.members,bc] using K9.Exterior.NineExterior.Common.pair ab
    rcases h3 with ca | ca
    · simpa [Star.members,ca,Finset.insert_comm] using K9.Exterior.NineExterior.Common.pair bc
    · simpa [Star.members] using K9.Exterior.NineExterior.Common.triangle ab bc ca

def ownerPair (a : Anchor) : Finset Site := DoubleFan.Balanced.pair a

def validRow {n : Nat} (stars : Array Star) :
    K9.Exterior.NineExterior.Labeling.Vertex 25 n → K9.Exterior.NineExterior.Labeling.Vertex 25 n → Bool
  | .anchor a, .center i => decide (i ∈ ownerPair a)
  | .face f, .center v => decide (v ∈ (stars[f.val]!).members)
  | _, _ => false

def check (entry : Entry) (stars : Array Star) : Bool :=
  decide (stars.size = entry.stars) &&
    (List.finRange entry.edges).all fun e =>
      if 0 < entry.prices e then
        validRow stars (node (entry.ends e).1) (node (entry.ends e).2)
      else true

theorem ofNeighbors {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (entry : Entry) (stars : Array Star) (ok : check entry stars = true)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (label : Site → Fin C.m)
    (owns : ∀ a, ∀ i ∈ ownerPair a,
      DoubleFan.Balanced.HasOwner C (originalIndex C hB m a) (label i))
    (near : ∀ f : Fin entry.stars, (stars[f.val]!).Actual C label) :
    Occurs C hB entry.stress := by
  let L : Labeling C 25 entry.stars := ⟨originalIndex C hB m,label,
    fun f => (stars[f.val]!).members, fun f => Star.common C label _ (near f)⟩
  refine ⟨m,L,rfl,?_⟩
  intro e he
  dsimp only [K9.Exterior.NineExterior.Entry.stress] at he ⊢
  rw [entry.prices_eq] at he
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e (List.mem_finRange e)
  simp only [he,ite_true] at hr
  rw [entry.ends_eq]
  generalize ha : node (entry.ends e).1 = a at hr ⊢
  generalize hb : node (entry.ends e).2 = b at hr ⊢
  cases a <;> cases b <;> simp only [validRow, Bool.false_eq_true, decide_eq_true_eq] at hr
  · exact owns _ _ hr
  · exact hr

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus
