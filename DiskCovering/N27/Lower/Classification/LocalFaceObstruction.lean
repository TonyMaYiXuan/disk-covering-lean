module

public import DiskCovering.N27.Lower.Classification.FiniteFaceTransport
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! Small finite obstructions backed by actual common faces.  A stored
triangle is required to be a genuine three-clique of the same injective
physical vertex map.  The obstruction is either a nonempty closed face
family or a four-cycle cut containing at least two other actual sites.
No degree or planarity claim about a partial graph enters this checker. -/
namespace DiskCovering.N27.Lower.Classification.LocalFaceObstruction
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Circle.QuadrilateralRegion
set_option maxHeartbeats 0

structure Certificate where
  count : ℕ
  triangle : Fin count → Fin 3 → Fin 27
  boundary : Option (Fin 4 → Fin 27)

def Certificate.face (c : Certificate) (i : Fin c.count) : Finset (Fin 27) :=
  {c.triangle i 0,c.triangle i 1,c.triangle i 2}

def Certificate.pairCount (c : Certificate) (a b : Fin 27) : ℕ :=
  (Finset.univ.filter (fun i : Fin c.count => a∈c.face i ∧ b∈c.face i)).card

def Certificate.boundaryCheck (c : Certificate) : Bool :=
  match c.boundary with
  | none => decide (0<c.count ∧ ∀ a b : Fin 27,a≠b → c.pairCount a b≠1)
  | some v => decide (Function.Injective v ∧
      (∀ j : Fin 4,∃ f : Fin c.count,v j∈c.face f ∧
        v (finRotate 4 j)∈c.face f) ∧
      (∀ a b : Fin 27,a≠b → c.pairCount a b=1 →
        s(a,b)∈edges (v 0) (v 1) (v 2) (v 3)) ∧
      2≤((Finset.univ.biUnion c.face)\{v 0,v 1,v 2,v 3}).card)

def Certificate.check (c : Certificate) : Bool :=
  decide ((∀ f,Function.Injective (c.triangle f)) ∧ Function.Injective c.face) &&
    c.boundaryCheck

def Certificate.supported (c : Certificate) (graph : Fin 27 → Fin 27 → Bool) : Bool :=
  decide (∀ f a b,a≠b → graph (c.triangle f a) (c.triangle f b)=true)

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem Certificate.excluded (c : Certificate) (hc : c.check=true)
    (vertex : Fin 27 → Fin C.siteCount) (hinj : Function.Injective vertex)
    (hadj : ∀ f a b,a≠b →
      VoronoiAdjacent C.centers (vertex (c.triangle f a)) (vertex (c.triangle f b))) : False := by
  obtain ⟨ht,hf⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  let I := DiskCovering.N27.Lower.Classification.FaceRealization.ofTriples C vertex hinj c.triangle ht hf hadj
  have hb := (Bool.and_eq_true_iff.mp hc).2
  cases he : c.boundary with
  | none =>
    rw [Certificate.boundaryCheck,he] at hb
    obtain ⟨hpos,hclosed⟩ := of_decide_eq_true hb
    exact I.reject_closed_faces Finset.univ
      ⟨⟨0,hpos⟩,Finset.mem_univ _⟩ hclosed
  | some v =>
    rw [Certificate.boundaryCheck,he] at hb
    obtain ⟨hv,hedges,hcut,hinner⟩ := of_decide_eq_true hb
    exact I.reject_four_cycle_cut Finset.univ (v 0) (v 1) (v 2) (v 3)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
      (hedges 0) (hedges 1) (hedges 2) (hedges 3) hcut hinner

theorem Certificate.excluded_of_graph (c : Certificate) (hc : c.check=true)
    (graph : Fin 27 → Fin 27 → Bool) (hs : c.supported graph=true)
    (vertex : Fin 27 → Fin C.siteCount) (hinj : Function.Injective vertex)
    (hadj : ∀ a b,graph a b=true → VoronoiAdjacent C.centers (vertex a) (vertex b)) : False :=
  c.excluded C hc vertex hinj (fun f a b hab => hadj _ _ (of_decide_eq_true hs f a b hab))

end
end DiskCovering.N27.Lower.Classification.LocalFaceObstruction
