module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Energy
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior

open Classification DoubleFan

def node {stars : Nat} (v : Fin (15+(25+stars))) : Labeling.Vertex 25 stars :=
  if h : v.val < 15 then .anchor ⟨v.val,h⟩
  else if j : v.val < 40 then .center ⟨v.val-15,by omega⟩
  else .face ⟨v.val-40,by have := v.isLt; omega⟩

@[simp] theorem node_anchor {stars : Nat} (i : Fin 15) :
    node (Fin.castAdd (25+stars) i) = .anchor i := by
  simp only [node,Fin.val_castAdd,i.isLt,dite_eq_left]

structure Stress (stars edges : Nat) where
  response : RationalHarmonicCertificate.Certificate 15 (25+stars) edges 105
  phases : Fin 105 → PhasePair
  tree : PhaseGram.Tree

def Stress.check {stars edges : Nat} (S : Stress stars edges) : Bool :=
  phaseCheck S.response S.phases S.tree

def originalIndex {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15)
    (m : BoundaryPhase.CyclicMap 15) (i : Fin 15) : Fin C.boundary.count :=
  Fin.cast hB.symm ⟨m.index i.val,m.index_lt i.val⟩

/-- Geometry supplies only the literal positive rods. Changing the cut or
reflecting it moves all fifteen switches by the same boundary frame. -/
def Occurs {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15)
    {stars edges : Nat} (S : Stress stars edges) : Prop :=
  ∃ (m : BoundaryPhase.CyclicMap 15) (L : Labeling C 25 stars),
    L.anchorIndex = originalIndex C hB m ∧ ∀ e, 0 < S.response.weights e →
      L.incidence (node (S.response.edges e).1) (node (S.response.edges e).2)

theorem occurs_of_targets {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15)
    {stars edges : Nat} (S : Stress stars edges) (m : BoundaryPhase.CyclicMap 15)
    (site : Fin 25 → Fin C.m) (legs : Fin stars → Finset (Fin 25))
    (target : Fin stars → Finset (Fin C.m)) (actual : ∀ f, Common C (target f))
    (maps : ∀ f v, v ∈ legs f → site v ∈ target f)
    (rows : ∀ e, 0 < S.response.weights e →
      OwnerFaceRod.Incidence
        (fun i v => site v = C.boundary.owner (originalIndex C hB m i) ∨
          site v = C.boundary.owner (C.boundary.next (originalIndex C hB m i)))
        (fun f v => v ∈ legs f)
        (node (S.response.edges e).1) (node (S.response.edges e).2)) :
    Occurs C hB S := by
  let L : Labeling C 25 stars :=
    ⟨originalIndex C hB m,site,legs,fun f => Common.transport site (legs f) (actual f) (maps f)⟩
  exact ⟨m,L,rfl,rows⟩

theorem original_gaps {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15)
    (m : BoundaryPhase.CyclicMap 15) (i : Fin 15) :
    0 ≤ PhaseGram.trueGap (fun a : Fin 15 => m.turn C.boundary.normalizedTurn a.val) i ∧
    PhaseGram.trueGap (fun a : Fin 15 => m.turn C.boundary.normalizedTurn a.val) i ≤
      (PhaseGram.cap : ℝ) := by
  let t := C.boundary.normalizedTurn
  have ht : t 15=t 0+1 := by
    dsimp [t]
    rw [C.boundary.normalizedTurn_outside (le_of_eq hB),C.boundary.normalizedTurn_zero,zero_add]
  let j : Fin C.boundary.count := Fin.cast hB.symm ⟨m.gapIndex i,m.gapIndex_lt i⟩
  have he : PhaseGram.trueGap (fun a : Fin 15 => m.turn t a.val) i =
      m.turn t (i.val+1)-m.turn t i.val := by
    by_cases h : i=14
    · subst i
      change (m.turn t 0-m.turn t 14)+1=m.turn t 15-m.turn t 14
      rw [m.turn_period t]
      ring
    · have hlt : i.val+1<15 := by
        have := i.isLt
        have hn : i.val≠14 := fun q => h (Fin.ext q)
        omega
      have hi : (i+1).val=i.val+1 := by
        change (i.val+1)%15=i.val+1
        exact Nat.mod_eq_of_lt hlt
      simp [PhaseGram.trueGap,h,hi]
  rw [he,m.turn_step t ht]
  have hj : t (m.gapIndex i+1)-t (m.gapIndex i)=C.boundary.normalizedGap j := by
    change _ = (if m.gapIndex i+1<C.boundary.count then t (m.gapIndex i+1)
      else 1)-t (m.gapIndex i)
    by_cases h : m.gapIndex i+1<C.boundary.count
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact congrArg (fun y => y-t (m.gapIndex i))
        (C.boundary.normalizedTurn_outside (Nat.le_of_not_gt h))
  rw [hj]
  refine ⟨(C.boundary.normalizedGap_pos _).le,?_⟩
  rw [C.boundary.normalizedGap_eq]
  exact (C.gap_lt_cap _).le

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 15}
    {stars edges : Nat} {S : Stress stars edges}
    (pairs : S.response.pairs = DoubleFan.pair) (checked : S.check = true)
    (which : Occurs C hB S) : False := by
  obtain ⟨m,L,indices,rows⟩ := which
  let t := C.boundary.normalizedTurn
  let frame := fun q : Point => m.frame t (C.boundary.normalizedPoint q)
  let u : Fin 15 → ℝ := fun i => m.turn t i.val
  let z := fun v : Fin (15+(25+stars)) => frame (L.point (node v))
  have ha (i : Fin 15) : z (Fin.castAdd (25+stars) i) = Energy.BoundaryResponse.circlePoint (u i) := by
    simp only [z,node_anchor,Labeling.point,indices,originalIndex,frame,
      C.boundary.normalizedPoint_switch,Fin.val_cast]
    exact m.frame_point t i.val
  have hr (e : Fin edges) (he : 0 < S.response.weights e) :
      sqDist (z (S.response.edges e).1) (z (S.response.edges e).2) ≤ ρ^2 := by
    dsimp only [z,frame]
    rw [m.frame_sqDist,C.boundary.normalizedPoint_sqDist]
    exact L.rod_sq_le (rows e he)
  have hl := lower_of_positive_rods S.response S.phases S.tree pairs checked u z
    (ρ^2) ha (original_gaps C hB m) hr
  have hsize := C.radius_lt.trans radius_lt_upper
  have hρ := C.cover.1
  have hp := mul_pos (sub_pos.mpr hsize)
    (show 0 < (23914631173811/100000000000000 : ℝ) + ρ by linarith)
  norm_num [PhaseGram.floorSquared] at hl
  nlinarith only [hl,hp]

end DiskCovering.N25.B15.NineExterior
