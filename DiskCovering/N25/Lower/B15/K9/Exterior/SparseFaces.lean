module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.K9.Exterior.OriginalStars
public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical BigOperators

abbrev Word := Fin 9 → Nat

def out (i : Fin 15) : Fin 25 := ⟨i.val,by have := i.isLt; omega⟩
def shell (i : Fin 9) : Fin 25 := ⟨15+i.val,by have := i.isLt; omega⟩
def nextOuter (i : Fin 15) : Fin 15 := ⟨(i.val+1)%15,by omega⟩
def nextShell (i : Fin 9) : Fin 9 := ⟨(i.val+1)%9,by omega⟩
def prevShell (i : Fin 9) : Fin 9 := ⟨(i.val+8)%9,by omega⟩
def rimAt (n : Nat) : Fin 9 := ⟨n%9,by omega⟩
def fanPrefix (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => fanPrefix w n+w (rimAt n)
def fanStart (w : Word) (i : Fin 9) : Fin 15 :=
  ⟨fanPrefix w i.val%15,by omega⟩
def fanEnd (w : Word) (i : Fin 9) : Fin 15 :=
  ⟨((fanStart w i).val+w i)%15,by omega⟩

inductive Kind where
  | isolated (v : Fin 25)
  | adjacentOwners (i : Fin 15)
  | outside (j : Fin 9)
  | unitStep (j : Fin 9)
  | physical (a b c : Fin 25)
  | central (a b c : Fin 10)
  deriving DecidableEq, Repr, Inhabited

def inner (i : Fin 10) : Fin 25 := ⟨15+i.val,by have := i.isLt; omega⟩

def Kind.exterior : Kind → Bool
  | .central _ _ _ | .physical _ _ _ => false
  | _ => true

def members (w : Word) : Kind → Finset (Fin 25)
  | .isolated v => {v}
  | .adjacentOwners i => {out i,out (nextOuter i)}
  | .outside j => {out (fanEnd w j),shell j,shell (nextShell j)}
  | .unitStep j => if w j = 1 then {out (fanStart w j),out (fanEnd w j),shell j} else ∅
  | .physical a b c => {a,b,c}
  | .central a b c => {inner a,inner b,inner c}

/-- The target labels are the distinct original sites. The same outside
faces bind the ordered shells and the last owner in each fan. -/
structure SparseOriginal {ρ : ℝ} (C : Prepared25 ρ) (w : Word) where
  site : Fin 25 ↪ Fin C.m
  boundary : Data C.center C.centralBlock
  edge : Fin 9 → Fin boundary.size
  original : ∀ j, (boundary.outsideFace (edge j)).val =
    {site (out (fanEnd w j)),site (shell j),site (shell (nextShell j))}
  ownerIndex : Fin 15 → Fin C.boundary.count
  owner : ∀ i, C.boundary.owner (ownerIndex i) = site (out i)
  count : C.boundary.count = 15
  order : ∃ m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15, ∀ i, (ownerIndex i).val = m.index i.val

theorem SparseOriginal.owner_adj {ρ : ℝ} {C : Prepared25 ρ} {w : Word}
    (T : SparseOriginal C w) (i : Fin 15) :
    VoronoiAdjacent C.center (T.site (out i)) (T.site (out (nextOuter i))) := by
  have step (j k : Fin 15) (hj : C.boundary.next (T.ownerIndex j) = T.ownerIndex k) :
      VoronoiAdjacent C.center (T.site (out j)) (T.site (out k)) := by
    have hh : VoronoiAdjacent C.center (C.boundary.owner (T.ownerIndex j))
        (C.boundary.owner (C.boundary.next (T.ownerIndex j))) :=
      C.boundary_step_adjacent _
    simpa only [hj,T.owner] using hh
  obtain ⟨m,hm⟩ := T.order
  have hn : C.boundary.next (T.ownerIndex i) = T.ownerIndex (nextOuter i) ∨
      C.boundary.next (T.ownerIndex (nextOuter i)) = T.ownerIndex i := by
    cases hr : m.reversed
    · left
      apply Fin.ext
      change ((T.ownerIndex i).val+1)%C.boundary.count = (T.ownerIndex (nextOuter i)).val
      simp only [T.count,hm]
      have := i.isLt
      have := m.shift.isLt
      simp [DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,nextOuter,hr]; omega
    · right
      apply Fin.ext
      change ((T.ownerIndex (nextOuter i)).val+1)%C.boundary.count = (T.ownerIndex i).val
      simp only [T.count,hm]
      have := i.isLt
      have := m.shift.isLt
      simp [DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,nextOuter,hr]; omega
  exact hn.elim (step _ _) (fun h => (step _ _ h).symm)

private theorem face_adj {ρ : ℝ} {C : Prepared25 ρ} (f : VoronoiFace C.center)
    {u v : Fin C.m} (hne : u ≠ v) (hu : u ∈ f.val) (hv : v ∈ f.val) :
    VoronoiAdjacent C.center u v :=
  ⟨hne,f.witness,f.witness_mem C.general_position.no_three u hu,
    f.witness_mem C.general_position.no_three v hv⟩

def SparseOriginal.Available {ρ : ℝ} {C : Prepared25 ρ} {w : Word}
    (T : SparseOriginal C w) : Kind → Prop
  | .physical a b c => Common C {T.site a,T.site b,T.site c}
  | .central a b c => Common C {T.site (inner a),T.site (inner b),T.site (inner c)}
  | _ => True

theorem SparseOriginal.available_exterior {ρ : ℝ} {C : Prepared25 ρ} {w : Word}
    (T : SparseOriginal C w) (k : Kind) (_h : k.exterior = true) : T.Available k := by
  cases k <;> trivial

theorem SparseOriginal.realizes {ρ : ℝ} {C : Prepared25 ρ} {w : Word}
    (T : SparseOriginal C w)
    (seam : ∀ j, fanEnd w (prevShell j) = fanStart w j)
    (k : Kind) (hk : T.Available k) : Common C ((members w k).image T.site) := by
  cases k with
  | isolated v => simpa [members] using Common.singleton C (T.site v)
  | adjacentOwners i => simpa [members] using Common.pair (T.owner_adj i)
  | outside j =>
    simpa [members,T.original] using Common.face C (T.boundary.outsideFace (T.edge j))
  | physical a b c => simpa [members, SparseOriginal.Available] using hk
  | central a b c => simpa [members, SparseOriginal.Available] using hk
  | unitStep j =>
    by_cases hj : w j = 1
    · have he : fanEnd w j = nextOuter (fanStart w j) := by
        apply Fin.ext
        simp [fanEnd,nextOuter,hj]
      have hp : nextShell (prevShell j) = j := by
        apply Fin.ext
        have := j.isLt
        change ((j.val+8)%9+1)%9 = j.val
        omega
      have distinct (a : Fin 15) : T.site (out a) ≠ T.site (shell j) := by
        apply T.site.injective.ne
        intro h
        have bad := congrArg Fin.val h
        change a.val = 15+j.val at bad
        have := a.isLt
        omega
      have before : VoronoiAdjacent C.center (T.site (out (fanStart w j))) (T.site (shell j)) := by
        apply face_adj (T.boundary.outsideFace (T.edge (prevShell j))) (distinct _)
        · simp [T.original,seam]
        · simp [T.original,hp]
      have after : VoronoiAdjacent C.center (T.site (out (fanEnd w j))) (T.site (shell j)) := by
        apply face_adj (T.boundary.outsideFace (T.edge j)) (distinct _) <;> simp [T.original]
      have boundary := T.owner_adj (fanStart w j)
      rw [← he] at boundary
      simpa [members,hj] using Common.triangle boundary after before.symm
    · simpa [members,hj] using Common.empty C

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
