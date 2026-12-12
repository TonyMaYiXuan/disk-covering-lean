module

public import DiskCovering.N24.Lower.B16.PhaseAffine
public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Energy.Graph.BoundaryResponse

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseNetwork
open Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur Exact.Certificate.CompactStream
open scoped BigOperators

abbrev V := Fin 70
abbrev Port := Fin 16
abbrev Pairs := Port × Port
abbrev scale : ℕ := 10^18

structure Edge where
  a : V
  b : V
  weight : ℕ
structure Net where
  word : List ℕ
  index : ℕ
  rods : Array Edge
  order : List ℕ

def network {k : Type} [Fintype k] (e : k → V × V) (w : k → ℕ) : Matrix 70 := fun i j =>
  ∑ t, if (e t).1≠(e t).2 then
    (if (e t).1=i ∧ (e t).2=j then w t else 0)+
    (if (e t).1=j ∧ (e t).2=i then w t else 0) else 0

theorem network_cast {k : Type} [Fintype k] (e : k → V × V) (w : k → ℕ) :
    realMatrix (network e w)=edgeNetwork e (fun t => (w t:ℝ)) := by
  funext i j
  unfold realMatrix network edgeNetwork
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> push_cast <;> simp only [zero_add, add_zero]

def points (s : Net) (i : Fin s.rods.size) := ((s.rods[i]).a,(s.rods[i]).b)
def weights (s : Net) (i : Fin s.rods.size) := (s.rods[i]).weight
def initial (s : Net) := network (points s) (weights s)
def result (s : Net) : Matrix 70 := (runIndices s.order (initial s)).getD (fun _ _ => 0)
/-- Evaluate rounded elimination once, before reading individual coefficients. -/
@[noinline] def resultRows (s : Net) : Table :=
  (runIndicesTable (n := 70) s.order (tableOfMatrix (initial s))).getD #[]

theorem result_eq_table (s : Net) : result s = tableView (resultRows s) := by
  unfold result resultRows
  have binding := runIndicesTable_binding (n := 70) s.order (tableOfMatrix (initial s))
  rw [tableView_ofMatrix] at binding
  rw [←binding]
  cases runIndicesTable (n := 70) s.order (tableOfMatrix (initial s)) with
  | none => funext i j; rfl
  | some table => rfl

def port (i : Port) : V := ⟨54+i.val,by omega⟩
def endpoints (q : Pairs) := (port q.1,port q.2)
def conductance (s : Net) (q : Pairs) := if q.1<q.2 then result s (port q.1) (port q.2) else 0

def check (s : Net) := decide (s.word.length=7 ∧ s.rods.size=122 ∧
  (∑ i,weights s i)≤scale ∧ WellFormed (initial s)) &&
  match runIndices s.order (initial s) with
  | none => false
  | some W => let pairs := fun (q : Pairs) =>
                if q.1<q.2 then W (port q.1) (port q.2) else 0
              let out := network endpoints pairs
              decide (∀ i j : V, out i j=W i j)

noncomputable def boundaryEnergy (s : Net) (θ : Port → ℝ) : ℝ :=
  (∑ q : Pairs, (conductance s q:ℝ)*2*(1-Real.cos (2*Real.pi*(θ q.2-θ q.1)))) / (scale:ℝ)

/-- Downward integer elimination on the original rods bounds the common-circle
energy for every possible placement of every free vertex. -/
theorem sound (s : Net) (ok : check s=true) {t : ℝ} (ht : 0≤t) (θ : Port → ℝ) (z : V → Point)
    (hp : ∀ i,z (port i)=Energy.Graph.BoundaryResponse.circlePoint (θ i))
    (hr : ∀ i : Fin s.rods.size,sqDist (z (points s i).1) (z (points s i).2)≤t) :
    boundaryEnergy s θ≤t := by
  obtain ⟨left,rr⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,hm,hw⟩ := of_decide_eq_true left
  change (match runIndices s.order (initial s) with
    | none => false
    | some W => decide (∀ i j : V, network endpoints (fun q : Pairs =>
        if q.1<q.2 then W (port q.1) (port q.2) else 0) i j=W i j))=true at rr
  cases eq : runIndices s.order (initial s) with
  | none => simp [eq] at rr
  | some W =>
    simp only [eq] at rr
    have bound := (runIndices_sound s.order (initial s) W hw eq).2 z
    have accepted : ∀ i j : V, network endpoints (fun q : Pairs =>
        if q.1 < q.2 then W (port q.1) (port q.2) else 0) i j = W i j :=
      of_decide_eq_true rr
    have conductance_eq : conductance s = fun q : Pairs =>
        if q.1 < q.2 then W (port q.1) (port q.2) else 0 := by
      funext q
      unfold conductance result
      rw [eq]
      rfl
    have hW : network endpoints (conductance s) = W := by
      rw [conductance_eq]
      exact funext (fun i => funext (accepted i))
    rw [←hW,network_cast,networkEnergy_edgeNetwork,initial,network_cast,networkEnergy_edgeNetwork] at bound
    have e : weightedEnergy endpoints (fun q => (conductance s q:ℝ)) z =
        ∑ q : Pairs,(conductance s q:ℝ)*2*(1-Real.cos (2*Real.pi*(θ q.2-θ q.1))) := by
      unfold weightedEnergy
      apply Finset.sum_congr rfl
      intro q _
      simp only [endpoints,hp,Energy.Graph.BoundaryResponse.circle_chord,mul_assoc]
    rw [e] at bound
    have ru : weightedEnergy (points s) (fun i => (weights s i:ℝ)) z≤(scale:ℝ)*t := by
      unfold weightedEnergy
      calc
        _ ≤ ∑ i,(weights s i:ℝ)*t := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hr i) (Nat.cast_nonneg _))
        _ = (∑ i,(weights s i:ℝ))*t := (Finset.sum_mul ..).symm
        _ ≤ (scale:ℝ)*t := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ht
    apply (div_le_iff₀ (by positivity : (0:ℝ)<scale)).mpr
    simpa only [mul_comm t (scale:ℝ)] using bound.trans ru

def readVertex : Reader V := fun c => do
  let (i,c) ← readNat c
  if h : i<70 then return (⟨i,h⟩,c) else none

def readEdge : Reader Edge := fun c => do
  let (a,c) ← readVertex c
  let (b,c) ← readVertex c
  let (w,c) ← readNat c
  return (⟨a,b,w⟩,c)

def readNet : Reader Net := fun c => do
  let (w,c) ← readMany readNat 7 c
  let (i,c) ← readNat c
  let (e,c) ← readArray readEdge c
  let (p,c) ← readList readNat c
  return (⟨w,i,e,p⟩,c)

end DiskCovering.N24.Lower.B16.PhaseNetwork
