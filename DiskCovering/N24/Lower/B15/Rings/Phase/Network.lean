module

public import DiskCovering.N24.Lower.B16.PhaseNetwork
public import DiskCovering.N24.Lower.B15.Rings.Phase.Affine
public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Energy.Graph.BoundaryResponse
public import DiskCovering.N24.Lower.B15.SchurReplay

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork
open Energy.Graph (weightedEnergy)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur Exact.Certificate.CompactStream
open scoped BigOperators

export B16.PhaseNetwork (V scale Edge Net network network_cast points weights initial result readEdge)
abbrev Port := Fin 15
abbrev Pairs := Port × Port

def port (i : Port) : V := ⟨55+i.val,by omega⟩
def endpoints (q : Pairs) := (port q.1,port q.2)
def conductance (s : Net) (q : Pairs) := if q.1<q.2 then result s (port q.1) (port q.2) else 0

def check (s : Net) := decide (s.word.length=8 ∧ s.rods.size=123 ∧
  (∑ i,weights s i)≤scale ∧ WellFormed (initial s)) &&
  match runIndices s.order (initial s) with
  | none => false
  | some W => let pairs := fun (q : Pairs) =>
                if q.1<q.2 then W (port q.1) (port q.2) else 0
              let out := network endpoints pairs
              decide (∀ i j : V, out i j=W i j)

def initialRows (s : Net) : DiskCovering.N24.Lower.B15.SchurReplay.Rows 70 :=
  DiskCovering.N24.Lower.B15.SchurReplay.network (points s) (weights s)

theorem initialRows_view (s : Net) : DiskCovering.N24.Lower.B15.SchurReplay.view (initialRows s) = initial s := by
  funext i j
  rw [initialRows, DiskCovering.N24.Lower.B15.SchurReplay.view_network, initial, network]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (points s e).1 = (points s e).2 <;> simp [h]

private def portPair (i : Fin 225) : Pairs :=
  (⟨i.val / 15, by have := i.isLt; omega⟩, ⟨i.val % 15, by omega⟩)

private def pairIndex (p : Pairs) : Fin 225 :=
  ⟨15 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

private def pairEquiv : Fin 225 ≃ Pairs where
  toFun := portPair
  invFun := pairIndex
  left_inv i := by
    apply Fin.ext
    exact Nat.div_add_mod i.val 15
  right_inv p := by
    rcases p with ⟨a,b⟩
    apply Prod.ext <;> apply Fin.ext
    · change (15 * a.val + b.val) / 15 = a.val
      have := b.isLt
      omega
    · change (15 * a.val + b.val) % 15 = b.val
      have := b.isLt
      omega

def portWeights (W : Matrix 70) (q : Pairs) : Nat :=
  if q.1 < q.2 then W (port q.1) (port q.2) else 0

@[no_expose] def boundaryRows (W : DiskCovering.N24.Lower.B15.SchurReplay.Rows 70) : DiskCovering.N24.Lower.B15.SchurReplay.Rows 70 :=
  DiskCovering.N24.Lower.B15.SchurReplay.network (fun i => endpoints (portPair i))
    (fun i => portWeights (DiskCovering.N24.Lower.B15.SchurReplay.view W) (portPair i))

private theorem boundaryRows_view (W : DiskCovering.N24.Lower.B15.SchurReplay.Rows 70) :
    DiskCovering.N24.Lower.B15.SchurReplay.view (boundaryRows W) = network endpoints (portWeights (DiskCovering.N24.Lower.B15.SchurReplay.view W)) := by
  funext i j
  rw [boundaryRows, DiskCovering.N24.Lower.B15.SchurReplay.view_network, network]
  apply Fintype.sum_equiv pairEquiv
  intro k
  rw [show pairEquiv k = portPair k from rfl]
  change (if (endpoints (portPair k)).1 = (endpoints (portPair k)).2 then 0 else _) =
    (if (endpoints (portPair k)).1 ≠ (endpoints (portPair k)).2 then _ else 0)
  by_cases h : (endpoints (portPair k)).1 = (endpoints (portPair k)).2 <;> simp [h]

@[noinline] def checkRows (s : Net) (A : DiskCovering.N24.Lower.B15.SchurReplay.Rows 70)
    (out : Option (DiskCovering.N24.Lower.B15.SchurReplay.Rows 70)) : Bool :=
  decide (s.word.length = 8 ∧ s.rods.size = 123 ∧
    (∑ i, weights s i) ≤ scale ∧ WellFormed (DiskCovering.N24.Lower.B15.SchurReplay.view A)) &&
  match out with
  | none => false
  | some W =>
    let B := boundaryRows W
    decide (∀ i j : V, DiskCovering.N24.Lower.B15.SchurReplay.view B i j = DiskCovering.N24.Lower.B15.SchurReplay.view W i j)

theorem checkRows_eq (s : Net) :
    checkRows s (initialRows s) (DiskCovering.N24.Lower.B15.SchurReplay.run s.order (initialRows s)) = check s := by
  unfold checkRows check
  rw [← initialRows_view s, ← DiskCovering.N24.Lower.B15.SchurReplay.run_view]
  cases DiskCovering.N24.Lower.B15.SchurReplay.run s.order (initialRows s) with
  | none => rfl
  | some W =>
    simp only [Option.map_some, boundaryRows_view]
    unfold portWeights
    rfl

theorem result_eq_rows (s : Net) :
    ((DiskCovering.N24.Lower.B15.SchurReplay.run s.order (initialRows s)).map DiskCovering.N24.Lower.B15.SchurReplay.view).getD (fun _ _ => 0) = result s := by
  rw [DiskCovering.N24.Lower.B15.SchurReplay.run_view, initialRows_view]
  rfl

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

def readNet : Reader Net := fun c => do
  let (w,c) ← readMany readNat 8 c
  let (i,c) ← readNat c
  let (e,c) ← readArray readEdge c
  let (p,c) ← readList readNat c
  return (⟨w,i,e,p⟩,c)

end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork
