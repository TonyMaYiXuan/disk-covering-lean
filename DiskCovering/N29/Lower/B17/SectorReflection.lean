module

public import DiskCovering.N29.Lower.B17.SectorSlice
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

/-! Reverse the actual 17-label lift, reflect every point, and keep the
center and face indices of the original rod graph. The lifted sector from
the reversed start has precisely the original positive span. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector
open Geometry.Basic (length sqNorm vsub)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk Geometry.Basic.OrthogonalPhase

def reverseLabel (origin j : Nat) : Nat :=
  if j<17 then (origin+16*j)%17 else j

def reverseEdges (origin : Nat) (es : List (Nat × Nat)) : List (Nat × Nat) :=
  es.map fun e => (reverseLabel origin e.1,reverseLabel origin e.2)

noncomputable def reversePoints (origin : Nat) (p : Nat → Point) (j : Nat) : Point :=
  reflect (p (reverseLabel origin j))

noncomputable def reverseTurns (origin : Nat) (u : Nat → ℝ) (j : Nat) : ℝ :=
  (j:ℝ)-u (origin+16*j)

theorem periodic_lift {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (j k : Nat) :
    u (j+17*k)=u j+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j+17*(k+1)=j+17*k+17 by omega,h.period,ih]
    push_cast
    ring

private theorem reverse_twice (origin j : Nat) : reverseLabel origin (reverseLabel origin j)=j := by
  by_cases hi : j<17
  · have inner : reverseLabel origin j = (origin+16*j)%17 := ite_eq_left hi
    rw [inner]
    unfold reverseLabel
    rw [ite_eq_left (Nat.mod_lt _ (by decide))]
    omega
  · simp [reverseLabel,hi]

private theorem reflected_boundary (x : ℝ) (j : Nat) :
    reflect (boundaryPoint x) = boundaryPoint ((j:ℝ)-x) := by
  have arg : 2*Real.pi*((j:ℝ)-x) = -(2*Real.pi*x)+(j:ℝ)*(2*Real.pi) := by ring
  simp [reflect,boundaryPoint,arg,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

theorem reversed_lift {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (origin : Nat) :
    Lift (reversePoints origin p) (reverseTurns origin u) := by
  constructor
  · intro j
    rw [reversePoints,reverseLabel,ite_eq_left (Nat.mod_lt _ (by decide)),
      show (origin+16*(j%17))%17=(origin+16*j)%17 by omega,h.point,reflected_boundary _ j]
    rfl
  · intro j
    let i := origin+16*j
    have g := h.gap (i+16)
    have per := h.period i
    have id₁ : i+16+1=i+17 := by omega
    have id₂ : origin+16*(j+1)=i+16 := by dsimp [i]; omega
    rw [id₁,per] at g
    simp only [reverseTurns,id₂,Nat.cast_add,Nat.cast_one]
    change 0 ≤ _ - u (i+16) - ((j:ℝ) - u i) ∧ _ ≤ _
    constructor <;> linarith [g.1,g.2]
  · intro j
    have eq : origin+16*(j+17)=origin+16*j+17*16 := by omega
    simp only [reverseTurns,eq,periodic_lift h,Nat.cast_add,Nat.cast_ofNat]
    ring

theorem reversed_edges {p : Nat → Point} (origin : Nat) (es : List (Nat × Nat))
    (h : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ)) :
    ∀ e ∈ reverseEdges origin es, length (vsub (reversePoints origin p e.1) (reversePoints origin p e.2)) ≤
      (upperBound : ℝ) := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  simp only [reversePoints,reverse_twice]
  exact (Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq (reflect_distance _ _)).trans_le (h w hw)

theorem reversed_span {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (start k : Nat) :
    reverseTurns (start+k) u k - reverseTurns (start+k) u 0 = u (start+k)-u start := by
  have eq : start+k+16*k=start+17*k := by omega
  simp only [reverseTurns,eq,periodic_lift h,Nat.cast_zero,Nat.mul_zero,Nat.add_zero]
  ring

theorem excluded_reversed {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (s : Slice) (M : Embedding) (es : List (Nat × Nat)) (start : Nat)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (cert : checks s = true)
    (installed : places s M (reverseEdges (start+s.span) es) 0 = true)
    (window : (s.lo : ℝ) ≤ u (start+s.span)-u start ∧ u (start+s.span)-u start ≤ (s.hi : ℝ)) : False := by
  have bounded (j : Nat) : sqNorm (reversePoints (start+s.span) p j) ≤ 1 := by
    rw [reversePoints,reflect_norm]
    apply disk
  apply excluded (reversed_lift h (start+s.span)) s M _ 0 (reversed_edges _ es edges) bounded cert installed
  simpa only [Nat.zero_add,reversed_span h] using window

end DiskCovering.N29.Lower.B17.B17Unit22.Sector
