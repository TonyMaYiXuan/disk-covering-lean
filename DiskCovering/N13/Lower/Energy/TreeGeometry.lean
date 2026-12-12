module

public import DiskCovering.N13.Lower.Energy.Physical
public import DiskCovering.N13.Lower.Residual.Forest.Replay

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric
open Geometry.Basic (length length_vsub_swap vsub)

open Residual.Forest
open Classification.Reduction
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi

def safeFace (t : Tree) (k : Nat) : Triple := t.faces[k]?.getD (13,13,13)

def validEdge (t : Tree) (e : Nat × Nat) : Bool :=
  let b := t.boundary
  if e.1 < b then decide (b ≤ e.2 ∧ e.2 < b+13 ∧ (e.2-b = e.1 ∨ e.2-b = (e.1+1)%b))
  else decide (b+13 ≤ e.1 ∧ b ≤ e.2 ∧ e.2 < b+13 ∧
    safeFace t (e.1-(b+13)) ∈ t.faces ∧ e.2-b ∈ vertices (safeFace t (e.1-(b+13))))

def validSegment (t : Tree) (s : Nat × Nat) : Bool :=
  decide (s.1 < t.boundary ∧ s.2 < t.boundary ∧ s.1 ≠ s.2 ∧
    ((s.2+t.boundary-s.1)%t.boundary)*1127 < 7560) && hasPath t.boundary s.1 s.2 t.faces

def treeGeometry (t : Tree) : Bool :=
  decide (0 < t.boundary) && t.rods.all (validEdge t) && t.segments.all (validSegment t)

def treeGeometryCheck : Bool :=
  match Exact.Certificate.CompactStream.parse treeCode (Exact.Certificate.CompactStream.readList readTree) with
  | none => false
  | some ts => ts.all treeGeometry

noncomputable def position (t : Tree) (P : Physical t.boundary t.faces) (n : Nat) : Point :=
  if n < t.boundary then boundaryPoint (P.turn n)
  else if n < t.boundary+13 then P.center (n-t.boundary)
  else P.witness (safeFace t (n-(t.boundary+13)))

theorem edge_length {t : Tree} (P : Physical t.boundary t.faces) {e : Nat × Nat}
    (h : validEdge t e = true) :
    length (vsub (position t P e.1) (position t P e.2)) ≤ P.rho := by
  unfold validEdge at h
  by_cases hi : e.1 < t.boundary
  · rw [ite_eq_left hi] at h
    obtain ⟨hl,hr,ho⟩ := of_decide_eq_true h
    simpa [position,hi,not_lt.mpr hl,hr] using P.boundaryRod e.1 hi (e.2-t.boundary) ho
  · rw [ite_eq_right hi] at h
    obtain ⟨hs,hl,hr,hf,hv⟩ := of_decide_eq_true h
    have hrod := P.witnessRod _ hf _ hv
    rw [length_vsub_swap] at hrod
    simpa [position,hi,not_lt.mpr hs,not_lt.mpr hl,hr] using hrod

theorem feasible_ticks {t : Tree} (P : Physical t.boundary t.faces)
    (hg : treeGeometry t = true) : t.Feasible (fun k => 160000*P.turn k) := by
  unfold treeGeometry at hg
  obtain ⟨_,hs⟩ := Bool.and_eq_true_iff.mp hg
  refine ⟨?_,?_⟩
  · change 160000 * P.turn 0 = 0
    rw [P.zero,mul_zero]
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have h0 := P.zero
  have h1 := P.close
  have inUnit (v : Fin t.boundary) : 0 ≤ P.turn v.val ∧ P.turn v.val ≤ 1 := by
    have hh := P.monotone 0 v.val (Nat.zero_le _) v.isLt.le
    have he := P.monotone v.val t.boundary v.isLt.le le_rfl
    constructor <;> linarith
  let base : Int := if i = j then 0 else
    if j.val = (i.val+1)%t.boundary then 18032 - (if j.val = 0 then 160000 else 0) else
    if i.val = (j.val+1)%t.boundary then (if i.val = 0 then 160000 else 0) else 1600000
  have hbase : 160000*P.turn j.val-160000*P.turn i.val ≤ (base : ℝ) := by
    dsimp only [base]
    split
    · rename_i he; subst j; simp
    · split
      · rename_i hnext
        have hh := Geometry.FiniteComplex.FiniteRodArc.lift_cyclic_gap P.turn t.boundary (gapCapQ : ℝ) h1 P.gapCap i.val hi
        rw [← hnext] at hh
        by_cases hz : j.val = 0
        · simp [hz,gapCapQ] at hh ⊢
          linarith
        · simp [hz,gapCapQ] at hh ⊢
          linarith
      · split
        · rename_i hprev
          by_cases hz : i.val = 0
          · simp [hz]
            linarith [(inUnit j).2]
          · have hinc : j.val+1 < t.boundary := by
              by_contra hn
              have he : j.val+1 = t.boundary := by omega
              rw [he,Nat.mod_self] at hprev
              exact hz hprev
            rw [Nat.mod_eq_of_lt hinc] at hprev
            have hle := P.monotone j.val i.val (by omega) hi.le
            simp [hz]
            linarith
        · simp
          linarith [(inUnit i).1,(inUnit j).2]
  change _ ≤ ((if (i.val,j.val) ∈ t.segments then min base
    (39040-(if j.val < i.val then 160000 else 0)) else base : Int) : ℝ)
  split
  · rename_i hseg
    have hseg' := List.all_eq_true.mp hs _ hseg
    unfold validSegment at hseg'
    obtain ⟨hn,hp⟩ := Bool.and_eq_true_iff.mp hseg'
    obtain ⟨_,_,hne,hcount⟩ := of_decide_eq_true hn
    have hh := short_directed P hi hj hne hp hcount
    rw [Int.cast_min]
    refine le_min hbase ?_
    by_cases hji : j.val < i.val
    · simp [forwardTurn,hji,chordCapQ] at hh ⊢
      linarith
    · simp [forwardTurn,hji,chordCapQ] at hh ⊢
      linarith
  · exact hbase

theorem tree_impossible {ts : List Tree} {t : Tree}
    (hd : Exact.Certificate.CompactStream.parse treeCode (Exact.Certificate.CompactStream.readList readTree) = some ts)
    (ht : t ∈ ts) (hgeom : treeGeometryCheck = true)
    (P : Physical t.boundary t.faces) (hstrict : P.rho < radius) : False := by
  unfold treeGeometryCheck at hgeom
  rw [hd] at hgeom
  have hg := List.all_eq_true.mp hgeom t ht
  have hf := hg
  unfold treeGeometry at hf
  obtain ⟨hb,hrows⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1
  have hb' : 0 < t.boundary := of_decide_eq_true hb
  apply residual_no_strict_realization hd ht (feasible_ticks P hg) (position t P)
  · simp [position,hb',P.zero,boundaryPoint]
  · intro e he
    have h := edge_length P (List.all_eq_true.mp hrows e he)
    exact h.trans_lt hstrict
  · intro j hj
    simp only [position,hj,ite_true,boundaryPoint, Residual.Forest.direction]
    congr 1 <;> congr 1 <;> ring

end DiskCovering.N13.Lower.Energy.Metric
