module

public import DiskCovering.N13.Lower.Classification.Geometry
public import DiskCovering.N13.Lower.Energy.Exclusion
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric
open Geometry.Basic (length length_vsub_swap vsub)

open scoped BigOperators
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open Classification.Reduction

def vertices (f : Triple) : List Nat := [f.1,f.2.1,f.2.2]

def decodedFaces (b code : Nat) : List Triple :=
  (DiskCovering.N13.Lower.Combinatorics.Orbit.faceIds b code).map (fun fid => DiskCovering.N13.Lower.Combinatorics.Orbit.triples.getD fid (13,13,13))

/-- A common point for each original face and a lifted, ordered anchor cycle.
All lengths refer to the same geometric realization. -/
structure Physical (b : Nat) (fs : List Triple) where
  rho : ℝ
  small : rho < (limitQ : ℝ)
  turn : Nat → ℝ
  zero : turn 0 = 0
  close : turn b = turn 0 + 1
  monotone : ∀ i j, i ≤ j → j ≤ b → turn i ≤ turn j
  gapCap : ∀ i < b, turn (i+1)-turn i ≤ (gapCapQ : ℝ)
  center : Nat → Point
  witness : Triple → Point
  boundaryRod : ∀ i < b, ∀ v, (v = i ∨ v = (i+1)%b) →
    length (vsub (boundaryPoint (turn i)) (center v)) ≤ rho
  witnessRod : ∀ f ∈ fs, ∀ v ∈ vertices f, length (vsub (center v) (witness f)) ≤ rho

def hasPath (b i j : Nat) (fs : List Triple) : Bool :=
  fs.any fun f => touches b i f && touches b j f

theorem touches_witness {b i : Nat} {f : Triple} (h : touches b i f = true) :
    ∃ v ∈ vertices f, v = i ∨ v = (i+1)%b := by
  simpa only [touches, vertices, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] using h

noncomputable def forwardTurn (u : Nat → ℝ) (i j : Nat) : ℝ :=
  u j-u i + (if j < i then 1 else 0)

theorem pair_cap {b : Nat} {fs : List Triple} (P : Physical b fs) {i j : Nat}
    (hi : i < b) (hj : j < b) (hij : i < j) (hp : hasPath b i j fs = true) :
    P.turn j-P.turn i ≤ (chordCapQ : ℝ) ∨ 1-(chordCapQ : ℝ) ≤ P.turn j-P.turn i := by
  obtain ⟨f,hf,h⟩ := List.any_eq_true.mp hp
  obtain ⟨a,haf,ha⟩ := touches_witness (Bool.and_eq_true_iff.mp h).1
  obtain ⟨d,hdf,hd⟩ := touches_witness (Bool.and_eq_true_iff.mp h).2
  have hρa := P.boundaryRod i hi a ha
  have hρd := P.boundaryRod j hj d hd
  have hwa := P.witnessRod f hf a haf
  have hwd := P.witnessRod f hf d hdf
  have hz := P.monotone 0 i (by omega) hi.le
  have ho := P.monotone j b hj.le le_rfl
  have hclose := P.close
  exact four_rod_cap P.small hρd hwd ((length_vsub_swap _ _).le.trans hwa)
    ((length_vsub_swap _ _).le.trans hρa) (sub_nonneg.mpr (P.monotone i j hij.le hj.le))
    (by linarith)

/-- The arithmetic branch test is applied to either orientation of the same chord. -/
theorem short_directed {b : Nat} {fs : List Triple} (P : Physical b fs) {i j : Nat}
    (hi : i < b) (hj : j < b) (hne : i ≠ j) (hp : hasPath b i j fs = true)
    (hcount : ((j+b-i)%b)*1127 < 7560) :
    forwardTurn P.turn i j ≤ (chordCapQ : ℝ) := by
  have hc := Geometry.FiniteComplex.FiniteRodArc.lift_forward_upper P.turn b (gapCapQ : ℝ) (by omega) P.close
    P.gapCap i j hi hj
  have hu : (((j+b-i)%b : Nat) : ℝ) * (gapCapQ : ℝ) < 1-(chordCapQ : ℝ) := by
    have ht : (((j+b-i)%b : Nat) : ℝ)*1127 < 7560 := by exact_mod_cast hcount
    norm_num [gapCapQ, chordCapQ]
    linarith
  by_cases hij : i < j
  · have h := pair_cap P hi hj hij hp
    simp only [forwardTurn,show ¬ j < i by omega,ite_false,add_zero] at hc ⊢
    rcases h with h | h
    · exact h
    · linarith
  · have hji : j < i := by omega
    have hs : hasPath b j i fs = true := by
      simpa only [hasPath,Bool.and_comm] using hp
    have h := pair_cap P hj hi hji hs
    simp only [forwardTurn,hji,ite_true] at hc ⊢
    rcases h with h | h <;> linarith

def directPair (b i j : Nat) (fs : List Triple) : Bool :=
  decide (i < b ∧ j < b ∧ i < j ∧ ((j+b-i)%b)*1127 < 7560 ∧ ((i+b-j)%b)*1127 < 7560) &&
    hasPath b i j fs

def directCheck (b : Nat) (fs : List Triple) : Bool :=
  (List.range b).any fun i => (List.range b).any fun j => directPair b i j fs

theorem direct_false {b : Nat} {fs : List Triple} (P : Physical b fs)
    (h : directCheck b fs = true) : False := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  unfold directPair at hj
  obtain ⟨hnum,hp⟩ := Bool.and_eq_true_iff.mp hj
  obtain ⟨hib,hjb,hij,hf,hb⟩ := of_decide_eq_true hnum
  have fwd := short_directed P hib hjb hij.ne hp hf
  have rev := short_directed P hjb hib hij.ne' (by simpa only [hasPath,Bool.and_comm] using hp) hb
  simp only [forwardTurn,hij,show ¬ j < i by omega,ite_true,ite_false,add_zero] at fwd rev
  norm_num [chordCapQ] at fwd rev
  linarith

def inside (i j k : Nat) : Prop :=
  if i < j then i ≤ k ∧ k < j else i ≤ k ∨ k < j

instance (i j k : Nat) : Decidable (inside i j k) := by
  unfold inside
  split <;> infer_instance

theorem sum_segment {b : Nat} {fs : List Triple} (P : Physical b fs) (i j : Fin b)
    (hne : i ≠ j) :
    (∑ k : Fin b, if inside i.val j.val k.val then Geometry.Radial.BoundaryPhase.gap b P.turn k else 0) =
      forwardTurn P.turn i.val j.val := by
  let g := Geometry.Radial.BoundaryPhase.gap b P.turn
  have hI := Geometry.Radial.BoundaryPhase.prefix_gap b P.turn i.val i.isLt.le
  have hJ := Geometry.Radial.BoundaryPhase.prefix_gap b P.turn j.val j.isLt.le
  have hsum := Geometry.Radial.BoundaryPhase.sum_gap_of_period P.close
  by_cases hij : i.val < j.val
  · have hp (k : Fin b) : (if inside i.val j.val k.val then g k else 0) =
        (if k.val < j.val then g k else 0) - (if k.val < i.val then g k else 0) := by
      by_cases hki : k.val < i.val
      · simp [inside,hij,hki,not_le.mpr hki,hki.trans hij]
      · simp [inside,hij,hki,le_of_not_gt hki]
    change (∑ k, if inside i.val j.val k.val then g k else 0) = _
    simp only [hp,Finset.sum_sub_distrib,g,hI,hJ,forwardTurn,
      show ¬ j.val < i.val by omega,ite_false,add_zero]
    ring
  · have hji : j.val < i.val := by
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hp (k : Fin b) : (if inside i.val j.val k.val then g k else 0) =
        g k - (if k.val < i.val then g k else 0) + (if k.val < j.val then g k else 0) := by
      by_cases hki : k.val < i.val
      · simp [inside,hij,hki,not_le.mpr hki]
      · simp [inside,hij,hki,le_of_not_gt hki,show ¬ k.val < j.val by omega]
    change (∑ k, if inside i.val j.val k.val then g k else 0) = _
    simp only [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,g,hI,hJ,hsum,
      forwardTurn,hji,ite_true]
    ring

def validMask (b m : Nat) (fs : List Triple) : Bool :=
  decide (∃ i j : Fin b, i ≠ j ∧ ((j.val+b-i.val)%b)*1127 < 7560 ∧
    hasPath b i.val j.val fs = true ∧
    ∀ k : Fin b, m.testBit k.val = decide (inside i.val j.val k.val))

theorem validMask_cap {b m : Nat} {fs : List Triple} (P : Physical b fs)
    (h : validMask b m fs = true) :
    (∑ k : Fin b, if m.testBit k.val then Geometry.Radial.BoundaryPhase.gap b P.turn k else 0) * 10000 ≤ 2440 := by
  unfold validMask at h
  obtain ⟨i,j,hne,hn,hp,hm⟩ := of_decide_eq_true h
  have hi : i.val ≠ j.val := fun he => hne (Fin.ext he)
  have hs := short_directed P i.isLt j.isLt hi hp hn
  simp only [hm,decide_eq_true_eq,sum_segment P i j hne]
  norm_num [chordCapQ] at hs
  linarith

def supports (b : Nat) (fs : List Triple) (c : Certificate) : Bool :=
  decide (c.boundary = b ∧ ∀ k : Fin c.weights.length,
    c.boundary ≤ k.val → validMask b (mask c k) fs = true)

theorem supported_excludes {b : Nat} {fs : List Triple} (P : Physical b fs) (c : Certificate)
    (hcheck : check c = true) (hbit : coverBits c = true) (hsupp : supports b fs c = true) : False := by
  unfold supports at hsupp
  obtain ⟨hb,hrows⟩ := of_decide_eq_true hsupp
  subst b
  let g := Geometry.Radial.BoundaryPhase.gap c.boundary P.turn
  apply excludes c hcheck g
  · intro k
    exact sub_nonneg.mpr (P.monotone k.val (k.val+1) (by omega) (by omega))
  · exact Geometry.Radial.BoundaryPhase.sum_gap_of_period P.close
  · intro k
    by_cases h : k.val < c.boundary
    · unfold coverBits at hbit
      have rule := (of_decide_eq_true hbit) k
      simp only [h,dite_true] at rule
      have ha := P.gapCap k.val h
      have e (j : Fin c.boundary) :
          (coeff c k j : ℝ)*g j = if j = ⟨k.val,h⟩ then g j else 0 := by
        rw [rule j]
        by_cases hj : j = ⟨k.val,h⟩ <;> simp [hj]
      simp only [e,Finset.sum_ite_eq',Finset.mem_univ,ite_true,cap,h,Nat.cast_ofNat]
      change (P.turn (k.val+1)-P.turn k.val)*10000 ≤ 1127
      norm_num [gapCapQ] at ha
      linarith
    · have hm := validMask_cap P (hrows k (le_of_not_gt h))
      have e (j : Fin c.boundary) :
          (coeff c k j : ℝ)*g j = if (mask c k).testBit j.val then g j else 0 := by
        by_cases hj : (mask c k).testBit j.val <;> simp [coeff,hj]
      simpa only [e,cap,h,ite_false,Nat.cast_ofNat,g] using hm

def physicalCheck (b : Nat) (cs : List Certificate) (table : Array Nat)
    (r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative) : Bool :=
  let fs := decodedFaces b r.faces
  match r.kind with
  | 0 => directCheck b fs
  | 1 =>
    let sig := signature table b r.faces
    cs.any fun c => matching c b sig && supports b fs c
  | 2 => true
  | _ => false

def checkPhysicalRows (b : Nat) (rows : List DiskCovering.N13.Lower.Combinatorics.Orbit.Representative) : Bool :=
  match decode catalogPayload with
  | none => false
  | some cs => rows.all (physicalCheck b cs (DiskCovering.N13.Lower.Combinatorics.Orbit.triples.map (contribution b)))

theorem physical_residual {b : Nat} {rows : List DiskCovering.N13.Lower.Combinatorics.Orbit.Representative} {r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative}
    (h : checkPhysicalRows b rows = true) (hr : r ∈ rows)
    (hbits : checkCoverBits = true) (P : Physical b (decodedFaces b r.faces)) : r.kind = 2 := by
  unfold checkPhysicalRows at h
  cases hd : decode catalogPayload with
  | none => simp [hd] at h
  | some cs =>
    rw [hd] at h
    have hm := List.all_eq_true.mp h r hr
    unfold physicalCheck at hm
    split at hm
    · exact (direct_false P hm).elim
    · obtain ⟨c,hc,hw⟩ := List.any_eq_true.mp hm
      exact (supported_excludes P c (checked_member catalog_accepted hd hc)
        (bits_member hbits hd hc) (Bool.and_eq_true_iff.mp hw).2).elim
    · assumption
    · cases hm

end DiskCovering.N13.Lower.Energy.Metric
