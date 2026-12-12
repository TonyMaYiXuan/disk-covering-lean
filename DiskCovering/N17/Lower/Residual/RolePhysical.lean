module

public import DiskCovering.N17.Lower.Classification.RodBounds
public import DiskCovering.Geometry.Circle.CirclePhaseBall
public import DiskCovering.N17.Lower.Residual.RowDescriptions

@[expose] public section

/-! Physical realizations of the original B11/B12/B13 role networks.
Every original centre and face witness is an arbitrary planar point.  The
language keeps any origin-owner norm row explicit; the actual 62 inputs
have empty origin-node lists, as checked from their complete original rows.
No harmonicity, reflection equality or candidate stationarity is assumed.
-/

namespace DiskCovering.N17.Lower.Residual.Roles
open Geometry.Basic (length length_vsub_swap sqNorm vsub)

open scoped BigOperators
open Energy.Graph.Exact.SparseGram
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteRodArc

def U : ℚ := 14927/50000
def A : ℚ := 193/2000

structure Graph where
  sourceId : String
  n : Nat
  b : Nat
  faces : Array (Array Nat)
  edges : List (Nat × Nat)
  originNodes : List Nat

def expectedEdges (b : Nat) (faces : Array (Array Nat)) : List (Nat × Nat) :=
  (List.range b).flatMap (fun i => [(i,b+i),(i,b+(i+1)%b)]) ++
    (faces.toList.zipIdx).flatMap (fun f => f.1.toList.map (fun v => (b+v,b+17+f.2)))

def originRows (input : Input) : List Nat :=
  input.leRows.toList.filterMap fun r =>
    if r.kind = "origin_covered" then
      match r.gram.toList with
      | [(i,j,v)] => if i=j ∧ v=1 ∧ r.phase.size=0 ∧ r.rhs=U^2 then some i else none
      | _ => none
    else none

def Graph.check (g : Graph) (input : Input) : Bool := decide (
  g.n=input.n ∧ g.b=input.b ∧ g.n=g.b+17+g.faces.size ∧
  0 < g.b ∧ g.b≤g.n ∧
  (∀ e∈g.edges,e.1 < g.n ∧ e.2 < g.n) ∧
  (∀ e∈g.edges,e∈expectedEdges g.b g.faces) ∧
  (∀ e∈expectedEdges g.b g.faces,e∈g.edges) ∧
  g.originNodes=originRows input)

noncomputable def «prefix» {b : Nat} (gap : Fin b → ℝ) (i : Nat) : ℝ :=
  ∑ j, if j.val < i then gap j else 0

theorem prefix_zero {b : Nat} (gap : Fin b → ℝ) : «prefix» gap 0 = 0 := by simp [«prefix»]
theorem prefix_all {b : Nat} (gap : Fin b → ℝ) : «prefix» gap b = ∑ j, gap j := by
  simp [«prefix»]

theorem prefix_monotone {b : Nat} (gap : Fin b → ℝ) (hg : ∀ j,0≤gap j) :
    Monotone («prefix» gap) := by
  intro i j hij
  unfold «prefix»
  apply Finset.sum_le_sum
  intro k hk
  by_cases hki : k.val < i
  · have hkj : k.val < j := lt_of_lt_of_le hki hij
    simp [hki,hkj]
  · by_cases hkj : k.val < j
    · simpa [«prefix»,hki,hkj] using hg k
    · simp [hki,hkj]

theorem prefix_step {b : Nat} (gap : Fin b → ℝ) (i : Fin b) :
    «prefix» gap (i.val+1)-«prefix» gap i.val = gap i := by
  classical
  unfold «prefix»
  rw [← Finset.sum_sub_distrib]
  have hterm (j : Fin b) :
      (if j.val < i.val+1 then gap j else 0) - (if j.val < i.val then gap j else 0) =
        if j=i then gap j else 0 := by
    by_cases hji : j=i
    · subst j; simp
    · have hv : j.val≠i.val := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < i.val
      · have hs : j.val < i.val+1 := by omega
        simp [hji,hlt,hs]
      · have hs : ¬ j.val < i.val+1 := by omega
        simp [hji,hlt,hs]
  simp_rw [hterm]
  simp

structure PhysicalRealization (g : Graph) where
  node : Nat → Point
  gap : Fin g.b → ℝ
  gap_nonneg : ∀ i,0≤gap i
  gap_upper : ∀ i,gap i≤(A : ℝ)
  gap_sum : ∑ i,gap i=1
  anchor : ∀ i < g.b,node i=boundaryPoint («prefix» gap i)
  rod : ∀ e∈g.edges,length (vsub (node e.1) (node e.2))≤(U : ℝ)
  norm : ∀ i < g.n,sqNorm (node i)≤1
  origin : ∀ i∈g.originNodes,sqNorm (node i)≤(U : ℝ)^2

def PhysicalRealization.x {g : Graph} (X : PhysicalRealization g) : Fin g.n → ℝ :=
  fun i => (X.node i.val).1
def PhysicalRealization.y {g : Graph} (X : PhysicalRealization g) : Fin g.n → ℝ :=
  fun i => (X.node i.val).2

theorem PhysicalRealization.period {g : Graph} (X : PhysicalRealization g) :
    «prefix» X.gap g.b=«prefix» X.gap 0+1 := by rw [prefix_all,prefix_zero,X.gap_sum]; ring

theorem PhysicalRealization.arc_upper {g : Graph} (X : PhysicalRealization g)
    (i : Nat) (hi : i < g.b) : «prefix» X.gap (i+1)-«prefix» X.gap i≤(A : ℝ) := by
  rw [show «prefix» X.gap (i+1)-«prefix» X.gap i=X.gap ⟨i,hi⟩ from prefix_step X.gap ⟨i,hi⟩]
  exact X.gap_upper ⟨i,hi⟩

structure RodArc where
  source : Nat
  target : Nat
  four : Bool
  path : List Nat

def RodArc.cap (e : RodArc) : ℚ := if e.four then 2037/10000 else 3533/10000
def RodArc.steps (e : RodArc) : Nat := if e.four then 4 else 6
def RodArc.rhs (e : RodArc) : ℚ := e.cap - if e.target < e.source then 1 else 0

def RodArc.check (e : RodArc) (g : Graph) : Bool :=
  decide (0 < g.b ∧ e.source < g.b ∧ e.target < g.b ∧
    e.path.head?=some e.source ∧ e.path.getLast?=some e.target ∧
    e.path.length-1≤e.steps ∧
    (((e.target+g.b-e.source)%g.b : Nat) : ℚ)*A < 1-e.cap) &&
  (e.path.zip e.path.tail).all (fun p => decide (p∈g.edges ∨ (p.2,p.1)∈g.edges))

theorem RodArc.sine_margin (e : RodArc) :
    (e.steps : ℝ)*(U : ℝ) < 2*Real.sin (Real.pi*(e.cap : ℝ)) := by
  cases h : e.four
  · have hs := Classification.RodBounds.six_sine_margin
    norm_num [steps,cap,h,U,DiskCovering.N17.Lower.Classification.structuralUpper] at hs ⊢
    exact hs
  · have hs := Classification.RodBounds.four_sine_margin
    norm_num [steps,cap,h,U,DiskCovering.N17.Lower.Classification.structuralUpper] at hs ⊢
    exact hs

theorem RodArc.sound {g : Graph} (e : RodArc) (hc : e.check g=true)
    (X : PhysicalRealization g) :
    «prefix» X.gap e.target-«prefix» X.gap e.source≤(e.rhs : ℝ) := by
  have hh : (0 < g.b ∧ e.source < g.b ∧ e.target < g.b ∧
      e.path.head?=some e.source ∧ e.path.getLast?=some e.target ∧
      e.path.length-1≤e.steps ∧
      (((e.target+g.b-e.source)%g.b : Nat) : ℚ)*A < 1-e.cap) ∧
      (e.path.zip e.path.tail).all (fun p => decide (p∈g.edges ∨ (p.2,p.1)∈g.edges))=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc
  obtain ⟨⟨hB,hi,hj,hfirst,hlast,hcount,hbranchQ⟩,hpath⟩ := hh
  have hsteps : ∀ st∈e.path.zip e.path.tail,
      length (vsub (X.node st.1) (X.node st.2))≤(U : ℝ) := by
    intro st hst
    have he : st∈g.edges ∨ (st.2,st.1)∈g.edges :=
      of_decide_eq_true ((List.all_eq_true.mp hpath) st hst)
    rcases he with he | he
    · exact X.rod st he
    · simpa only [length_vsub_swap] using X.rod (st.2,st.1) he
  have hpathBound := list_path_distance X.node (U : ℝ) e.path
    e.source e.target hfirst hlast hsteps
  have hcountR : ((e.path.length-1 : Nat) : ℝ)≤e.steps := by exact_mod_cast hcount
  have hnodes : length (vsub (X.node e.source) (X.node e.target))≤
      (e.steps : ℝ)*(U : ℝ) := hpathBound.trans
    (mul_le_mul_of_nonneg_right hcountR (by norm_num [U]))
  let shift : ℝ := if e.target < e.source then 1 else 0
  let δ := «prefix» X.gap e.target-«prefix» X.gap e.source+shift
  have horder := prefix_monotone X.gap X.gap_nonneg
  have hperiod := X.period
  have hδ0 : 0≤δ := by
    dsimp [δ,shift]
    by_cases hw : e.target < e.source
    · simp only [hw,ite_true]
      have ha := horder (Nat.zero_le e.target)
      have hb := horder (Nat.le_of_lt hi)
      simp only [prefix_all,prefix_zero,X.gap_sum] at ha hb
      linarith
    · simp only [hw,ite_false,add_zero]
      exact sub_nonneg.mpr (horder (by omega))
  have hδ1 : δ≤1 := by
    dsimp [δ,shift]
    by_cases hw : e.target < e.source
    · simp only [hw,ite_true]
      have h := horder (Nat.le_of_lt hw)
      linarith
    · simp only [hw,ite_false,add_zero]
      have ha := horder (Nat.zero_le e.source)
      have hb := horder (Nat.le_of_lt hj)
      simp only [prefix_all,prefix_zero,X.gap_sum] at ha hb
      linarith
  have hforward : δ≤(((e.target+g.b-e.source)%g.b : Nat) : ℝ)*(A : ℝ) := by
    simpa [δ,shift] using lift_forward_upper («prefix» X.gap) g.b (A : ℝ)
      hB X.period (fun i hi => X.arc_upper i hi) e.source e.target hi hj
  have hbranchR : (((e.target+g.b-e.source)%g.b : Nat) : ℝ)*(A : ℝ) < 1-(e.cap : ℝ) := by
    exact_mod_cast hbranchQ
  have hpoint : boundaryPoint («prefix» X.gap e.target+shift)=
      boundaryPoint («prefix» X.gap e.target) := by
    dsimp [shift]
    by_cases hw : e.target < e.source <;> simp [hw,boundaryPoint_period_one]
  have hchord : length (vsub (boundaryPoint («prefix» X.gap e.source))
      (boundaryPoint («prefix» X.gap e.target+shift)))≤(e.steps : ℝ)*(U : ℝ) := by
    rw [hpoint,← X.anchor e.source hi,← X.anchor e.target hj]
    exact hnodes
  have hδ : («prefix» X.gap e.target+shift)-«prefix» X.gap e.source=δ := by dsimp [δ]; ring
  have hcap0 : (0 : ℝ)≤(e.cap : ℝ) := by cases h:e.four <;> norm_num [cap,h]
  have hcapHalf : (e.cap : ℝ)≤1/2 := by cases h:e.four <;> norm_num [cap,h]
  have hs := (shortArc_of_rod_length e.steps (U : ℝ) (e.cap : ℝ) (U : ℝ)
    («prefix» X.gap e.source) («prefix» X.gap e.target+shift)
    hcap0 hcapHalf le_rfl (by simpa only [hδ] using hδ0)
    (by simpa only [hδ] using hδ1)
    (by simpa only [hδ] using hforward.trans_lt hbranchR) hchord e.sine_margin).le
  rw [hδ] at hs
  dsimp [δ,shift] at hs
  dsimp [rhs]
  by_cases hw : e.target < e.source <;> simp only [hw,ite_true,ite_false] at hs ⊢ <;>
    push_cast <;> linarith

end DiskCovering.N17.Lower.Residual.Roles
