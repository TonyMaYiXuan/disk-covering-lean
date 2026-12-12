module

public import DiskCovering.N25.Lower.Classification.CentralContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundaryData
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-!
The complete seven-rim, one-hub core gate.

The original seven boundary edges are fixed.  The proved shell degree
bound leaves at most one extra shell edge at each vertex, so these edges
form a matching among the fourteen possible diagonals.  The gate checks
all matchings and all actual hub-neighbor subsets.  Three-site cliques are
faces; a rim edge has one inner face and every other edge has two.  These
necessary incidences leave exactly the seven-wheel, the six-spoke wheel
with one ear, and the five-spoke wheel with two disjoint ears.

This is a new finite classification, independent of the historical B17
outer enumeration and independent of a projected-circle ordering lemma.
Its geometric input is stated in terms of the same labeled edges, never
as membership in an asserted list of core ordinals.
-/

namespace DiskCovering.N25.Lower.Classification.B17CoreCatalog

abbrev Shell := Fin 7
abbrev Vertex := Fin 8
abbrev Chord := Shell×Shell

def possibleChords : Finset Chord :=
  Finset.univ.filter fun e => e.1 < e.2 ∧
    (e.1.val + 1) % 7 ≠ e.2.val ∧ (e.2.val + 1) % 7 ≠ e.1.val

def rimEdge (a b : Vertex) : Prop :=
  a.val<7 ∧ b.val<7 ∧ ((a.val+1)%7=b.val ∨ (b.val+1)%7=a.val)

def Matching (M : Finset Chord) : Prop :=
  ∀ v : Shell,(M.filter (fun e=>e.1=v ∨ e.2=v)).card≤1

def chordEdge (M : Finset Chord) (a b : Vertex) : Prop :=
  ∃ e∈M,(a.val=e.1.val ∧ b.val=e.2.val) ∨ (a.val=e.2.val ∧ b.val=e.1.val)

def hubEdge (N : Finset Shell) (a b : Vertex) : Prop :=
  ∃ v∈N,(a.val=7 ∧ b.val=v.val) ∨ (b.val=7 ∧ a.val=v.val)

def Adj (M : Finset Chord) (N : Finset Shell) (a b : Vertex) : Prop :=
  rimEdge a b ∨ chordEdge M a b ∨ hubEdge N a b

instance (a b : Vertex) : Decidable (rimEdge a b) := by unfold rimEdge; infer_instance
instance (M : Finset Chord) : Decidable (Matching M) := by unfold Matching; infer_instance
instance (M : Finset Chord) (a b : Vertex) : Decidable (chordEdge M a b) := by
  unfold chordEdge
  infer_instance
instance (N : Finset Shell) (a b : Vertex) : Decidable (hubEdge N a b) := by
  unfold hubEdge
  infer_instance
instance (M : Finset Chord) (N : Finset Shell) (a b : Vertex) :
    Decidable (Adj M N a b) := by unfold Adj; infer_instance

def commonNeighbors (M : Finset Chord) (N : Finset Shell) (a b : Vertex) :
    Finset Vertex := Finset.univ.filter (fun v=>Adj M N a v ∧ Adj M N b v)

def shellVertex (v : Shell) : Vertex := ⟨v.val,by have := v.isLt; omega⟩

def shellNeighbors (M : Finset Chord) (v : Shell) : Finset Shell :=
  Finset.univ.filter (fun w=>Adj M ∅ (shellVertex v) (shellVertex w))

def Incidences (M : Finset Chord) (N : Finset Shell) : Prop :=
  ∀ a b : Vertex,Adj M N a b→
    (commonNeighbors M N a b).card=(if rimEdge a b then 1 else 2)

instance (M : Finset Chord) (N : Finset Shell) : Decidable (Incidences M N) := by
  unfold Incidences
  infer_instance

def allMatchings : Finset (Finset Chord) := possibleChords.powerset.filter Matching

/-- Role 0 has five spokes and ears at 0 and 3; role 1 has six spokes
and its ear at 0; role 2 is the complete seven-wheel. -/
def roleEars (k : Fin 3) : Finset Shell :=
  if k=0 then {0,3} else if k=1 then {0} else ∅

def roleNeighbors (k : Fin 3) : Finset Shell :=
  Finset.univ \ roleEars k

/-- An ear removes one spoke and joins its two cyclic neighbors. -/
def earChord (v : Shell) : Chord :=
  let a : Shell := ⟨(v.val + 6) % 7, by omega⟩
  let b : Shell := ⟨(v.val + 1) % 7, by omega⟩
  (min a b,max a b)

def roleChords (k : Fin 3) : Finset Chord :=
  (roleEars k).image earChord

def turnVertex (shift : Shell) (reverse : Bool) (v : Shell) : Shell :=
  ⟨(if reverse then shift.val+7-v.val else shift.val+v.val)%7,by omega⟩

def turnChord (shift : Shell) (reverse : Bool) (e : Chord) : Chord :=
  (min (turnVertex shift reverse e.1) (turnVertex shift reverse e.2),
   max (turnVertex shift reverse e.1) (turnVertex shift reverse e.2))

def SameRole (k : Fin 3) (M : Finset Chord) (N : Finset Shell) : Prop :=
  ∃ shift : Shell,∃ reverse : Bool,
    M=(roleChords k).image (turnChord shift reverse) ∧
    N=(roleNeighbors k).image (turnVertex shift reverse)

instance (k : Fin 3) (M : Finset Chord) (N : Finset Shell) : Decidable (SameRole k M N) := by
  unfold SameRole
  infer_instance

def CatalogComplete : Prop :=
  ∀ M∈allMatchings,∀ N : Finset Shell,4≤N.card→Incidences M N→
    ∃ k : Fin 3,SameRole k M N

/-- Decide the bounded quantifier by traversing its actual finset, instead
of enumerating every subset of the ambient ordered-pair type. -/
instance : Decidable CatalogComplete := by
  unfold CatalogComplete
  exact Finset.decidableDforallFinset

def check : Bool :=
  allMatchings.checkAll fun M =>
    decide (∀ N : Finset Shell, 4 ≤ N.card → Incidences M N → ∃ k : Fin 3, SameRole k M N)

def MatchingDegreeSpec : Prop :=
  ∀ M ∈ possibleChords.powerset,
    Matching M ↔ ∀ v : Shell, (shellNeighbors M v).card ≤ 3

instance : Decidable MatchingDegreeSpec := by
  unfold MatchingDegreeSpec
  exact Finset.decidableDforallFinset

def matchingDegreeCheck : Bool :=
  possibleChords.powerset.checkAll fun M =>
    decide (Matching M ↔ ∀ v : Shell, (shellNeighbors M v).card ≤ 3)

theorem matching_iff_shell_degree_of_check (hc : matchingDegreeCheck = true)
    (M : Finset Chord) (hM : M ∈ possibleChords.powerset) :
    Matching M ↔ ∀ v : Shell, (shellNeighbors M v).card ≤ 3 := by
  have h : MatchingDegreeSpec := by
    simpa only [MatchingDegreeSpec, matchingDegreeCheck, Finset.checkAll_eq_true, decide_eq_true_eq] using hc
  exact h M hM

/-- The complete finite gate, with semantic graph hypotheses. -/
theorem sound (hc : check=true) {M : Finset Chord} {N : Finset Shell}
    (hM : M⊆possibleChords) (hmatching : Matching M)
    (hdegree : 4≤N.card) (hincidence : Incidences M N) :
    ∃ k : Fin 3,SameRole k M N := by
  have h : CatalogComplete := by
    simpa only [CatalogComplete, check, Finset.checkAll_eq_true, decide_eq_true_eq] using hc
  exact h M (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM,hmatching⟩)
    N hdegree hincidence

/-- Sorting after a genuine dihedral map retains unordered edge identity. -/
theorem possibleChords_spec : ∀ e : Chord,
    e∈possibleChords ↔ e.1<e.2 ∧
      (e.1.val+1)%7≠e.2.val ∧ (e.2.val+1)%7≠e.1.val := by
  intro e
  simp [possibleChords]

theorem turnVertex_bijective : ∀ shift : Shell,∀ reverse : Bool,
    Function.Bijective (turnVertex shift reverse) := by decide +kernel

def turnFull (shift : Shell) (reverse : Bool) (v : Vertex) : Vertex :=
  if h:v.val<7 then
    ⟨(turnVertex shift reverse ⟨v.val,h⟩).val,by
      have := (turnVertex shift reverse ⟨v.val,h⟩).isLt
      omega⟩
  else 7

theorem turnFull_bijective : ∀ shift : Shell,∀ reverse : Bool,
    Function.Bijective (turnFull shift reverse) := by decide +kernel

/-- The catalog symmetry acts on the whole physical adjacency graph,
including the hub, rather than just on a displayed shell-chord picture. -/
theorem role_adjacency_transport : ∀ (k : Fin 3) (shift : Shell) (reverse : Bool)
    (a b : Vertex),
    Adj ((roleChords k).image (turnChord shift reverse))
      ((roleNeighbors k).image (turnVertex shift reverse))
      (turnFull shift reverse a) (turnFull shift reverse b) ↔
        Adj (roleChords k) (roleNeighbors k) a b := by decide +kernel

theorem role_degree : ∀ k : Fin 3,(roleNeighbors k).card=k.val+5 := by decide +kernel

theorem adjacency_shell_independent : ∀ (M : Finset Chord) (N : Finset Shell)
    (v w : Shell),Adj M N (shellVertex v) (shellVertex w) ↔
      Adj M ∅ (shellVertex v) (shellVertex w) := by
  intro M N v w
  have hv:=v.isLt
  have hw:=w.isLt
  have nohub : ¬hubEdge N (shellVertex v) (shellVertex w) := by
    rintro ⟨u,hu,h⟩
    rcases h with h | h <;> dsimp [shellVertex] at h <;> omega
  have nohubempty : ¬hubEdge ∅ (shellVertex v) (shellVertex w) := by
    simp [hubEdge]
  simp only [Adj,nohub,nohubempty,or_false]

noncomputable section
open scoped Classical

def pullChords (A : Vertex→Vertex→Prop) : Finset Chord :=
  possibleChords.filter (fun e=>A (shellVertex e.1) (shellVertex e.2))

def pullNeighbors (A : Vertex→Vertex→Prop) : Finset Shell :=
  Finset.univ.filter (fun v=>A 7 (shellVertex v))

theorem pullChords_subset (A : Vertex→Vertex→Prop) : pullChords A⊆possibleChords :=
  Finset.filter_subset _ _

/-- Reconstructing the whole adjacency relation from its shell diagonals
and hub neighbors preserves each original labeled pair. -/
theorem pull_adjacency (A : Vertex→Vertex→Prop)
    (hsym : ∀ a b,A a b→A b a) (hloop : ∀ a,¬A a a)
    (hrim : ∀ a b,rimEdge a b→A a b) (a b : Vertex) :
    Adj (pullChords A) (pullNeighbors A) a b ↔ A a b := by
  constructor
  · rintro (hr | hc | hh)
    · exact hrim a b hr
    · obtain ⟨e,he,hab | hab⟩ := hc
      · have hA := (Finset.mem_filter.mp he).2
        have ha : a = shellVertex e.1 := Fin.ext hab.1
        have hb : b = shellVertex e.2 := Fin.ext hab.2
        simpa only [ha,hb] using hA
      · have hA := (Finset.mem_filter.mp he).2
        have ha : a = shellVertex e.2 := Fin.ext hab.1
        have hb : b = shellVertex e.1 := Fin.ext hab.2
        exact hsym _ _ (by simpa only [ha,hb] using hA)
    · obtain ⟨v,hv,hab | hab⟩ := hh
      · have hA := (Finset.mem_filter.mp hv).2
        have ha : a = (7 : Vertex) := Fin.ext hab.1
        have hb : b = shellVertex v := Fin.ext hab.2
        simpa only [ha,hb] using hA
      · have hA := (Finset.mem_filter.mp hv).2
        have hb : b = (7 : Vertex) := Fin.ext hab.1
        have ha : a = shellVertex v := Fin.ext hab.2
        exact hsym _ _ (by simpa only [ha,hb] using hA)
  · intro hab
    by_cases hr : rimEdge a b
    · exact Or.inl hr
    · right
      by_cases ha : a.val < 7
      · by_cases hb : b.val < 7
        · left
          let av : Shell := ⟨a.val,ha⟩
          let bv : Shell := ⟨b.val,hb⟩
          have hne : av ≠ bv := by
            intro he
            have heval : av.val = bv.val := congrArg (fun v : Shell => v.val) he
            have he' : a = b := Fin.ext heval
            exact hloop a (by simpa only [←he'] using hab)
          have hab' : (av.val+1)%7 ≠ bv.val := by
            intro hstep
            exact hr ⟨ha,hb,Or.inl hstep⟩
          have hba' : (bv.val+1)%7 ≠ av.val := by
            intro hstep
            exact hr ⟨ha,hb,Or.inr hstep⟩
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hm : (av,bv) ∈ possibleChords :=
              (possibleChords_spec _).mpr ⟨hlt,hab',hba'⟩
            have hm' : (av,bv) ∈ pullChords A :=
              Finset.mem_filter.mpr ⟨hm,hab⟩
            exact ⟨(av,bv),hm',Or.inl ⟨rfl,rfl⟩⟩
          · have hm : (bv,av) ∈ possibleChords :=
              (possibleChords_spec _).mpr ⟨hlt,hba',hab'⟩
            have hm' : (bv,av) ∈ pullChords A :=
              Finset.mem_filter.mpr ⟨hm,hsym _ _ hab⟩
            exact ⟨(bv,av),hm',Or.inr ⟨rfl,rfl⟩⟩
        · right
          let av : Shell := ⟨a.val,ha⟩
          have hb7 : b.val = 7 := by have := b.isLt; omega
          have hv : av ∈ pullNeighbors A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
              have hb' : b = (7 : Vertex) := Fin.ext hb7
              have hav : shellVertex av = a := Fin.ext rfl
              simpa only [hb',hav] using hsym _ _ hab⟩
          exact ⟨av,hv,Or.inr ⟨hb7,rfl⟩⟩
      · by_cases hb : b.val < 7
        · right
          let bv : Shell := ⟨b.val,hb⟩
          have ha7 : a.val = 7 := by have := a.isLt; omega
          have hv : bv ∈ pullNeighbors A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
              have ha' : a = (7 : Vertex) := Fin.ext ha7
              have hbv : shellVertex bv = b := Fin.ext rfl
              simpa only [ha',hbv] using hab⟩
          exact ⟨bv,hv,Or.inl ⟨ha7,rfl⟩⟩
        · have he : a = b := by
            apply Fin.ext
            have := a.isLt
            have := b.isLt
            omega
          exact False.elim (hloop a (by simpa only [←he] using hab))


end


end DiskCovering.N25.Lower.Classification.B17CoreCatalog
