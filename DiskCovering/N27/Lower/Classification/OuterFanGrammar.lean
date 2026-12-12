module

public import DiskCovering.N27.Lower.Classification.OneDeepGrammar
meta import DiskCovering.N27.Lower.Classification.OneDeepGrammar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section


/-! Bounded Catalan recognition for the genuine outer sector.

A sector has at most seven vertices. All graphs containing the complete
polygon boundary are considered, including arbitrary extra owner chords.
Every subset of their true three-cliques is tested. Its F₂ boundary must
be the polygon boundary, and its triangles must admit orientations with
no repeated directed edge, as ORIGINAL positive Voronoi faces do.

The orientation condition is indispensable: seven vertices admit a
nonorientable seven-triangle counterexample to the parity-only statement.
The output is the literal triangle Catalan recursion used by the parent
generator. It is not a claim that all actual OO edges must be retained.

All new finite evaluations await the user's fixed local Lean toolchain.
-/
namespace DiskCovering.N27.Lower.Classification.OuterFanGrammar
open DiskCovering.Geometry.Basic (length)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Triangle (n : ℕ) := Fin n × Fin n × Fin n
abbrev Faces (n : ℕ) := Finset (Triangle n)
abbrev Graph (n : ℕ) := Finset (Edge n)

def edge {n : ℕ} (a b : Fin n) : Edge n := (min a b,max a b)

def allEdges (n : ℕ) : Graph n := Finset.univ.filter (fun e => e.1 < e.2)

def boundary (n : ℕ) : Graph n := Finset.univ.filter (fun e : Edge n =>
  e.1 < e.2 ∧ (e.1.val+1=e.2.val ∨ (e.1.val=0 ∧ e.2.val+1=n)))

def triangleEdges {n : ℕ} (t : Triangle n) : Graph n :=
  {edge t.1 t.2.1,edge t.2.1 t.2.2,edge t.1 t.2.2}

def triangles {n : ℕ} (G : Graph n) : Faces n := Finset.univ.filter (fun t =>
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ triangleEdges t ⊆ G)

def count {n : ℕ} (F : Faces n) (e : Edge n) : ℕ :=
  (F.filter (fun t => e ∈ triangleEdges t)).card

def Incidence {n : ℕ} (G : Graph n) : Prop :=
  ∀ e ∈ allEdges n, count (triangles G) e ≤ 2 ∧
    (e ∈ boundary n → count (triangles G) e = 1)

instance {n : ℕ} (G : Graph n) : Decidable (Incidence G) :=
  decidable_of_iff
    ((allEdges n).checkAll (fun e =>
      decide (count (triangles G) e ≤ 2 ∧
        (e ∈ boundary n → count (triangles G) e = 1))) = true)
    (by simp [Incidence, imp_iff_not_or])

/-- These are full actual spoke incidences, not degrees of a selected
necessary subnet. Vertex zero is the single shell vertex. -/
def ShellIncidence {n : ℕ} (G : Graph n) : Prop :=
  ∀ e ∈ G, e.1.val = 0 →
    count (triangles G) e = if e ∈ boundary n then 1 else 2

instance {n : ℕ} (G : Graph n) : Decidable (ShellIncidence G) :=
  decidable_of_iff
    (G.checkAll (fun e =>
      decide (e.1.val = 0 →
        count (triangles G) e = if e ∈ boundary n then 1 else 2)) = true)
    (by simp [ShellIncidence, imp_iff_not_or])

def RetainsShell {n : ℕ} (G : Graph n) (F : Faces n) : Prop :=
  ∀ e ∈ G, e.1.val = 0 → ∃ t ∈ F, e ∈ triangleEdges t

instance {n : ℕ} (G : Graph n) (F : Faces n) : Decidable (RetainsShell G F) :=
  decidable_of_iff
    (G.checkAll (fun e =>
      !decide (e.1.val = 0) || F.checkAny (fun t => decide (e ∈ triangleEdges t))) = true)
    (by simp [RetainsShell, imp_iff_not_or])

def fills {n : ℕ} (F : Faces n) : Bool :=
  (allEdges n).checkAll (fun e =>
    decide (count F e % 2 = if e ∈ boundary n then 1 else 0))

def directed {n : ℕ} (t : Triangle n) (reverse : Bool) : Graph n :=
  if reverse then {(t.1,t.2.2),(t.2.2,t.2.1),(t.2.1,t.1)}
  else {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}

def UniqueDirections {n : ℕ} (F flips : Faces n) : Prop :=
  ∀ e : Edge n,
    (F.filter (fun t => e ∈ directed t (decide (t ∈ flips)))).card ≤ 1

instance {n : ℕ} (F flips : Faces n) : Decidable (UniqueDirections F flips) := by
  unfold UniqueDirections
  infer_instance

/-- Enumerate only subsets of this actual small face family, not the
universe of all possible triangle orientations. -/
def orientable {n : ℕ} (F : Faces n) : Bool :=
  F.powerset.checkAny (fun flips => decide (UniqueDirections F flips))

theorem orientable_of_directions {n : ℕ} (F flips : Faces n)
    (hsub : flips ⊆ F) (hu : UniqueDirections F flips) : orientable F = true :=
  (Finset.checkAny_eq_true _ _).mpr ⟨flips,Finset.mem_powerset.mpr hsub,decide_eq_true hu⟩

/-- The same first-last-side Catalan recursion as parents.triangulations.
All list accesses use proved bounds; no fallback labels are inserted. -/
def polygonFaces {n : ℕ} : ℕ → List (Fin n) → List (Faces n)
  | 0, path => if path.length ≤ 2 then [∅] else []
  | fuel+1, path =>
      if hsmall : path.length ≤ 2 then [∅]
      else
        let first := path.get ⟨0,by omega⟩
        let last := path.get ⟨path.length-1,by omega⟩
        (List.finRange (path.length-2)).flatMap (fun j =>
          let pivot := path.get ⟨j.val+1,by have := j.isLt; omega⟩
          (polygonFaces fuel (path.take (j.val+2))).flatMap (fun left =>
            (polygonFaces fuel (path.drop (j.val+1))).map (fun right =>
              insert (first,pivot,last) (left ∪ right))))

def catalog (n : ℕ) : Finset (Faces n) :=
  (polygonFaces n (List.finRange n)).toFinset

def catalogCardCheck (n : ℕ) : Bool :=
  (catalog n).checkAll (fun F => decide (F.card + 2 = n))

theorem catalog_cards_checked :
    catalogCardCheck 3 = true ∧ catalogCardCheck 4 = true ∧
      catalogCardCheck 5 = true ∧ catalogCardCheck 6 = true ∧
      catalogCardCheck 7 = true := by native_decide

theorem catalog_card {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (F : Faces n) (hF : F ∈ catalog n) : F.card+2=n := by
  have hc : catalogCardCheck n = true := by
    have hn : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact catalog_cards_checked.1
    · exact catalog_cards_checked.2.1
    · exact catalog_cards_checked.2.2.1
    · exact catalog_cards_checked.2.2.2.1
    · exact catalog_cards_checked.2.2.2.2
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hc F hF)

def check (n : ℕ) : Bool :=
  ((allEdges n \ boundary n).powerset).checkAll fun chords =>
    let G := boundary n ∪ chords
    !decide (Incidence G) ||
      ((triangles G).powerset).checkAll fun F =>
        !(fills F && orientable F) ||
          decide (F ∈ catalog n ∧ (ShellIncidence G → RetainsShell G F))

theorem three_checked : check 3 = true := by native_decide
theorem four_checked : check 4 = true := by native_decide
theorem five_checked : check 5 = true := by native_decide
theorem six_checked : check 6 = true := by native_decide
theorem seven_checked : check 7 = true := by native_decide

/-- Every orientable original-face filling under the actual pair bounds
is one of the complete literal Catalan choices. This gate permits extra
OO edges in G; its conclusion keeps the exact filled face family. -/
theorem check_sound {n : ℕ} (hsmall : 3 ≤ n) (hlarge : n ≤ 7)
    (G : Graph n) (hG : G ⊆ allEdges n) (hboundary : boundary n ⊆ G)
    (hinc : Incidence G) (F : Faces n) (hF : F ⊆ triangles G)
    (hfill : fills F = true) (horient : orientable F = true) :
    F ∈ catalog n ∧ (ShellIncidence G → RetainsShell G F) := by
  have hc : check n = true := by
    have hn : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact three_checked
    · exact four_checked
    · exact five_checked
    · exact six_checked
    · exact seven_checked
  have hsub : G \ boundary n ⊆ allEdges n \ boundary n := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨hG (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩
  have hh := (Finset.checkAll_eq_true _ _).mp hc (G \ boundary n) (Finset.mem_powerset.mpr hsub)
  have hgraph : boundary n ∪ (G \ boundary n) = G := by
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h => h.elim (hboundary ·) And.left,
      fun h => by by_cases hb : e ∈ boundary n <;> tauto⟩
  dsimp only at hh
  rw [hgraph] at hh
  have hh' : ((triangles G).powerset).checkAll (fun F =>
      !(fills F && orientable F) ||
        decide (F ∈ catalog n ∧ (ShellIncidence G → RetainsShell G F))) = true := by
    simpa [hinc] using hh
  have hF' := (Finset.checkAll_eq_true _ _).mp hh' F (Finset.mem_powerset.mpr hF)
  exact of_decide_eq_true (by simpa [hfill,horient] using hF')

/-- In particular the bounded extraction cannot erase an original OI
edge once the actual shell-link incidence has been transported. Extra
pure OO edges are allowed, and do not affect nonowner degrees. -/
theorem all_shell_edges_retained {n : ℕ} (hsmall : 3 ≤ n) (hlarge : n ≤ 7)
    (G : Graph n) (hG : G ⊆ allEdges n) (hboundary : boundary n ⊆ G)
    (hinc : Incidence G) (hspoke : ShellIncidence G)
    (F : Faces n) (hF : F ⊆ triangles G)
    (hfill : fills F = true) (horient : orientable F = true) : RetainsShell G F :=
  (check_sound hsmall hlarge G hG hboundary hinc F hF hfill horient).2 hspoke










end DiskCovering.N27.Lower.Classification.OuterFanGrammar
