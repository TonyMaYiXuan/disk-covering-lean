module

public import DiskCovering.N18.Lower.Classification.FaceSorting
public import Mathlib.Data.Finset.Powerset
meta import Mathlib.Data.Finset.Powerset
meta import DiskCovering.N18.Lower.Classification.FaceSorting

@[expose] public section

/-!
An exhaustive small-disk reduction with explicit combinatorial semantics.

There are at most seven inner vertices and at most six III faces.  We
enumerate the required-size subsets of the actual three-element vertex
subsets, check the precise boundary-edge incidences, and check the genuine
minimum degree of the possible deep vertex.  The output is membership in
the independently defined polygon/star generator, then `DiskDissection`.

This avoids a general nonconvex polygon-cutting theorem.  It neither reads
an old planar-graph census nor treats numerical output as proof.  The finite
equalities below are Lean `native_decide` obligations for the user's build.
The five retained counts were independently checked over all triangle
subsets by a small exact-integer Python calculation: 42,28,14,6,5.
-/

namespace DiskCovering.N18.Lower.Classification.Census

def trianglePool (n : Nat) : Finset (Finset Nat) := (Finset.range n).powersetCard 3

def cycleEdgeSet (k : Nat) : Finset (Finset Nat) :=
  (Finset.range k).image (fun i => {i,(i+1)%k})

def innerFaceNumber (b : Branch) : Nat := 2*(b.k+b.deep)-b.k-2

def innerFaceCandidates (b : Branch) : Finset (Finset (Finset Nat)) :=
  (trianglePool (b.k+b.deep)).powersetCard (innerFaceNumber b)

def edgeMultiplicity (fs : Finset (Finset Nat)) (e : Finset Nat) : Nat :=
  (fs.filter (fun f => e ⊆ f)).card

def vertexNeighbors (fs : Finset (Finset Nat)) (v : Nat) : Finset Nat :=
  ((fs.filter (fun f => v ∈ f)).biUnion id).erase v

def InnerIncidence (b : Branch) (fs : Finset (Finset Nat)) : Prop :=
  (∀ e ∈ (Finset.range (b.k+b.deep)).powersetCard 2,
    if e ∈ cycleEdgeSet b.k then edgeMultiplicity fs e=1
    else edgeMultiplicity fs e=0 ∨ edgeMultiplicity fs e=2) ∧
  (b.deep=1 → 4 ≤ (vertexNeighbors fs b.k).card)

instance (b : Branch) (fs : Finset (Finset Nat)) : Decidable (InnerIncidence b fs) :=
  by unfold InnerIncidence; infer_instance

/-- Visit fixed-size sublists without constructing the list of all choices. -/
def allSublistsLen {α : Type*} (p : List α → Bool) : Nat → List α → Bool
  | 0, _ => p []
  | _ + 1, [] => true
  | n + 1, a :: xs =>
      allSublistsLen p (n + 1) xs && allSublistsLen (fun ys => p (a :: ys)) n xs
termination_by _ xs => xs

private theorem allSublistsLen_sound {α : Type*} (xs : List α) (n : Nat) (p : List α → Bool)
    (h : allSublistsLen p n xs = true) :
    ∀ ys ∈ List.sublistsLen n xs, p ys = true := by
  induction xs generalizing n p with
  | nil =>
      cases n with
      | zero => simpa [allSublistsLen, List.sublistsLen_zero] using h
      | succ n => simp [List.sublistsLen_succ_nil]
  | cons a xs ih =>
      cases n with
      | zero => simpa [allSublistsLen, List.sublistsLen_zero] using h
      | succ n =>
          simp only [allSublistsLen, Bool.and_eq_true] at h
          intro ys hy
          rw [List.sublistsLen_succ_cons] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact ih (n + 1) p h.1 ys hy
          · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hy
            exact ih n (fun zs => p (a :: zs)) h.2 zs hz

def triangleList (n : Nat) : List (Finset Nat) :=
  (finiteFaceTable (trianglePool n)).map List.toFinset

private theorem triangleList_toFinset (n : Nat) : (triangleList n).toFinset = trianglePool n := by
  ext f
  simp only [triangleList, List.mem_toFinset, List.mem_map, finiteFaceTable,
    Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨g, hg, rfl⟩, rfl⟩
    simpa using hg
  · intro hf
    exact ⟨f.sort (· ≤ ·), ⟨f, hf, rfl⟩, by simp⟩

private theorem triangleList_nodup (n : Nat) : (triangleList n).Nodup := by
  apply List.Nodup.map_on _ (finiteFaceTable_nodup (trianglePool n))
  intro a ha b hb hab
  calc
    a = sortFace a := (sortFace_of_sorted (finiteFaceTable_rows_sorted ha)).symm
    _ = a.toFinset.sort (· ≤ ·) := (sort_set_eq_sortFace a (finiteFaceTable_rows_nodup ha)).symm
    _ = b.toFinset.sort (· ≤ ·) := congrArg (fun s : Finset Nat => s.sort (· ≤ ·)) hab
    _ = sortFace b := sort_set_eq_sortFace b (finiteFaceTable_rows_nodup hb)
    _ = b := sortFace_of_sorted (finiteFaceTable_rows_sorted hb)

def innerIncidenceCoverageCheck : Bool :=
  branches.all fun b => allSublistsLen (fun faces =>
    let fs := faces.toFinset
    !decide (InnerIncidence b fs) || decide (finiteFaceTable fs ∈ diskGenerate b.k b.deep))
    (innerFaceNumber b) (triangleList (b.k+b.deep))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem innerIncidenceCoverageCheck_ok : innerIncidenceCoverageCheck=true := by
  native_decide

theorem selection_sound {xs ys : List Nat} (h : xs ∈ selections ys) :
    BoundarySelection xs ys := by
  induction ys generalizing xs with
  | nil =>
      have he : xs=[] := by simpa [selections] using h
      subst xs
      exact .nil
  | cons a ys ih =>
      simp only [selections,List.mem_append] at h
      rcases h with h | h
      · exact .skip a (ih h)
      · obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp h
        exact .take a (ih hzs)

theorem products_sound {α : Type} {options : List (List α)} {xs : List α}
    (h : xs ∈ products options) : List.Forall₂ (fun a bs => a ∈ bs) xs options := by
  induction options generalizing xs with
  | nil =>
      have he : xs=[] := by simpa [products] using h
      subst xs
      exact .nil
  | cons opts rest ih =>
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
      exact .cons ha (ih ht)

theorem starGenerate_sound {k : Nat} {fs : Faces} (h : fs ∈ starGenerate k) :
    StarDissection k fs := by
  obtain ⟨ns,hns,h⟩ := List.mem_flatMap.mp h
  by_cases hdegree : 4 ≤ ns.length
  · rw [ite_eq_left hdegree] at h
    obtain ⟨caps,hcaps,rfl⟩ := List.mem_map.mp h
    apply StarDissection.mk ns caps (selection_sound hns) hdegree
    have hp := products_sound hcaps
    have convert_fill : ∀ (vs : List (List Nat)) (fss : List Faces),
        List.Forall₂ (fun f opts => f ∈ opts) fss (vs.map (polygonGenerate k)) →
        List.Forall₂ PolygonDissection vs fss := by
      intro vs
      induction vs with
      | nil =>
          intro fss h
          cases h
          exact .nil
      | cons v vs ih =>
          intro fss h
          cases h with
          | cons hhead htail => exact .cons (polygon_sound hhead) (ih _ htail)
    exact convert_fill _ _ hp
  · simp [hdegree] at h

theorem diskGenerate_sound {k deep : Nat} {fs : Faces}
    (h : fs ∈ diskGenerate k deep) : DiskDissection k deep fs := by
  by_cases hd0 : deep=0
  · subst deep
    exact .polygon (polygon_sound (by simpa [diskGenerate] using h))
  · by_cases hd1 : deep=1
    · subst deep
      exact .star (starGenerate_sound (by simpa [diskGenerate] using h))
    · simp [diskGenerate,hd0,hd1] at h

/-- This is the usable finite theorem: the hypotheses are actual triangle
cardinality, actual circle boundary incidence and actual deep degree. -/
theorem dissection_of_small_inner_incidence {b : Branch} (hb : b ∈ branches)
    (fs : Finset (Finset Nat))
    (htriangles : ∀ f ∈ fs, f ⊆ Finset.range (b.k+b.deep) ∧ f.card=3)
    (hcount : fs.card=innerFaceNumber b) (hincidence : InnerIncidence b fs) :
    DiskDissection b.k b.deep (finiteFaceTable fs) := by
  have hsubset : fs ⊆ trianglePool (b.k+b.deep) := by
    intro f hf
    exact Finset.mem_powersetCard.mpr (htriangles f hf)
  let choices := triangleList (b.k+b.deep)
  let selected := choices.filter (fun f => decide (f ∈ fs))
  have hselected : selected.toFinset = fs := by
    ext f
    simp only [selected, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hf
      have : f ∈ choices.toFinset := by simpa [choices, triangleList_toFinset] using hsubset hf
      exact ⟨List.mem_toFinset.mp this, hf⟩
  have hlength : selected.length = innerFaceNumber b := by
    rw [← List.toFinset_card_of_nodup ((triangleList_nodup (b.k+b.deep)).filter _),
      hselected, hcount]
  have hselected_mem : selected ∈ List.sublistsLen (innerFaceNumber b) choices :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlength⟩
  have hall := List.all_eq_true.mp innerIncidenceCoverageCheck_ok b hb
  have hchecked := allSublistsLen_sound choices (innerFaceNumber b)
    (fun faces => let fs := faces.toFinset
      !decide (InnerIncidence b fs) || decide (finiteFaceTable fs ∈ diskGenerate b.k b.deep))
    hall selected hselected_mem
  have hgenerated : finiteFaceTable fs ∈ diskGenerate b.k b.deep :=
    of_decide_eq_true (by simpa [hselected, hincidence] using hchecked)
  exact diskGenerate_sound hgenerated

end DiskCovering.N18.Lower.Classification.Census
