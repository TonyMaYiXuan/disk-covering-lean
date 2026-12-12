module

public import DiskCovering.N27.Lower.Combinatorics.FiniteSubsetCheck
public import DiskCovering.N27.Lower.Classification.OneDeepCentralData
public import DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates

@[expose] public section

/-! Complete finite central families for one deep label.  All labels are
fixed throughout a family: shell labels are `0,...,n-1`, and the same
last label is the unique deep site in every star face.  The recursion
chooses an entire triangulation on each neighbor gap and unions the full
face sets.  It is a finite generator, not a certificate field asserting
that some unspecified actual graph is classified. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator
open DiskCovering.N27.Lower.Classification.ShellArcData DiskCovering.N27.Lower.Classification.OneDeepCentralData

abbrev Label (n : ℕ) := Fin (n+1)
abbrev Face (n : ℕ) := Finset (Label n)
abbrev Complex (n : ℕ) := Finset (Face n)

def shellLabel {n : ℕ} (i : Fin n) : Label n := i.castAdd 1
def deepLabel (n : ℕ) : Label n := Fin.natAdd n (0 : Fin 1)

def polygonMap {n : ℕ} (a : Fin n) (i : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex) : Label n :=
  shellLabel (point a i.val)

def polygonImage {n : ℕ} (a : Fin n) (T : Finset DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) : Complex n :=
  T.image (fun f => f.image (polygonMap a))

def polygonChoices {n : ℕ} (hn : n≤12) (a b : Fin n) : Finset (Complex n) :=
  (DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations 12 0 (DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height hn (endpoint a b))).image
    (polygonImage a)

def star {n : ℕ} (N : Finset (Fin n)) : Complex n :=
  (gaps N).image (fun ab => {deepLabel n,shellLabel ab.1,shellLabel ab.2})

def assemble {n : ℕ} (hn : n≤12) (N : Finset (Fin n)) :
    List (Fin n×Fin n) → Finset (Complex n)
  | [] => {star N}
  | ab::rest => ((polygonChoices hn ab.1 ab.2).product (assemble hn N rest)).image
      (fun FT => FT.1∪FT.2)

def gapsList {n : ℕ} (N : Finset (Fin n)) : List (Fin n×Fin n) :=
  (List.finRange n).flatMap (fun a =>
    ((List.finRange n).filter (fun b => decide ((a,b)∈gaps N))).map (fun b => (a,b)))

theorem mem_gapsList {n : ℕ} (N : Finset (Fin n)) (ab : Fin n×Fin n) :
    ab∈gapsList N ↔ ab∈gaps N := by
  rcases ab with ⟨a,b⟩
  simp [gapsList]

def choices {n : ℕ} (hn : n≤12) (N : Finset (Fin n)) : Finset (Complex n) :=
  assemble hn N (gapsList N)

def all {n : ℕ} (hn : n≤12) (degree : ℕ) : Finset (Complex n) :=
  (Finset.univ.filter (fun N : Finset (Fin n) => degree≤N.card)).biUnion (choices hn)

def selected {n : ℕ} (N : Finset (Fin n)) (T : Fin n×Fin n → Complex n) :
    List (Fin n×Fin n) → Complex n
  | [] => star N
  | ab::rest => T ab∪selected N T rest

theorem selected_mem {n : ℕ} (hn : n≤12) (N : Finset (Fin n))
    (T : Fin n×Fin n → Complex n) (L : List (Fin n×Fin n))
    (hT : ∀ ab∈L,T ab∈polygonChoices hn ab.1 ab.2) :
    selected N T L∈assemble hn N L := by
  induction L with
  | nil => simp only [selected,assemble,Finset.mem_singleton]
  | cons ab L ih =>
      have hfirst := hT ab List.mem_cons_self
      have hrest := ih (fun p hp => hT p (List.mem_cons_of_mem _ hp))
      exact Finset.mem_image.mpr ⟨(T ab,selected N T L),Finset.mem_product.mpr ⟨hfirst,hrest⟩,rfl⟩

theorem selected_eq_union {n : ℕ} (N : Finset (Fin n))
    (T : Fin n×Fin n → Complex n) (L : List (Fin n×Fin n)) :
    selected N T L=star N∪L.toFinset.biUnion T := by
  induction L with
  | nil => simp [selected]
  | cons ab L ih =>
      simp only [selected,ih,List.toFinset_cons,Finset.biUnion_insert]
      ext f
      simp only [Finset.mem_union]
      tauto

theorem choices_complete {n : ℕ} (hn : n≤12) (N : Finset (Fin n))
    (T : Fin n×Fin n → Complex n)
    (hT : ∀ ab∈gaps N,T ab∈polygonChoices hn ab.1 ab.2) :
    star N∪(gaps N).biUnion T∈choices hn N := by
  have h := selected_mem hn N T (gapsList N) (by
    intro ab hab
    exact hT ab ((mem_gapsList N ab).mp hab))
  have hg : (gapsList N).toFinset=gaps N := by
    ext ab
    rw [List.mem_toFinset,mem_gapsList]
  simpa only [choices,selected_eq_union,hg] using h

theorem all_complete {n : ℕ} (hn : n≤12) (degree : ℕ) (N : Finset (Fin n))
    (hdegree : degree≤N.card) (T : Fin n×Fin n → Complex n)
    (hT : ∀ ab∈gaps N,T ab∈polygonChoices hn ab.1 ab.2) :
    star N∪(gaps N).biUnion T∈all hn degree :=
  Finset.mem_biUnion.mpr ⟨N,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdegree⟩,
    choices_complete hn N T hT⟩

theorem star_induced {n : ℕ} (N : Finset (Fin n)) :
    star N=(Finset.univ.filter (fun ab : Fin n×Fin n => InducedAdjacent N ab.1 ab.2)).image
      (fun ab => {deepLabel n,shellLabel ab.1,shellLabel ab.2}) := by
  ext f
  constructor
  · intro hf
    obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨ab,Finset.mem_filter.mpr ⟨Finset.mem_univ _,gap_induced hab⟩,rfl⟩
  · intro hf
    obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp hf
    have h := (Finset.mem_filter.mp hab).2
    rcases h.2.2.2 with hleft | hright
    · exact Finset.mem_image.mpr ⟨ab,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h.1,h.2.1,h.2.2.1,hleft⟩,rfl⟩
    · refine Finset.mem_image.mpr ⟨(ab.2,ab.1),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h.2.1,h.1,h.2.2.1.symm,hright⟩,?_⟩
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto

def polygonChoicesList {n : ℕ} (hn : n ≤ 12) (a b : Fin n) : List (Complex n) :=
  (DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulationsList 12 0 (DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height hn (endpoint a b))).map
    (polygonImage a)

theorem mem_polygonChoicesList {n : ℕ} (hn : n ≤ 12) (a b : Fin n) (T : Complex n) :
    T ∈ polygonChoicesList hn a b ↔ T ∈ polygonChoices hn a b := by
  simp only [polygonChoicesList, polygonChoices, List.mem_map, Finset.mem_image,
    DiskCovering.N27.Lower.Classification.OneDeepPolygon.mem_triangulationsList]

def assembleList {n : ℕ} (hn : n ≤ 12) (N : Finset (Fin n)) :
    List (Fin n × Fin n) → List (Complex n)
  | [] => [star N]
  | ab :: rest =>
      (polygonChoicesList hn ab.1 ab.2).flatMap (fun F =>
        (assembleList hn N rest).map (fun T => F ∪ T))

theorem mem_assembleList {n : ℕ} (hn : n ≤ 12) (N : Finset (Fin n))
    (L : List (Fin n × Fin n)) (T : Complex n) :
    T ∈ assembleList hn N L ↔ T ∈ assemble hn N L := by
  induction L generalizing T with
  | nil => simp [assembleList, assemble]
  | cons ab rest ih =>
      simp only [assembleList, assemble, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨F, hF, U, hU, rfl⟩
        exact ⟨(F, U), Finset.mem_product.mpr
          ⟨(mem_polygonChoicesList hn ab.1 ab.2 F).mp hF, (ih U).mp hU⟩, rfl⟩
      · rintro ⟨⟨F, U⟩, hFU, rfl⟩
        obtain ⟨hF, hU⟩ := Finset.mem_product.mp hFU
        exact ⟨F, (mem_polygonChoicesList hn ab.1 ab.2 F).mpr hF, U, (ih U).mpr hU, rfl⟩

def choicesList {n : ℕ} (hn : n ≤ 12) (N : Finset (Fin n)) : List (Complex n) :=
  assembleList hn N (gapsList N)

theorem mem_choicesList {n : ℕ} (hn : n ≤ 12) (N : Finset (Fin n)) (T : Complex n) :
    T ∈ choicesList hn N ↔ T ∈ choices hn N :=
  mem_assembleList hn N (gapsList N) T

def allList {n : ℕ} (hn : n ≤ 12) (degree : ℕ) : List (Complex n) :=
  ((Combinatorics.FiniteSubsetCheck.subsetsOf (List.finRange n)).filter (fun N => decide (degree ≤ N.card))).flatMap
    (choicesList hn)

theorem mem_allList {n : ℕ} (hn : n ≤ 12) (degree : ℕ) (T : Complex n) :
    T ∈ allList hn degree ↔ T ∈ all hn degree := by
  simp only [allList, all, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_choicesList]
  constructor
  · rintro ⟨N, ⟨_, hd⟩, hT⟩
    exact ⟨N, hd, hT⟩
  · rintro ⟨N, hd, hT⟩
    refine ⟨N, ⟨(Combinatorics.FiniteSubsetCheck.mem_subsetsOf (List.finRange n) N).mpr ?_, hd⟩, hT⟩
    intro x _
    exact List.mem_toFinset.mpr (List.mem_finRange x)

end DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator
