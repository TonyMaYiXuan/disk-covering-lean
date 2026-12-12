module

public import DiskCovering.N29.Lower.B15.K11.CensusExhaust

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus

def interiorSite (i : Fin 3) : Site := ⟨11+i.val,by omega⟩

def vertexCounts (s : Complex) : Vector Nat 3 :=
  Vector.ofFn fun i => atVertex s (interiorSite i)

def addVertexCounts (degree : Vector Nat 3) (f : Face) : Vector Nat 3 :=
  Vector.ofFn fun i => degree.get i + if interiorSite i ∈ f then 1 else 0

def withinDegreeReach (degree : Vector Nat 3) (remaining : Nat) : Prop :=
  ∀ i : Fin 3, degree.get i ≤ 8 ∧ 5 ≤ degree.get i + remaining

instance (degree : Vector Nat 3) (remaining : Nat) : Decidable (withinDegreeReach degree remaining) := by
  unfold withinDegreeReach
  infer_instance

private theorem get_counts (s : Complex) (i : Fin 3) :
    (vertexCounts s).get i = atVertex s (interiorSite i) := by
  simp only [vertexCounts, Vector.get, Vector.ofFn, Array.getElem_ofFn]
  rfl

private theorem counts_step (s : Complex) (f : Face) (i : Site) (fresh : f ∉ s) :
    atVertex (insert f s) i = atVertex s i + if i ∈ f then 1 else 0 := by
  unfold atVertex
  rw [Finset.filter_insert]
  by_cases contains : i ∈ f
  · have missing : f ∉ s.filter (fun face => i ∈ face) :=
      fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left contains, Finset.card_insert_of_notMem missing, ite_eq_left contains]
  · rw [ite_eq_right contains, ite_eq_right contains, Nat.add_zero]

theorem vertexCounts_insert (s : Complex) (f : Face) (fresh : f ∉ s) :
    addVertexCounts (vertexCounts s) f = vertexCounts (insert f s) := by
  apply Vector.ext
  intro j bound
  change (addVertexCounts (vertexCounts s) f).get ⟨j,bound⟩ =
    (vertexCounts (insert f s)).get ⟨j,bound⟩
  have read :
      (addVertexCounts (vertexCounts s) f).get ⟨j,bound⟩ =
        (vertexCounts s).get ⟨j,bound⟩ + if interiorSite ⟨j,bound⟩ ∈ f then 1 else 0 := by
    simp only [addVertexCounts, Vector.get, Vector.ofFn, Array.getElem_ofFn]
    rfl
  rw [read, get_counts, get_counts, counts_step s f _ fresh]


private theorem count_growth (s : Complex) (f : Face) (i : Site) :
    atVertex s i ≤ atVertex (insert f s) i ∧ atVertex (insert f s) i ≤ atVertex s i + 1 := by
  by_cases hit : f ∈ s
  · simp [Finset.insert_eq_of_mem hit]
  · rw [counts_step s f i hit]
    split <;> omega

theorem search_of_unreachable_degree (s : Complex) (remaining : Nat)
    (bad : ¬withinDegreeReach (vertexCounts s) remaining) : search s remaining = true := by
  induction remaining generalizing s with
  | zero =>
    have invalid : ¬required s := by
      intro good
      apply bad
      intro i
      have atSite := good.2.2.2.2.2.2 (interiorSite i) (by change 11 ≤ 11+i.val; omega)
      simpa only [get_counts, Nat.add_zero] using atSite.symm
    simp [search,invalid]
  | succ remaining ih =>
    rw [search]
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro f _
    apply ih
    intro child
    apply bad
    intro i
    obtain ⟨upper,lower⟩ := child i
    simp only [get_counts] at upper lower ⊢
    obtain ⟨mono, step⟩ := count_growth s f (interiorSite i)
    omega

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
