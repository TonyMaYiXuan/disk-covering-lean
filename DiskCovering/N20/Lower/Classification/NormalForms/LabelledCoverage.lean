module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

@[expose] public section

/-!
A supplementary complete entrance retaining the actual circle labels.

The original 36 representative-core enumeration and its 5,656,725 parameter
count are unchanged.  Here the core is one of the 336 fully labelled cores.
Window propagation is shared by all cores in a branch: the core loop occurs
only after a complete fan row has survived the actual common-window run.
Every accepted leaf still checks the entire generated face complex and the
literal `Matching.check` against the same original 64,432 target records.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms

open DiskCovering.N20.Lower.Classification.CoreEnumeration Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport

/-- These two fixed label changes generate the entire action on the inner
circle.  Each computation visits the actual labelled core family once. -/
def generatorCheck (branch : Fin 5) : Bool :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  let allCores := cores c.circle c.deep
  allCores.checkAll fun F =>
    decide (mapComplex c.circle 1 false F ∈ allCores ∧ mapComplex c.circle 0 true F ∈ allCores)

theorem generatorCheck_true (branch : Fin 5) : generatorCheck branch = true := by
  revert branch; native_decide

private theorem map_zero (k : Nat) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : mapComplex k 0 false F = F := by
  have hid : vertexMap k 0 false = id := by
    funext v
    by_cases h : v < k
    · simp [vertexMap, h, Nat.mod_eq_of_lt h]
    · simp [vertexMap, h]
  simp [mapComplex, hid]

private theorem vertex_succ {k : Nat} (hk : k = 6 ∨ k = 7 ∨ k = 8)
    (s : Nat) (r : Bool) (v : Nat) :
    vertexMap k (s+1) r v = vertexMap k 1 false (vertexMap k s r v) := by
  rcases hk with rfl | rfl | rfl <;> cases r <;>
    simp only [vertexMap, Bool.false_eq_true, ite_true, ite_false] <;>
    split_ifs <;> omega

private theorem map_succ {k : Nat} (hk : k = 6 ∨ k = 7 ∨ k = 8)
    (s : Nat) (r : Bool) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) :
    mapComplex k (s+1) r F = mapComplex k 1 false (mapComplex k s r F) := by
  simp only [mapComplex, Finset.image_image, Function.comp_def]
  exact congrArg (fun f : Nat → Nat => F.image (fun t => t.image f))
    (funext (vertex_succ hk s r))

theorem labelled_core_map_mem (branch : Fin 5) {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hF : F ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep)
    (shift : Fin (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle) (reflected : Bool) :
    mapComplex (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle shift.val reflected F ∈
      cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep := by
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  have hg := generatorCheck_true branch
  unfold generatorCheck at hg
  have hg' (G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (hG : G ∈ cores c.circle c.deep) :
      mapComplex c.circle 1 false G ∈ cores c.circle c.deep ∧
      mapComplex c.circle 0 true G ∈ cores c.circle c.deep :=
    of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hg G hG)
  have h (s : Nat) : mapComplex c.circle s reflected F ∈ cores c.circle c.deep := by
    induction s with
    | zero =>
      cases reflected with
      | false => simpa only [map_zero] using hF
      | true => exact (hg' F hF).2
    | succ s ih =>
      rw [map_succ (DiskCovering.N20.Lower.Classification.CoreData.circle_cases branch)]
      exact (hg' _ ih).1
  exact h shift.val

theorem surviving_labelled_presentation_binding (branch : Fin 5) (p : Parameter)
    (hp : LabelledPresentation branch p) (M : RawMatrix)
    (hwindow : Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p))
    (horigin : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true ∨
      OriginLens.originAccept (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
        (Windows.fanNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans) M = true) :
    rowsComplex (modelRow branch p).faces =
        model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ∧
    ∃ hs : (modelRow branch p).ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
      ∃ (index : ℕ) (target : RawRecord),Matching.targets[index]? = some target ∧
        ∃ ht : target.ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
          Nonempty (Binding
            (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hs)
            (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) target ht)) := by
  obtain ⟨hmodel,hmatch⟩ :=
    surviving_labelled_presentation_matches branch p hp M hwindow hirred horigin
  have hs := Matching.valid_of_check ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1)
    (modelRow branch p) hmatch
  exact ⟨modelBinding_sound branch p hmodel,hs,
    Matching.check_sound ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hs hmatch⟩

namespace WindowGeometry

/-- The continuous window proof only needs the actual fan geometry and
the row size bounds.  In particular no core representative is substituted. -/
theorem labelled_presentation_windows {branch : Fin 5} {p : Parameter}
    (hp : LabelledPresentation branch p)
    {n : ℕ} (hB : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary = n+1)
    {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p u r)
    (hu : DiskCovering.N20.Lower.Classification.AngularGeometry.OrderedAngles u) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) :
    ∃ M,DiskCovering.N20.Lower.Classification.NormalForms.Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M ∧
      DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary M (phase u) ∧
      M.size = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary := by
  have hb := branch_boundaries branch
  have hn : 11 ≤ n ∧ n ≤ 13 := by omega
  have hfull : rowWeight p.fans = n+1 := hp.fullCycle.trans hB
  have hfan : ∀ fan ∈ p.fans,
      FanPresented ((n+1)-12) fan ∧ weight fan ≤ (n+1)-9 := by
    intro fan hf
    have h := hp.fans fan hf
    simpa only [hB] using And.intro h.1 h.2.1
  simpa only [hB] using run_sound x hn hu hr hrU hfull hfan

theorem labelled_windows_of_network {branch : Fin 5} {p : Parameter}
    (hp : LabelledPresentation branch p) {n F : ℕ}
    (hB : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary = n+1)
    {u : Fin n → ℝ} {r : ℝ} (G : Network 20 (n+1) F)
    (x : Realization G r) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hangle : ∀ i,x.anchor i=Geometry.UnitDiskVoronoi.boundaryPoint (fullAngle u i))
    (hu : DiskCovering.N20.Lower.Classification.AngularGeometry.OrderedAngles u)
    (hfaces : model (n+1) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ⊆ networkFaces G) :
    ∃ M,DiskCovering.N20.Lower.Classification.NormalForms.Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M ∧
      DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary M (phase u) ∧
      M.size = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary := by
  have hb := branch_boundaries branch
  have hn : 11 ≤ n ∧ n ≤ 13 := by omega
  exact labelled_presentation_windows hp hB
    (modelOfNetwork hn G x hr howner hangle hfaces) hu hr hrU

end WindowGeometry
end DiskCovering.N20.Lower.Classification.NormalForms
