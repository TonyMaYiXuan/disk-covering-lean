module

public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.LocalGates
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Catalog

@[expose] public section

/-! The word selects a directory once. Each relative original core has one
materialised face set and one adjacency matrix. A remaining actual ear
position is tested only after all mark-independent cuts have been tried. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.Final
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior DiskCovering.N25.Lower.B15.NonWheel.PriceModel

abbrev Pair := Fin 9 × Fin 9

def possiblePairs (w : Word) : List Pair :=
  let pairs := (List.finRange 9).flatMap fun i=>(List.finRange 9).map (fun j=>(i,j))
  pairs.filter fun p=>decide (p.1<p.2 ∧ ¬K9.Core.NineCore.rimEdge (K9.Core.NineCore.shellVertex p.1) (K9.Core.NineCore.shellVertex p.2)) &&
    (List.finRange 15).any fun z=>K9.Exterior.NineExterior.CommonSupport.seesEnd w z p.1 && K9.Exterior.NineExterior.CommonSupport.seesEnd w z p.2

def licensed (w : Word) : List Tip := K9.Exterior.NineExterior.WheelAtlas.allMarks.filter (K9.Exterior.NineExterior.WheelAtlas.possible w)

structure Graph where
  faces : Finset (Finset Nat)
  edges : DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix Bool 10 10

def diagram (t : Core) : Graph :=
  ⟨t.faces,DiskCovering.Exact.Certificate.FiniteTable.materialize (fun a b=>decide (t.edge a b))⟩

@[noinline] def diagrams : Vector Graph 462 := Vector.ofFn (fun j=>diagram (DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.at j))

def clash (unused : List Pair) (g : Graph) : Bool :=
  unused.any fun p=>g.edges.get (K9.Core.NineCore.shellVertex p.1) (K9.Core.NineCore.shellVertex p.2)

def angles (w : Word) (t : Core) (g : Graph) : Bool :=
  angleCutFaces w t g.faces || hubCutBy w t g.faces g.edges.get

def marks (i : Fin 674) (g : Graph) (v : Tip) : Bool :=
  DiskCovering.N25.Lower.B15.NonWheel.LocalGates.pricesBy i g.edges.get v || (DiskCovering.N25.Lower.B15.NonWheel.LocalGates.pathsBy i g.edges.get v || DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.wideFaces i g.faces v)

def complete (i : Fin 674) (j : Fin 462) (w : Word) (unused : List Pair) (tips : List Tip) : Bool :=
  let t := DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.at j
  let g := diagrams.get j
  clash unused g || (DiskCovering.N25.Lower.B15.NonWheel.LocalGates.cutFaces i g.faces || (angles w t g || tips.all (marks i g)))

def wordCheck (i : Fin 674) : Bool :=
  let w := K9.Exterior.NineExterior.WheelAtlas.word i
  let blocked := possiblePairs w
  let tips := licensed w
  (List.finRange 462).all fun j=>complete i j w blocked tips

def check (b : Fin 29) : Bool :=
  (List.range 24).all fun k=>
    if h : 24*b.val+k<674 then wordCheck ⟨24*b.val+k,h⟩ else true

theorem word_of_check (i : Fin 674) (complete : ∀b : Fin 29,check b=true) :
    wordCheck i=true := by
  let b : Fin 29 := ⟨i.val/24,by have := i.isLt; omega⟩
  have rem := List.all_eq_true.mp (complete b) (i.val%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eqn : 24*b.val+i.val%24=i.val := by dsimp [b]; omega
  simp only [eqn,i.isLt,dite_eq_left] at rem
  exact rem

noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15}

private theorem atlas_word (s : Source C D P hB) :
    DiskCovering.N25.Lower.B15.NonWheel.FaceWindows.W C D P hB s.map s.reversed = K9.Exterior.NineExterior.WheelAtlas.word s.key := s.word_eq

theorem actualTip (s : Source C D P hB) : s.book.mark∈licensed (K9.Exterior.NineExterior.WheelAtlas.word s.key) := by
  apply List.mem_filter.mpr
  exact ⟨K9.Exterior.NineExterior.WheelAtlas.all_marks _,atlas_word s ▸ K9.Exterior.NineExterior.WheelAtlas.genuine s.book⟩

theorem impossibleClash (s : Source C D P hB) :
    clash (possiblePairs (K9.Exterior.NineExterior.WheelAtlas.word s.key)) (diagram s.core)=false := by
  cases bad : clash (possiblePairs (K9.Exterior.NineExterior.WheelAtlas.word s.key)) (diagram s.core)
  · rfl
  obtain ⟨p,mem,edge⟩ := List.any_eq_true.mp bad
  obtain ⟨notrim,common⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2
  obtain ⟨o,_,both⟩ := List.any_eq_true.mp common
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  rw [←atlas_word s] at first second
  have actual := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp s.compatible o (List.mem_finRange o)) p.1 (List.mem_finRange p.1))
      p.2 (List.mem_finRange p.2))
  have adj : s.core.edge (K9.Core.NineCore.shellVertex p.1) (K9.Core.NineCore.shellVertex p.2) := by
    apply of_decide_eq_true
    simpa only [diagram,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] using edge
  exact ((of_decide_eq_true notrim).2 (actual ⟨first,second,adj⟩)).elim

theorem actualAngles (s : Source C D P hB) : angles (K9.Exterior.NineExterior.WheelAtlas.word s.key) s.core (diagram s.core)=false := by
  have h := DiskCovering.N25.Lower.B15.NonWheel.Source.all_angles_allowed s
  rw [atlas_word s] at h
  simpa only [angles,diagram,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,allAngles,angleCut,hubCut] using h

theorem actualMarks (s : Source C D P hB) : marks s.key (diagram s.core) s.book.mark=false := by
  have a := DiskCovering.N25.Lower.B15.NonWheel.LocalGates.prices_allowed s
  have b := DiskCovering.N25.Lower.B15.NonWheel.LocalGates.paths_allowed s
  have c := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.allowed s
  change DiskCovering.N25.Lower.B15.NonWheel.LocalGates.pricesBy s.key (fun i j=>decide (s.core.edge i j)) s.book.mark=false at a
  change DiskCovering.N25.Lower.B15.NonWheel.LocalGates.pathsBy s.key (fun i j=>decide (s.core.edge i j)) s.book.mark=false at b
  change DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.wideFaces s.key s.core.faces s.book.mark=false at c
  simp only [marks,diagram,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,a,b,c,Bool.false_or]

theorem rejected (s : Source C D P hB) (j : Fin 462) (source : s.core=DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.at j)
    (ok : wordCheck s.key=true) : False := by
  have h := List.all_eq_true.mp ok j (List.mem_finRange j)
  change complete s.key j (K9.Exterior.NineExterior.WheelAtlas.word s.key) (possiblePairs (K9.Exterior.NineExterior.WheelAtlas.word s.key)) (licensed (K9.Exterior.NineExterior.WheelAtlas.word s.key))=true at h
  have eqn : diagrams.get j=diagram s.core := by
    rw [diagrams,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,source]
  have noFace := DiskCovering.N25.Lower.B15.NonWheel.LocalGates.cut_allowed s
  change DiskCovering.N25.Lower.B15.NonWheel.LocalGates.cutFaces s.key s.core.faces=false at noFace
  have marked := actualMarks s
  dsimp only [complete] at h
  rw [eqn,←source,impossibleClash s] at h
  change (false || (DiskCovering.N25.Lower.B15.NonWheel.LocalGates.cutFaces s.key s.core.faces ||
    (angles (K9.Exterior.NineExterior.WheelAtlas.word s.key) s.core (diagram s.core) ||
      (licensed (K9.Exterior.NineExterior.WheelAtlas.word s.key)).all (marks s.key (diagram s.core)))))=true at h
  simp only [Bool.false_or,noFace,actualAngles s] at h
  have bad := List.all_eq_true.mp h s.book.mark (actualTip s)
  rw [marked] at bad
  exact Bool.false_ne_true bad

theorem impossible (s : Source C D P hB) (checked : ∀i : Fin 674,wordCheck i=true) : False := by
  obtain ⟨j,t,h,_,_⟩ := DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.indexed s
  exact rejected t j h (checked t.key)

end
end DiskCovering.N25.Lower.B15.NonWheel.Final
