module

public import DiskCovering.N29.Lower.B17.SectorProbeData
public import DiskCovering.N29.Lower.B17.InteriorDegree
meta import DiskCovering.N29.Lower.B17.SectorProbeData
meta import DiskCovering.N29.Lower.B17.InteriorDegree

@[expose] public section

/-! All forward uses of ordinary affine sector #37 which form a closed
negative-cost cycle with original rod chords among the post-degree words.
The checked sector has 33 actual weighted inequalities. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector
open Geometry.Basic (length sqNorm vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

theorem actual_slice_checked : checks actualSlice = true := by native_decide
private theorem whole_span : actualSlice.hi=(actualSlice.span : ℚ)*turnCap := by norm_num [actualSlice,turnCap]

def charge (s : Step) : ℚ :=
  if s.kind=0 then 1 else if s.kind=10 then actualSlice.lo else cost s.kind

def stepWith (maps : Array Embedding) (paths : Array Nat) (es : List (Nat × Nat)) (start : Nat) (s : Step) : Bool :=
  if s.kind=0 then decide (s.span=16)
  else if s.kind=10 then decide (s.span=actualSlice.span) &&
    places actualSlice (maps.getD s.ref #[]) es start
  else trace paths es [(s.span,s.kind)] start (if s.kind=2 then 1 else 65536+s.ref)

theorem step_bound (maps : Array Embedding) (paths : Array Nat) {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (disk : ∀ j, sqNorm (p j) ≤ 1)
    (es : List (Nat × Nat)) (hr : 0 ≤ (upperBound : ℝ))
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (start : Nat) (s : Step) (ok : stepWith maps paths es start s = true) :
    u (start+s.span)-u start ≤ (charge s : ℝ) := by
  by_cases z : s.kind=0
  · have hs : s.span=16 := by simpa [stepWith,z] using ok
    have g := (h.gap (start+16)).1
    rw [show start+16+1=start+17 by omega,h.period] at g
    simp [charge,z,hs]; linarith
  by_cases special : s.kind=10
  · have both : s.span=actualSlice.span ∧ places actualSlice (maps.getD s.ref #[]) es start = true := by
      simpa [stepWith,z,special] using ok
    simp only [charge,ite_eq_right z,ite_eq_left special,both.1]
    by_contra! more
    have hi := (lift_span h start actualSlice.span).2
    have eq : (actualSlice.hi : ℝ) = (actualSlice.span : ℝ)*(turnCap : ℝ) := by exact_mod_cast whole_span
    exact excluded h actualSlice _ es start edges disk actual_slice_checked both.2 ⟨more.le,by linarith⟩
  · have tr := trace_sound h hr le_rfl edges [(s.span,s.kind)] start _
        (show trace paths es [(s.span,s.kind)] start (if s.kind=2 then 1 else 65536+s.ref) = true by
          simpa [stepWith,z,special] using ok)
    simpa [spanTotal,costTotal,charge,z,special] using tr

def segmentSpan (s : List Step) := (s.map Step.span).sum
def segmentCost (s : List Step) := (s.map charge).sum

def chainWith (maps : Array Embedding) (paths : Array Nat) (es : List (Nat × Nat)) : Nat → List Step → Bool
  | _,[] => true
  | start,q::tail => stepWith maps paths es start q && chainWith maps paths es (start+q.span) tail

theorem chain_boundWith (maps : Array Embedding) (paths : Array Nat) {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (disk : ∀ j, sqNorm (p j) ≤ 1) (es : List (Nat × Nat))
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (start : Nat) (ss : List Step) (ok : chainWith maps paths es start ss = true) :
    u (start+segmentSpan ss)-u start ≤ (segmentCost ss : ℝ) := by
  induction ss generalizing start with
  | nil => simp [segmentSpan,segmentCost]
  | cons q ss ih =>
    obtain ⟨c,t⟩ := Bool.and_eq_true_iff.mp ok
    have first := step_bound maps paths h disk es (by norm_num [upperBound]) edges start q c
    have after := ih _ t
    simp only [segmentCost,segmentSpan] at after
    simp only [segmentSpan,segmentCost,List.map_cons,List.sum_cons,Rat.cast_add]
    rw [← Nat.add_assoc]
    linarith

abbrev stepCheck := stepWith probeMaps probePaths
abbrev chain := chainWith probeMaps probePaths

theorem chain_bound {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (disk : ∀ j, sqNorm (p j) ≤ 1) (es : List (Nat × Nat))
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (start : Nat) (ss : List Step) (ok : chain es start ss = true) :
    u (start+segmentSpan ss)-u start ≤ (segmentCost ss : ℝ) :=
  chain_boundWith probeMaps probePaths h disk es edges start ss ok

theorem cycle_impossible {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (q : Witness)
    (time : (segmentSpan q.steps=17 ∧ segmentCost q.steps<1) ∨
      (segmentSpan q.steps=34 ∧ segmentCost q.steps<2))
    (bound : u (q.start+segmentSpan q.steps)-u q.start ≤ (segmentCost q.steps : ℝ)) : False := by
  rcases time with ⟨hs,hc⟩ | ⟨hs,hc⟩
  · rw [hs,h.period] at bound
    have c : (segmentCost q.steps : ℝ) < 1 := by exact_mod_cast hc
    linarith
  · rw [hs,show q.start+34=(q.start+17)+17 by omega,h.period,h.period] at bound
    have c : (segmentCost q.steps : ℝ) < 2 := by exact_mod_cast hc
    linarith

def validRecord (w : List Int) (q : Witness) : Bool :=
  validFaces w && decide ((segmentSpan q.steps=17 ∧ segmentCost q.steps<1) ∨
    (segmentSpan q.steps=34 ∧ segmentCost q.steps<2)) && chain (rods faces w) q.start q.steps

def checkRecords : Bool := probes.toList.all fun q =>
  match words[q.index]? with
  | none => false
  | some w => DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.remaining w q.index && validRecord w q

theorem all_checked : checkRecords = true := by native_decide

theorem exclude_original_record {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {q : Witness}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (mem : q ∈ probes.toList) (hit : words[q.index]? = some w)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have one := List.all_eq_true.mp (show probes.toList.all (fun q =>
    match words[q.index]? with
    | none => false
    | some v => DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.remaining v q.index && validRecord v q) = true by
      simpa [checkRecords] using all_checked) q mem
  rw [hit] at one
  obtain ⟨form,steps⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).2
  obtain ⟨facesOK,time⟩ := Bool.and_eq_true_iff.mp form
  obtain ⟨p,g,hg,rods,_,_,disk⟩ := realize_original_word_bounded freq cover facesOK H actualFaces
  obtain ⟨u,h⟩ := lift_of_gaps hg
  have bound := chain_bound h disk _ (fun e he => (rods e he).trans cap) q.start q.steps steps
  exact cycle_impossible h q (of_decide_eq_true time) bound

def named (i : Nat) : Bool := probes.toList.any fun q => decide (q.index=i)

def remaining (w : List Int) (i : Nat) : Bool := DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.remaining w i && !named i

theorem remaining_count : (words.zipIdx.filter (fun a => remaining a.1 a.2)).length = 6384 := by native_decide

theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining w i = true := by
  obtain ⟨i,hit,live⟩ := DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.remaining_original_word freq hn cover cap hw order H actualFaces far total
  have hn' : named i = false := by
    by_contra bad
    have yes : named i = true := by cases e : named i <;> simp_all
    obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
    have atIndex : q.index=i := of_decide_eq_true num
    have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
    exact exclude_original_record (w:=w) (q:=q) freq cover cap mem hitQ H actualFaces
  exact ⟨i,hit,by simp [remaining,live,hn']⟩

end DiskCovering.N29.Lower.B17.B17Unit22.Sector
