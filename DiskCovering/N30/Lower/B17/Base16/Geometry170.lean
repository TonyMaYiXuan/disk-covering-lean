module

public import DiskCovering.N30.Lower.B17.Base16.Geometry167
public import DiskCovering.N30.Lower.B17.Base16.Geometry169
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "Z" => points M R K hb
local notation "word₀" => digits R rev

theorem shell_value : valuation Z (shellForm R.K)=4*∑s,shellCross M R s:=by
  let cost:=shellCross M R
  let cycleAt (j : ℕ):=cross (Z (node (shellNode j))) (Z (node (shellNode ((j+1)%R.K))))
  have named (i : Fin R.K) : index R rev i.val=tour R rev i:=congrArg (tour R rev) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have shift (i : Fin R.K) : index R rev (i.val+1)=tour R rev (finRotate R.K i):=
    congrArg (tour R rev) (Fin.ext (finRotate_val i).symm)
  have term (i : Fin R.K) : cycleAt i.val=cost (if rev then tour R rev (finRotate R.K i) else tour R rev i):=by
    dsimp only [cycleAt]
    rw [shells M R K hb i.val i.isLt,shells M R K hb _ (Nat.mod_lt _ (by have :=i.isLt;omega)),cycleIndex]
    have next:=iterates R rev i.val
    rw [←named i,←shift i]
    cases rev
    · change index R false (i.val+1)=following R (index R false i.val) at next
      rw [next];rfl
    · change following R (index R true (i.val+1))=index R true i.val at next
      change cross (placed M true (R.shell (index R true i.val))) (placed M true (R.shell (index R true (i.val+1))))=
        shellCross M R (index R true (i.val+1))
      rw [←next]
      dsimp [placed,reflect,cross,shellCross,shellPos];ring
  have same : (∑i:Fin R.K,cycleAt i.val)=∑s,cost s:=by
    simp_rw [term]
    have eq:=(tour R rev).sum_comp cost
    cases rev
    · exact eq
    · exact (Equiv.sum_comp (finRotate R.K) (fun i=>cost (tour R true i))).trans eq
  have value : valuation Z (shellForm R.K)=4*∑s,shellCross M R s:=by
    rw [shellForm,sum_value]
    simp only [side_value]
    let g (n : ℕ):=4*cycleAt n
    have list_eq : (List.range R.K).map g=List.ofFn (fun i : Fin R.K=>g i.val):=by
      apply List.ext_getElem <;> simp
    change ((List.range R.K).map g).sum=_
    rw [list_eq,List.sum_ofFn]
    change (∑i : Fin R.K,4*cycleAt i.val)=_
    rw [←Finset.mul_sum,same]
  exact value

theorem shell_payment (hn : (((Classification.MinimumStress.original M).val).m)=30) : Fits Z r₀ (areaRow R.K):=by
  have value:=shell_value M R K hb
  have cap:=(inner_ledger M R hb hn).2
  simp only [Fits,areaRow,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  rw [value]
  push_cast
  linarith only [cap]

theorem charged (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling ((Classification.MinimumStress.original M).val) P 0) (loads : ∀u : RunPort R,u.1≠R.mark → loadedPort M R u) :
    ∀c∈bills word₀,Fits Z r₀ c:=by
  have base:=any_tail M K hb hB hn S A two fill Z (first_forty M R K hb)
  intro c hc
  rcases List.mem_append.mp hc with rest|lastRow
  · rcases List.mem_append.mp rest with start|common
    · rcases List.mem_append.mp start with rods|unit
      · obtain ⟨v,seen,rfl⟩:=List.mem_map.mp rods
        rcases List.mem_append.mp seen with old|arcs
        · exact base _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,old,rfl⟩)))
        · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
          simpa using run_rod M R K hb loads arcs
      · exact base _ (List.mem_append_left _ (List.mem_append_right _ unit))
    · exact base _ (List.mem_append_right _ common)
  · have eq : c=areaRow (digits R rev).length:=List.mem_singleton.mp lastRow
    rw [eq,show (digits R rev).length=R.K from by dsimp only [digits];rw [List.length_ofFn]]
    exact shell_payment M R K hb (M.trace_initial.symm ▸ hn)

def key (i : Fin 1322) := decodeWord (entry i).shape (entry i).shift
def ForbiddenWords (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃H : FullReadings M C h,∀(dir : Bool) (i : Fin 1322),digits H.rim dir≠key i

theorem forbidden_words (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    ForbiddenWords M w:=by
  intro C h two
  obtain ⟨H⟩:=charged_rings M hn hB S A C h two
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  refine ⟨H,?_⟩
  intro dir i eq
  obtain ⟨K,_⟩:=H.roots dir
  let z₀:=points M H.rim K hb
  have paid:=charged M H.rim K hb hn hB S A two H.filling H.legs
  rw [eq] at paid
  exact Eight.TwoSite.rejectFor (bills (key i)) z₀ r₀ (by linarith only [M.above_fifth]) (radius_bound M).le _ (entry_checked i) paid
    (chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=dir) hb) dir (interiorPoints M H.rim K))

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local instance : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩

theorem shellAmount (hg : (((original M).val).B)=16) (rev : Bool) :
    valuation (originalChart M P T Z hg rev) (shellCycle P.size)=4*shellFlux M P := by
  let z:=originalChart M P T Z hg rev
  let O (i : Fin P.size):=originalCenter M (originalSite M (P.vertex i))
  let cost (i : Fin P.size):=cross (O i) (O (finRotate P.size i))
  let pos (j : ℕ):=z (node (shell P.size j))
  let term (j : ℕ):=4*cross (pos j) (pos ((j+1)%P.size))
  have seq : (List.range P.size).map term=List.ofFn (fun i : Fin P.size=>term i.val):=by
    apply List.ext_getElem <;> simp
  rw [shellCycle,sum_value]
  simp only [side_value]
  change ((List.range P.size).map term).sum=_
  rw [seq,List.sum_ofFn]
  have step_val (i : Fin P.size) : (i.val+1)%P.size=(i+1).val := by
    change (i.val+1)%P.size=(i.val+1%P.size)%P.size
    rw [show 1%P.size=1 from Nat.mod_eq_of_lt (by have:=P.size_ge_three;omega)]
  dsimp only [term]
  simp_rw [step_val]
  change (∑ i : Fin P.size,4*cross (pos i.val) (pos (i+1).val))=4*∑ i,cost i
  rw [←Finset.mul_sum]
  congr 1
  let J : Fin P.size≃Fin P.size:=if rev then
    ⟨fun i=>Z.root-i,fun i=>Z.root-i,by intro;ring,by intro;ring⟩ else Equiv.addLeft Z.root
  have named (i : Fin P.size) : pos i.val=reflect rev (O (J i)) := by
    have eq : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev i.val=J i := by
      cases rev <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver,J]
    change z (node (shell P.size i.val))=_
    dsimp only [z]
    rw [shellAt]
    change reflect rev (O (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev i.val))=_
    rw [eq]
  have same (i : Fin P.size) : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev i.val=J i := by
    cases rev <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver,J]
  have step (i : Fin P.size) : if rev then finRotate P.size (J (i+1))=J i else J (i+1)=finRotate P.size (J i) := by
    have dir:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.nextReceiver M P T.full Z rev i.val
    rw [←next_vertex M P T Z rev i] at dir
    change (if rev then finRotate P.size (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (i+1).val)=_
      else DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (i+1).val=_) at dir
    simpa only [same] using dir
  have whole:=Equiv.sum_comp J cost
  cases rev
  · have turn (i : Fin P.size) : cross (pos i.val) (pos (i+1).val)=cost (J i):=by
      rw [named i,named (i+1),show J (i+1)=finRotate P.size (J i) from step i];rfl
    simp_rw [turn]
    exact whole
  · have turn (i : Fin P.size) : cross (pos i.val) (pos (i+1).val)=cost (J (i+1)):=by
      rw [named i,named (i+1)]
      dsimp only [cost]
      rw [show finRotate P.size (J (i+1))=J i from step i]
      dsimp [reflect,cross];ring
    have shift : (∑i : Fin P.size,cost (J (i+1)))=∑i,cost (J i):=
      Equiv.sum_comp (Equiv.addRight (1:Fin P.size)) (fun j=>cost (J j))
    simp_rw [turn]
    exact shift.trans whole

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
