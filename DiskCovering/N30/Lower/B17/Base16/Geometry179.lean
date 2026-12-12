module

public import DiskCovering.N30.Lower.B17.Base16.Geometry013
meta import DiskCovering.N30.Lower.B17.Base16.Geometry013
public import DiskCovering.N30.Lower.B17.Base16.Geometry177
meta import DiskCovering.N30.Lower.B17.Base16.Geometry177
public import DiskCovering.N30.Lower.B17.Base16.Geometry178
meta import DiskCovering.N30.Lower.B17.Base16.Geometry178
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import Std.Data.HashMap.Basic

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Domain
open DiskCovering.Geometry.Basic (length)

def exceptions : List (List ℕ) := [
  [2,1,2,1,3,0,2,1,2,1,1],
  [1,1,2,1,3,0,2,1,2,1,2],
  [2,1,2,0,3,0,2,1,2,1,2],
  [2,1,1,1,3,0,2,2,1,2,1],
  [2,1,2,0,3,0,1,2,1,1,2,1],
  [2,1,2,0,3,0,1,2,1,2,1,1],
  [2,1,2,0,3,0,2,0,2,1,2,1],
  [2,1,2,0,3,0,2,1,1,1,2,1],
  [2,1,2,0,3,0,2,1,1,2,1,1],
  [0,2,2,0,3,0,2,1,1,2,1,2],
  [1,2,2,0,3,0,2,1,2,0,2,1],
  [2,1,2,0,3,0,2,1,2,0,2,1],
  [2,1,2,0,3,0,2,1,2,1,1,1],
  [0,2,2,0,3,0,2,1,2,1,1,2],
  [0,2,2,0,3,0,2,2,0,2,1,2],
  [1,2,2,0,3,0,2,1,2,1,2],
  [1,2,1,1,3,0,2,1,2,1,2],
  [1,2,1,1,3,0,2,2,1,1,2],
  [1,2,2,0,3,0,2,2,1,1,2],
  [1,2,1,1,3,0,2,2,1,2,1]]

def wholeTable := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.words.toArray
def windowTable := words.toArray
def quickWhole (i : Fin 1322) : List ℕ :=
  match wholeTable[i.val]? with
  | some [k,a]=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord k a
  | _=>[]
def quickWindow (i : Fin 638) : Window :=
  match windowTable[i.val]? with
  | some [k,a]=>decodeWindow k a
  | _=>⟨[],0,false⟩
theorem whole_eq (i : Fin 1322) : quickWhole i=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.key i:=by
  rw [quickWhole,wholeTable,List.getElem?_toArray,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.entry_word i]
  rfl
theorem window_eq (i : Fin 638) : quickWindow i=key i:=by
  rw [quickWindow,windowTable,List.getElem?_toArray,entry_word i]
  rfl

def wholeHints : Std.HashMap (List ℕ) (Fin 1322) :=
  Std.HashMap.ofList ((List.finRange 1322).map (fun i=>(quickWhole i,i)))
def windowHints : Std.HashMap (List ℕ) (Fin 638) :=
  Std.HashMap.ofList (((List.finRange 638).take 581).map (fun i=>
    let s:=quickWindow i
    (((s.word.drop 1).take (2*s.mark-1)),i)))
def coreOf (w : List ℕ) (m : ℕ) :=
  (List.range (2*m-1)).map (fun i=>w[(w.length+5+i-m)%w.length]!)
def opposite (w : List ℕ) :=(List.range w.length).map (fun j=>w[(w.length+8-j)%w.length]!)

def receipt (w : List ℕ) : Bool:=
  decide (w∈exceptions) ||
    (match wholeHints[w]? with | none=>false | some i=>decide (w=quickWhole i)) ||
    [2,3,4,5].any (fun m=>
      if 2*m+1>w.length then false else
        match windowHints[coreOf w m]? with
        | none=>false
        | some i=>fits (quickWindow i) w)

theorem receipt_sound {w : List ℕ} (yes : receipt w=true) (ok : Admissible w) : w∈exceptions:=by
  rcases Bool.or_eq_true_iff.mp yes with prev|cut
  · rcases Bool.or_eq_true_iff.mp prev with remaining|whole
    · exact of_decide_eq_true remaining
    · cases h : wholeHints[w]? with
      | none=>simp [h] at whole
      | some i=>
        have eq : w=quickWhole i:=of_decide_eq_true (by simpa only [h] using whole)
        exact (ok.1 i (eq.trans (whole_eq i))).elim
  · obtain ⟨m,_,hm⟩:=List.any_eq_true.mp cut
    split at hm
    · contradiction
    cases h : windowHints[coreOf w m]? with
    | none=>simp [h] at hm
    | some i=>
      have sub : fits (key i) w=true:=by simpa only [h,window_eq] using hm
      rw [ok.2 i] at sub
      contradiction

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Domain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel Classification.BoundaryFacePrices
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open Energy.Graph.IntegerGram
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "raw" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z
local notation "ear" => originalFace M (face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z))
local notation "kernel" => originalFace M (atom M P T.full Z.root Z.seam)

private theorem bare (hg : (((Classification.MinimumStress.original M).val).B)=16) (rev : Bool) (base : Foundation M (originalChart M P T Z hg rev) ear kernel) :
    Payment M (originalChart M P T Z hg rev) seed := by
  refine ⟨(fun _ h=>by cases h),?_,?_⟩
  · intro f h
    change f∈[(16,17,18),(16,18,33)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · linarith only [base.faceAmounts.cap,LongCells.SixPlain.nonneg M ear]
    · linarith only [base.faceAmounts.root,LongCells.SixPlain.nonneg M kernel]
  · intro f h
    change f∈[(16,17,18),(16,18,33)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨_,base.faceAmounts.cap⟩
    · exact ⟨_,base.faceAmounts.root⟩

private theorem transferLong {z : Site→Point} {d : ℕ} (u : Site→Site) (same : ∀ v : Site,v.val<39 → u v=v)
    (bounds : ∀ v∈conjugates d,valuation z (formRod v)≤8*r^2) :
    ∀ v∈conjugates d,valuation (z ∘ u) (formRod v)≤8*r^2 := by
  intro v hv
  have low (i : ℕ) (h : i<39) : u (node i)=node i:=same _ (by change i%96<39;omega)
  rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rvecValue]
  apply bounds
  have eq : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rvec u v=v:=by
    simp only [conjugates,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rvec,LongCells.Double.Layout.mirror,List.map_cons,List.map_nil,low 35 (by decide),low 16 (by decide),
        low 33 (by decide),low 32 (by decide)]
    · split <;> simp only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rvec,LongCells.Double.Layout.mirror,List.map_cons,List.map_nil,low 19 (by decide),low 36 (by decide),
        low 18 (by decide),low 33 (by decide),low 32 (by decide)]
  rw [eq];exact hv

theorem joined (row : Four.Row) {z : Site→Point} (base : Foundation M z ear kernel)
    (partPay : Payment M z (trim (model row)))
    (root : ∀ v∈conjugates row.flank,valuation z (formRod v)≤8*r^2)
    (rest : valuation z (cycle own++neg ((model row).faces.flatMap triangle))≤
      8*(42-((model row).faces.length:ℝ))*(triCap:ℝ)*r^2) :
    ∀ q∈bills row,Fits z r q := by
  intro q mem
  simp only [bills,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with legs|fixed|rfl
  · obtain ⟨v,h,rfl⟩:=List.mem_map.mp legs
    simp only [support,List.mem_append,or_assoc] at h
    rcases h with original|fan|mirror
    · exact base.baseLegs v original
    · simpa only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one] using partPay.legs v fan
    · simpa only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one] using root v mirror
  · exact base.common q fixed
  · simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
    push_cast;nlinarith only [rest]

theorem discharge (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hg : (((Classification.MinimumStress.original M).val).B)=16)
    (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg) (unit : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.UnitRootRods M kernel)
    (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z false)
    (base : ∀ u : Site→Site,(∀ i : Site,i.val<35 → u i=i) → (∀ i : Site,32 ≤ i.val → 32≤(u i).val) →
      Foundation M (originalChart M P T Z hg gauge.reflected ∘ u) ear kernel)
    (row : Four.Row) (check : row.check=true)
    (kind : gauge.choice.shape.family=if row.entire then 1 else 0)
    (flank : row.flank=gauge.choice.shape.flank) (forward : row.forward=gauge.choice.shape.prefix)
    (backward : row.backward=gauge.choice.shape.backward) (fullSize : row.entire=true → row.forward.length+1=gauge.choice.shape.minShell) : False := by
  let rev:=gauge.reflected
  let z:=originalChart M P T Z hg rev
  let v:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord rev raw
  let fs:=source (width M P T.full Z.root-1) v
  let a:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin M P T.full Z hg rev
  let y:=coordinates M P T Z rev
  have fields:=of_decide_eq_true gauge.choice.mounted
  have side : width M P T.full Z.root-1=row.flank:=fields.2.1.trans flank.symm
  have lens:=readLength M P T Z rev
  have sizes:=T.sizes
  have dim : v.length+1=P.size:=by change v.length=P.size-1 at lens;omega
  have home:=base id (fun _ _=>rfl) (fun _ h=>h)
  have allPaid : Payment M z (trim fs):=by
    rw [show trim fs=sourceFrom seed (width M P T.full Z.root-1) v from sourceTrim (width M P T.full Z.root-1) v]
    exact assemble M P T Z hb hg few R gauge seed (bare M P T Z hg rev home)
  have long:=longRods M P T Z hb hg few gauge unit
  have orientation:=gauge.originalWord
  change v=(if gauge.choice.flip then _ else _) at orientation
  have register:=gauge.choice.projected
  change DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.shapeCheck (width M P T.full Z.root-1) _ gauge.choice.shape=true at register
  rw [←orientation] at register
  have budget (geom : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.closed P.size fs.faces=true) :
      0≤valuation z (cycle own++neg (fs.faces.flatMap triangle)) ∧
      valuation z (cycle own++neg (fs.faces.flatMap triangle))≤8*(26-(P.size:ℝ))*(triCap:ℝ)*r^2 := by
    rw [(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.shellCut z P.size fs.faces geom).1,shellAmount M P T Z hg rev]
    have cap:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.budget M P T hm hb
    exact ⟨by linarith only [cap.1],by nlinarith only [cap.2]⟩
  cases which : row.entire
  · have family : gauge.choice.shape.family=0:=by simpa only [which,Bool.false_eq_true,ite_false] using kind
    let right:=row.forward.length
    let u:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rename P.size right
    let sel:=model row
    have eqModel : sel=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.terms row.flank row.forward row.backward:=by simp only [sel,model,which,Bool.false_eq_true,ite_false]
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.shapeCheck,family,show ¬(0:ℕ)=2 by decide,ite_false,ite_true,←flank,←forward,←backward,dim,Bool.and_eq_true_iff] at register
    obtain ⟨⟨geometry,legs⟩,faces⟩:=register
    have lp : (sel.legs.drop 37).all (fun v=>decide (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rvec u v∈fs.legs.drop 37))=true:=by
      rw [eqModel];exact legs
    have part : fs.faces.Perm ((sel.faces.map (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rtri u))++fs.faces.diff (sel.faces.map (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rtri u))):=by
      rw [eqModel];exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.facePartition faces
    have low (i : Site) (limit : i.val<39) : u i=i:=by simp [u,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.rename,limit]
    have inside:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.interiorRange P.size sizes.2 right
    have common:=base u (fun i hi=>low i (by omega)) inside
    have partPay : Payment M (z∘u) (trim sel):=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.restrict M u allPaid
      (fun p hp=>of_decide_eq_true (List.all_eq_true.mp lp p hp)) part
    have ground (j : ℕ) : u (own j)=own j:=low _ (by change (16+j%16)%96<39;omega)
    have cost:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.subBudget M u P.size allPaid ground (budget geometry) (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.shellCut z P.size fs.faces geometry).2 part
    have mirror:=transferLong M u low long
    rw [side] at mirror
    have all:=joined M P T Z row common partPay mirror cost.2
    have floor : 8*(floorCap:ℝ)≤valuation (z∘u) objective:=by
      rw [show z∘u=circleChart M hg a rev (y∘u) from DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.chartRename M hg a rev y P.size right sizes.2]
      exact chart_floor M hg a rev (y∘u)
    exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rows_impossible _ _ check _ r (by linarith only [M.above_fifth]) (radius_bound M).le all floor
  · have family : gauge.choice.shape.family=1:=by simpa only [which,ite_true] using kind
    have exactSize:=gauge.complete (by simp [family])
    have grow:=fullSize which
    have all : gauge.choice.shape.prefix.length=v.length:=by rw [←forward];omega
    have digits:=gauge.prefix
    change v.take gauge.choice.shape.prefix.length=gauge.choice.shape.prefix at digits
    rw [all,List.take_length,←forward] at digits
    have eqModel : model row=fs:=by simp only [model,which,ite_true,←side,←digits]; rfl
    have geom : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.closed P.size fs.faces=true:=by
      simpa only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.shapeCheck,family,show ¬(1:ℕ)=2 by decide,one_ne_zero,ite_false,ite_true,dim] using register
    have signed:=budget geom
    have length:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.shellCut z P.size fs.faces geom).2
    have cost : valuation z (cycle own++neg ((model row).faces.flatMap triangle))≤8*(42-((model row).faces.length:ℝ))*(triCap:ℝ)*r^2:=by
      rw [eqModel,length];push_cast;nlinarith only [signed.2]
    rw [←eqModel] at allPaid
    rw [side] at long
    exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rows_impossible _ _ check z r (by linarith only [M.above_fifth]) (radius_bound M).le
      (joined M P T Z row home allPaid long cost) (chart_floor M hg a rev y)

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
open DiskCovering.N30.Lower.B16.OneEar (Shape)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel Classification.B17Profile.Outer.SeventeenProfile
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells

def prices := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists Row.check [
  ⟨Block000.rows,Block000.checked⟩,
  ⟨Block001.rows,Block001.checked⟩,
  ⟨Block002.rows,Block002.checked⟩,
  ⟨Block003.rows,Block003.checked⟩,
  ⟨Block004.rows,Block004.checked⟩,
  ⟨Block005.rows,Block005.checked⟩,
  ⟨Block006.rows,Block006.checked⟩,
  ⟨Block007.rows,Block007.checked⟩,
  ⟨Block008.rows,Block008.checked⟩,
  ⟨Block009.rows,Block009.checked⟩]

def boundHeader (s : Shape) : Bool :=
  if s.family=2 then
    if h : s.ordinal<prices.val.size then
      let p:=prices.val.get ⟨s.ordinal,h⟩
      decide (p.flank=s.flank ∧ p.size=s.minShell ∧ p.forward=s.prefix ∧ p.backward=s.backward)
    else false
  else true

set_option maxRecDepth 100000 in
private theorem all_bound : (List.ofFn (fun i : Fin DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.size=>boundHeader (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.get i))).all id=true := by
  native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)

theorem strips_impossible {w : Leg (original M).val→ℝ} (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (few : ears M.diagram≤1) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (fixed : originalRuns M w=∅)
    (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) : gauge.choice.shape.family≠2 := by
  intro kind
  have ok:=List.all_eq_true.mp all_bound _ (List.mem_ofFn.mpr ⟨gauge.choice.index,rfl⟩)
  change boundHeader (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.get gauge.choice.index)=true at ok
  rw [gauge.choice.registered] at ok
  simp only [boundHeader,ite_eq_left kind] at ok
  split at ok
  · rename_i valid
    let i : Fin prices.val.size:=⟨gauge.choice.shape.ordinal,valid⟩
    obtain ⟨flank,_,fw,bw⟩:=of_decide_eq_true ok
    exact discharge M P T Z hm hb S A fixed few gauge kind (prices.val.get i) (prices.property i) flank fw bw
  · contradiction

/-- Both full and partial annular pencils exclude a candidate with a single
ear and no nontight run. Each price is selected by the same minimizing trace. -/
theorem no_tight_ear {w : Leg (original M).val→ℝ} (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (few : ears M.diagram≤1) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (fixed : originalRuns M w=∅)
    (covered : Subscribed M P T Z) : False := by
  obtain ⟨gauge⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.reading M P T Z covered true
  have division:=of_decide_eq_true gauge.choice.mounted
  have parity : gauge.choice.shape.family/2=1:=division.1
  have closed:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.full_impossible M P T Z hm hb few S A fixed gauge
  have cut:=strips_impossible M P T Z hm hb few S A fixed gauge
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
end
