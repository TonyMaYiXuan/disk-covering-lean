module

public import DiskCovering.N30.Lower.B17.Base16.Geometry126
public import DiskCovering.N30.Lower.B17.Base16.Geometry176
public import DiskCovering.N30.Lower.B17.Base16.Geometry177
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb
local notation "word₀" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
variable (s : Window)
local notation "placed₀" => Z ∘ address R.K s

theorem subscribed (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀u : RunPort R,u.1≠R.mark → loadedPort M R u) (ok : fits s word₀=true) : ∀c∈bills s,Fits placed₀ r₀ c:=by
  obtain ⟨a,right⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨a,left⟩:=Bool.and_eq_true_iff.mp a
  obtain ⟨mapped,patch⟩:=Bool.and_eq_true_iff.mp a
  have size : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev).length=R.K:=by dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits];rw [List.length_ofFn]
  rw [size] at mapped patch
  have core:=any_tail M K hb hB hn S A two fill placed₀ (fun u lo=>(keep R.K s Z lo).trans (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.first_forty M R K hb u lo))
  intro c mem
  rcases List.mem_append.mp mem with common|ending
  · rcases List.mem_append.mp common with series|standard'
    · rcases List.mem_append.mp series with rods|unit
      · obtain ⟨v,tag,rfl⟩:=List.mem_map.mp rods
        rcases List.mem_append.mp tag with early|conjugate
        · rcases List.mem_append.mp early with base|strip
          · exact core _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,base,rfl⟩)))
          · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
            rw [rods_eq]
            simpa using DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.run_rod M R K hb loads (of_decide_eq_true (List.all_eq_true.mp mapped v strip))
        · obtain ⟨b,_,hv⟩:=List.mem_flatMap.mp conjugate
          obtain ⟨y,seen,rfl⟩:=List.mem_map.mp hv
          have has : across s b=some y:=by
            cases e : across s b with
            | none=>simp [e] at seen
            | some z=>exact congrArg some (show z=y from (show y=z from by simpa [e] using seen).symm)
          have paid : back s b word₀=true:=by cases b <;> assumption
          simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
          simpa using root_rod M R K hb s b y has paid
      · exact core _ (List.mem_append_left _ (List.mem_append_right _ unit))
    · exact core _ (List.mem_append_right _ standard')
  · have eq : c=cut (selected s):=List.mem_singleton.mp ending
    rw [eq]
    have bill:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.priced_patch M R K hb hn _ patch
    have hform:=cut_eq R.K s Z (selected s)
    dsimp only [cut,SixRing.Bank.cut] at hform
    simp only [Fits,cut,SixRing.Bank.cut,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add] at bill ⊢
    rw [hform]
    simpa only [List.length_map] using bill

def key (i : Fin 638) :=decodeWindow (entry i).shape (entry i).shift
def Admissible (w : List ℕ) : Prop:=(∀i:Fin 1322,w≠DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.key i) ∧ (∀i:Fin 638,fits (key i) w=false)
def Survivors (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃H : FullReadings M C h,∀dir : Bool,Admissible (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir)

theorem survivors (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    Survivors M w:=by
  intro C h two
  obtain ⟨H,full,panels⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.original_panels M hn hB S A C h two
  refine ⟨H,?_⟩
  intro dir
  refine ⟨full dir,?_⟩
  intro i
  cases ok : fits (key i) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir) with
  | false=>rfl
  | true=>
    obtain ⟨K,hb,_,_,_,_⟩:=panels dir
    let z:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M H.rim K hb
    let b:=z ∘ address H.rim.K (key i)
    have paid:=subscribed M H.rim K hb (key i) hn hB S A two H.filling H.legs ok
    have floor:=chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=dir) hb) dir (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.interiorPoints M H.rim K)
    exact (Eight.TwoSite.rejectFor (bills (key i)) b r₀ (by linarith only [M.above_fifth]) (radius_bound M).le _
      (entry_checked i) paid ((floor_eq H.rim.K (key i) z).symm ▸ floor)).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
open Root (radius)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Classification.BoundaryFacePrices
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

structure Foundation (z : Site→Point) (e f : (((original M).val).Face)) : Prop where
  baseLegs : ∀ v∈DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.base,Fits z (optimalRadius M.count) (chargeRod v)
  common : ∀ q∈Four.fixed,Fits z (optimalRadius M.count) q
  faceAmounts : CoreAmounts M z e f

theorem baseChart {w : Leg ((original M).val)→ℝ} {C : MinimumCell M w} {ear kernel : (((original M).val).Face)} {recv : Fin (((original M).val).m)}
    (hb : (((original M).val).B)=16) (rev : Bool) (H : Ready M hb C ear kernel recv rev) (tail : Site→Point) :
    ∃ a y,let z:=circleChart M hb a rev y
      a=C.first.cast hb+(if rev then 3 else 0) ∧
      (∀ v : Site,35≤v.val → z v=reflect rev (tail v)) ∧
      z (node 32)=witness M rev kernel ∧ z (node 33)=placed M rev recv ∧ z (node 34)=witness M rev ear ∧
      Foundation M z ear kernel := by
  obtain ⟨a,y,phase,further,rootW,rootV,capW,_,wired,_,ringRows,_,_,tight,powerRows,turnRows,wall,residual,_⟩:=H tail
  let z:=circleChart M hb a rev y
  have cap : CapBill M (z:=z) 34 (16,17,18) ear := by
    have proof:=wired.capRows
    change List.Forall₂ _ [((16,17,18),34)] [ear] at proof
    exact (List.forall₂_cons.mp proof).1
  have root : RootBill M (z:=z) ⟨32,(16,18,33),17⟩ kernel := by
    have proof:=wired.rootRows
    change List.Forall₂ (RootBill M (z:=z)) [⟨32,(16,18,33),17⟩] [kernel] at proof
    exact (List.forall₂_cons.mp proof).1
  have ownPower (p : ℕ×ℕ) (mem : p∈power) : sqNorm (z (node p.1))+(p.2:ℝ)*(optimalRadius M.count)^2≤1 := by
    rcases powerKind mem with ⟨i,rfl⟩|path
    · have tag : node (16+i.val)=own i.val := by simp [own,Nat.mod_eq_of_lt i.isLt]
      simpa only [tag,Nat.cast_one,one_mul] using wall i
    · exact powerRows p path
  have reference : valuation z (formRod (distVec 0 16))=8*(optimalRadius M.count)^2 := by
    exact fixedPin M hb a rev y tight (p:=(0,distVec 0 16)) (by decide) (by decide) (by decide)
  have fixedEq (v : Vec) (hv : v∈DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.fixed) : valuation z (formRod v)=8*(optimalRadius M.count)^2 := by
    rcases List.mem_append.mp hv with pin|kernelLeg
    · obtain ⟨p,h,rfl⟩:=List.mem_map.mp pin
      have ok:=List.mem_filter.mp h
      have lim : p.1≠1 ∧ p.1≠2:=of_decide_eq_true ok.2
      exact fixedPin M hb a rev y tight (List.mem_of_mem_drop ok.1) lim.1 lim.2
    · exact rod_eq root.rods kernelLeg
  have baseRod (v : Vec) (hv : v∈base) : Fits z (optimalRadius M.count) (chargeRod v) := by
    simp only [base,List.mem_append,List.mem_singleton,or_assoc] at hv
    rcases hv with pin|rootLeg|capLeg|rfl
    · obtain ⟨p,h,rfl⟩:=List.mem_map.mp pin
      exact boundary_bills z (optimalRadius M.count) (fun i=>(ringRows i).1) (fun i=>(ringRows i).2) _
        (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
      exact (rod_eq root.rods rootLeg).le
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
      exact rod_le cap.rods capLeg
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
      rw [LongCells.Double.LocalLedger.image_mirror]
      exact mul_le_mul_of_nonneg_left root.mirrored (by norm_num)
  have allFaces : valuation z (cycle own)≤8*42*(triCap:ℝ)*(optimalRadius M.count)^2 := by
    have h:=residual (∅ : Finset (((original M).val).Face))
    simp only [Finset.sum_empty,Finset.card_empty,Nat.sub_zero,mul_zero,sub_zero] at h
    simpa using h
  refine ⟨a,y,phase,further,rootW,rootV,capW,baseRod,?_,core_amounts M wired⟩
  intro coupon mem
  change Fits z (optimalRadius M.count) coupon
  simp only [Four.fixed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with pins|radial|equal|bend|positive|rfl|rfl|rfl
  · exact boundary_bills z (optimalRadius M.count) (fun i=>(ringRows i).1) (fun i=>(ringRows i).2) _ (List.mem_append_right _ pins)
  · obtain ⟨p,h,rfl⟩:=List.mem_map.mp radial
    simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
    have r0 : sqNorm (z (pin 0))=1:=by simpa only [z,Fin.val_zero] using (ringRows 0).1
    rw [show valuation z (diag (node p.1)++neg (diag (pin 0)))=valuation z (diag (node p.1))+((-1:ℤ):ℝ)*valuation z (diag (pin 0)) by dsimp only [valuation,neg];rw [value_append,value_scale],diagonal,diagonal,r0]
    push_cast
    nlinarith only [ownPower p h]
  · obtain ⟨v,h,rfl⟩:=List.mem_map.mp equal
    simp only [Fits,LongCells.Double.cost,↓reduceIte,Rat.cast_zero,zero_add,mul_zero]
    rw [show valuation z (formRod v++neg (formRod (distVec 0 16)))=valuation z (formRod v)+((-1:ℤ):ℝ)*valuation z (formRod (distVec 0 16)) by dsimp only [valuation,neg];rw [value_append,value_scale],reference,fixedEq v h]
    norm_num
  · obtain ⟨f,h,rfl⟩:=List.mem_map.mp bend
    simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add,mul_zero]
    rw [det];linarith only [turnRows f (probedTurn h)]
  · obtain ⟨f,h,rfl⟩:=List.mem_map.mp positive
    have plus : 0≤LongCells.Double.LocalLedger.turn z f := by
      rcases List.mem_cons.mp h with eq|inRoot
      · subst f;exact cap.positive
      · exact root.positive f inRoot
    simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add,mul_zero]
    rw [show valuation z (neg (triangle f))=((-1:ℤ):ℝ)*valuation z (triangle f) by dsimp only [valuation,neg];exact value_scale _ _ _,det];norm_num only [Int.cast_neg,Int.cast_one]
    linarith only [plus]
  · simp only [Fits,LongCells.Double.cost,↓reduceIte,Rat.cast_zero,zero_add,mul_zero]
    rw [looseTie M hb a rev y (Or.inl rfl)]
  · simp only [Fits,LongCells.Double.cost,↓reduceIte,Rat.cast_zero,zero_add,mul_zero]
    rw [looseTie M hb a rev y (Or.inr rfl)]
  · simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
    push_cast
    rw [show (8:ℝ)*((optimalRadius M.count)^2*((42:ℝ)*(triCap:ℝ)))=8*42*(triCap:ℝ)*(optimalRadius M.count)^2 by ring]
    linarith only [allFaces]

variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "earName" => face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z)
local notation "rootName" => Classification.EighteenFan.OuterPairs.atom M P T.full Z.root Z.seam

theorem originalBase {w : Leg ((original M).val)→ℝ} {C : MinimumCell M w} {e f : (((original M).val).Face)} {recv : Fin (((original M).val).m)}
    (hg : (((original M).val).B)=16) (rev : Bool) (u : Site→Site) (low : ∀ i : Site,i.val<35 → u i=i)
    (interior : ∀ i : Site,32 ≤ i.val → 32≤(u i).val) (chart : Ready M hg C e f recv rev)
    (site : (M.trace_initial ▸ recv : Fin M.diagram.m)=P.vertex Z.root)
    (origin : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z=(M.trace_initial ▸ (((original M).val).boundary.next) C.first))
    (ear : earName=(M.trace_initial ▸ e)) (kernel : rootName=(M.trace_initial ▸ f)) :
    Foundation M (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.originalChart M P T Z hg rev ∘ u) (originalFace M earName) (originalFace M rootName) := by
  let tail:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.coordinates M P T Z rev
  obtain ⟨a,y,phase,further,rootW,rootS,capW,pay⟩:=baseChart M hg rev chart (tail ∘ u)
  let z:=circleChart M hg a rev y
  let x:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.originalChart M P T Z hg rev
  have recoverSite {n : ℕ} {H J : RadialStrictVoronoiCover n radius} (eq : H=J) (v : Fin H.m) :
      (eq.symm ▸ (eq ▸ v : Fin J.m) : Fin H.m)=v:=by subst J;rfl
  have anchor : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.firstAnchor M P T.full Z=C.first:=by
    apply (((original M).val).boundary.next_injective)
    have actual:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.seam M P T.full Z).symm.trans origin
    exact (DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.recover M.trace_initial _).symm.trans ((congrArg (fun v : Fin M.diagram.B=>(M.trace_initial.symm ▸ v : Fin (((original M).val).B))) actual).trans
      (DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.recover M.trace_initial _))
  have phaseEq : a=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin M P T.full Z hg rev:=by rw [phase,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin,anchor]
  have oe : originalFace M earName=e:= by rw [originalFace,ear];exact DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.recoverFace M.trace_initial _
  have ofa : originalFace M rootName=f:= by rw [originalFace,kernel];exact DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.recoverFace M.trace_initial _
  have os : originalSite M (P.vertex Z.root)=recv:=by rw [originalSite,←site];exact recoverSite M.trace_initial _
  have zero : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev 0=Z.root:=by
    cases rev
    · simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver]
    · simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver,Fin.sub_def,Nat.mod_eq_of_lt Z.root.isLt]
  have same : z=x ∘ u:=by
    funext v
    change z v=x (u v)
    by_cases boundary : v.val<32
    · rw [low v (by omega)]
      dsimp only [z,x,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.originalChart]
      rw [phaseEq]
      by_cases pin : v.val<16
      · simp only [circleChart,dite_eq_left pin]
      · simp only [circleChart,dite_eq_right pin,dite_eq_left boundary]
    by_cases high : 35≤v.val
    · have h:=further v high
      have far:=interior v (by omega)
      simpa only [z,x,tail,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.originalChart,circleChart,dite_eq_right (show ¬v.val<16 by omega),
        dite_eq_right (show ¬v.val<32 by omega),dite_eq_right (show ¬(u v).val<16 by omega),
        dite_eq_right (show ¬(u v).val<32 by omega),Function.comp_apply] using h
    rw [low v (by omega)]
    have addr (k : ℕ) (bound : k<96) (eq : v.val=k) : v=node k := Fin.ext (eq.trans (Nat.mod_eq_of_lt bound).symm)
    have splitSite : v.val=32 ∨ v.val=33 ∨ v.val=34:=by omega
    dsimp only [z]
    rcases splitSite with h|h|h
    · rw [addr 32 (by decide) h,rootW,←ofa];rfl
    · rw [addr 33 (by decide) h,rootS,←os]
      change _=reflect rev (originalCenter M (originalSite M (P.vertex (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev 0))))
      rw [zero];rfl
    · rw [addr 34 (by decide) h,capW,←oe];rfl
  rw [oe,ofa];exact same ▸ pay

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "d" => width M P T.full Z.root-1
local notation "raw" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z

/-- A row chosen by the original physical word receives exactly the
directed faces, active rods and residual area appearing in its pencil. -/
theorem discharge {w : Leg (Classification.MinimumStress.original M).val→ℝ} (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (fixed : originalRuns M w=∅) (few : ears M.diagram≤1) (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true)
    (kind : gauge.choice.shape.family=2) (row : Strip.Row) (pencil : row.check=true)
    (flank : row.flank=gauge.choice.shape.flank) (forward : row.forward=gauge.choice.shape.prefix)
    (backward : row.backward=gauge.choice.shape.backward) : False := by
  let hg : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hb
  let rev:=gauge.reflected
  let y:=coordinates M P T Z rev
  let a:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin M P T.full Z hg rev
  let z:=originalChart M P T Z hg rev
  let v:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord rev raw
  let right:=row.forward.length
  let u:=rename P.size right
  let fs:=source d v
  let selected:=Strip.model row
  have fields:=of_decide_eq_true gauge.choice.mounted
  have side : d=row.flank:=fields.2.1.trans flank.symm
  have lens:=readLength M P T Z rev
  have sizes:=T.sizes
  have dim : v.length+1=P.size:=by change v.length=P.size-1 at lens;omega
  have orientation:=gauge.originalWord
  change v=(if gauge.choice.flip then _ else _) at orientation
  have register:=gauge.choice.projected
  change shapeCheck d _ gauge.choice.shape=true at register
  rw [←orientation] at register
  simp only [shapeCheck,ite_eq_left kind,←flank,←forward,←backward,dim,Bool.and_eq_true_iff] at register
  obtain ⟨⟨geometry,legs⟩,faces⟩:=register
  have signed:=shellCut z P.size fs.faces geometry
  have cap:=budget M P T hm hb
  have area : 0≤valuation z (cycle own++neg (fs.faces.flatMap triangle)) ∧
      valuation z (cycle own++neg (fs.faces.flatMap triangle))≤8*(26-(P.size:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2:=by
    rw [signed.1,shellAmount M P T Z hg rev]
    exact ⟨by linarith only [cap.1],by linarith only [cap.2]⟩
  have perm : fs.faces.Perm (selected.faces.map (rtri u)++fs.faces.diff (selected.faces.map (rtri u))) :=
    facePartition faces
  have paid : Payment M z fs := sourcePayment M P T Z hb hg S A fixed few
    (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.pay M P T.full Z hm hg few (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart.tight_ordinary M hg S A fixed)) gauge
  have lifts : Payment M (z ∘ u) selected:=restrict M u paid
    (fun p hp=>of_decide_eq_true (List.all_eq_true.mp legs p hp)) perm
  have ground (j : ℕ) : u (own j)=own j:=by
    have v : (own j).val<39:=by change (16+j%16)%96<39;omega
    simp [u,rename,v]
  have rest:=subBudget M u P.size paid ground area signed.2 perm
  have layout : z ∘ u=circleChart M hg a rev (y ∘ u):=chartRename M hg a rev y P.size right sizes.2
  rw [layout] at lifts rest
  have billed:=tightAccounts M hm hg A fixed a rev (y ∘ u) selected lifts rest
  exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rows_impossible _ _ pencil _ (optimalRadius M.count) (by linarith only [M.above_fifth]) (radius_bound M).le billed
    (chart_floor M hg a rev (y ∘ u))

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
end
