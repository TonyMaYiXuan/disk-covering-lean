module

public import DiskCovering.N30.Lower.B17.Base16.Geometry205
meta import DiskCovering.N30.Lower.B17.Base16.Geometry205
public import DiskCovering.N30.Lower.B17.Base16.Geometry207
meta import DiskCovering.N30.Lower.B17.Base16.Geometry207
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell charged)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators

def key (i : Fin 33) : List ℕ×ℕ:=match words[i.val]? with
  | some [k,c]=>(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 c,k)
  | _=>([],0)
theorem key_read (i : Fin 33) : key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 (entry i).shift,(entry i).shape):=by rw [key,entry_word];rfl
private theorem catalog : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w=>(List.range 5).all (fun m=>(List.finRange 33).any (fun i=>decide (key i=(w,m)))))=true:=by native_decide
theorem lookup {w : List ℕ} {m : ℕ} (hit : w∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords) (small : m<5) : ∃i,key i=(w,m):=by
  obtain ⟨i,_,eq⟩:=List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp catalog w hit) m (List.mem_range.mpr small))
  exact ⟨i,of_decide_eq_true eq⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M R rev)
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.points M R K hb T
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev

theorem cut_paid (hn : (((Classification.MinimumStress.original M).val).m)=30) (m : ℕ) (ok : Hyp M R T m) : Fits Z r₀ (cut R.K m):=by
  have y : Z (node (tip m))=placed M rev T.z:=by
    by_cases h0 : m=0
    · rw [tip,ite_eq_left h0,←ok.2.1 h0];rfl
    · rw [tip,ite_eq_right h0];rfl
  have row := (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.actual_faces_at M R K hb T (tip m) y).2
  have price:=paid M R T hn hb m ok
  have size : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.atomsAt (tip m) (earMode m)).length=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.coreFaces M R T).length:=by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.coreFaces
    rw [ok.1]
    cases earMode m <;> rfl
  simp only [Fits,cut,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  change value _ (Energy.Graph.Physical.coords Z) ≤ _
  rw [value_append,neg,value_scale,Int.cast_neg,Int.cast_one]
  change valuation Z (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm R.K) + -1 * valuation Z ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.atomsAt (tip m) (earMode m)).flatMap (fun p=>triangle p.2)) ≤ _
  rw [ok.1] at row
  rw [sum_value,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.shell_value,row,size]
  push_cast
  nlinarith only [price]

include K hb in
theorem impossible (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) (loads : ∀u : RunPort R,u.1≠R.mark → loadedPort M R u)
    {m : ℕ} (ok : Hyp M R T m) (side : SideHyp M R T m) (pair : PairHyp M R T m) (row : ∃i,key i=(W,m)) : False:=by
  obtain ⟨i,match'⟩:=row
  have lab:=(key_read i).symm.trans match'
  have arr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 (entry i).shift=W:=congrArg Prod.fst lab
  have mode : (entry i).shape=m:=congrArg Prod.snd lab
  have c:=entry_checked i
  change ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 (entry i).shift)).all (fun c=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm c.form) &&
    (actual (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 (entry i).shift) false && actual (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 (entry i).shift) true)) &&
    Eight.TwoSite.checkFor (bills (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 (entry i).shift) (entry i).shape) (entry i)=true at c
  rw [arr,mode] at c
  obtain ⟨a,gram⟩:=Bool.and_eq_true_iff.mp c
  obtain ⟨range,vals⟩:=Bool.and_eq_true_iff.mp a
  have base:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.charged M R K hb hn hB S A two fill loads
  have old {q : Charge} (seen : q∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited W) : Fits Z r₀ q:=by
    have p:=base q (List.mem_append_left _ seen)
    have eq:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.first M R K hb T) (List.all_eq_true.mp range q seen)
    simpa only [Fits,eq] using p
  have mirror (b : Bool) : valuation Z (formRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.mirror b (other W b)))≤8*r₀^2:=by
    have real : actual W b=true:=by cases b <;> first | exact (Bool.and_eq_true_iff.mp vals).1 | exact (Bool.and_eq_true_iff.mp vals).2
    obtain ⟨p,found⟩:=Bool.and_eq_true_iff.mp real
    obtain ⟨lt,role⟩:=Bool.and_eq_true_iff.mp p
    rw [show ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev).length)=R.K from List.length_ofFn] at role
    have bounded := of_decide_eq_true lt
    have id:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.first M R K hb T (node (other W b)) (by
      change other W b%96<70
      rw [Nat.mod_eq_of_lt (by omega)];exact bounded)
    exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.real_mirror M R K hb Z (fun u hu=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.first M R K hb T u (by omega))
      b (other W b) (other W b) (id.trans (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.source_site M R K hb role).2) found
  have y : Z (node (tip m))=placed M rev T.z:=by
    by_cases z : m=0
    · rw [tip,ite_eq_left z,←ok.2.1 z];rfl
    · rw [tip,ite_eq_right z];rfl
  have arms:=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.actual_faces_at M R K hb T (tip m) y).1
  rw [ok.1] at arms
  have complete (q : Charge) (mem : q∈bills W m) : Fits Z r₀ q:=by
    rcases List.mem_append.mp mem with prev|last
    · rcases List.mem_append.mp prev with prev|std
      · rcases List.mem_append.mp prev with rods|pins
        · obtain ⟨v,reg,rfl⟩:=List.mem_map.mp rods
          rcases List.mem_append.mp reg with known|extra
          · exact old (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,known,rfl⟩)))
          · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
            rcases List.mem_append.mp extra with atom|back
            · exact arms v atom
            · obtain ⟨b,_,rfl⟩:=List.mem_map.mp back
              exact mirror b
        · exact old (List.mem_append_left _ (List.mem_append_right _ pins))
      · exact old (List.mem_append_right _ std)
    · rw [cuts,show ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev).length)=R.K from List.length_ofFn] at last
      rcases List.mem_append.mp last with head|tail
      · rw [List.mem_singleton.mp head]
        exact cut_paid M R K hb T (M.trace_initial.symm ▸ hn) m ok
      · split at tail
        · rename_i he
          rw [List.mem_singleton.mp tail]
          exact paid_pair M R T K hb (M.trace_initial.symm ▸ hn) (he ▸ pair)
        · rename_i notSeven
          split at tail
          · rename_i large
            rw [List.mem_singleton.mp tail]
            exact single_paid M R T K hb (M.trace_initial.symm ▸ hn) large notSeven ok side
          · contradiction
  have floor:=chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.interiorPoints M R K)
  change 8*(floorCap:ℝ)≤valuation (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb) objective at floor
  rw [←DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.first M R K hb T) DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.objective_range] at floor
  exact Eight.TwoSite.rejectFor _ Z r₀ (by linarith only [M.above_fifth]) (radius_bound M).le _ gram complete floor

theorem original (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (H : FullReadings M C h) (word : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords)
    (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) :
    T.y≠T.z ∧ ∀u∈deepSites (((Classification.MinimumStress.original M).val).center),(neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5 → (T.left≠T.right ∧ (u=T.y ∨ u=T.z)):=by
  have n : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  obtain ⟨K,_⟩:=H.roots rev
  have reject (m : ℕ) (lt : m<3) (ok : Hyp M H.rim T m) : False:=
    impossible M H.rim K n T hn hB S A two H.filling H.legs ok (fun e=>by omega) (fun e=>by omega) (lookup word (by omega))
  have eqs:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.shared M H.rim T
  have sz:=H.rim.size
  have sep : T.y≠T.z:=by
    intro eq
    by_cases same : T.left=T.right
    · have ears:=eqs (decide_eq_true same)
      exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M H.rim (i:=5) (j:=3) (by omega) (by omega) (by decide) (ears.1.symm.trans (eq.trans ears.2))
    · exact reject 0 (by decide) ⟨by simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear,earMode,same],fun _=>eq,fun e=>by omega⟩
  refine ⟨sep,?_⟩
  intro u deep low
  by_cases same : T.left=T.right
  · have ears:=eqs (decide_eq_true same)
    exact (reject 1 (by decide) ⟨by simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear,earMode,same],(fun e=>by omega),
      fun _=>⟨u,deep,low,fun e=>off_shell M H.rim deep _ (e.trans ears.1),fun e=>off_shell M H.rim deep _ (e.trans ears.2)⟩⟩).elim
  · refine ⟨same,?_⟩
    by_contra! miss
    exact reject 2 (by decide) ⟨by simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear,earMode,same],(fun e=>by omega),fun _=>⟨u,deep,low,miss.1,miss.2⟩⟩

theorem original_degree (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (H : FullReadings M C h) (word : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords)
    (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) {u : Fin (((Classification.MinimumStress.original M).val).m)} (deep : u∈deepSites (((Classification.MinimumStress.original M).val).center))
    (low : (neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5) :
    (neighbors (((Classification.MinimumStress.original M).val).center) u).card≠4 ∧
      (u=T.y → ¬∃i,key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev,5)) ∧
      (u=T.z → ¬∃i,key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev,6)):=by
  have n : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  obtain ⟨K,_⟩:=H.roots rev
  obtain ⟨yz,hit⟩:=original M hn hB S A two H word T
  obtain ⟨lr,whereAt⟩:=hit u deep low
  have run (m : ℕ) (large : 3≤m) (small : m<7) (side : SideHyp M H.rim T m) (r : ∃i,key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev,m)) : False:=
    impossible M H.rim K n T hn hB S A two H.filling H.legs
      ⟨by simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear,earMode,lr,show m≠1 by omega],(fun e=>by omega),(fun e=>by omega)⟩ side (fun e=>by omega) r
  constructor
  · intro four
    rcases whereAt with a|a
    · exact run 3 (by decide) (by decide) (fun _ _=>by
        change T.y∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) T.y).card≤5 ∧ T.y≠T.z ∧ _
        exact ⟨a ▸ deep,a ▸ low,yz,fun _=>a ▸ four⟩) (lookup word (by decide))
    · exact run 4 (by decide) (by decide) (fun _ _=>by
        change T.z∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) T.z).card≤5 ∧ T.y≠T.z ∧ _
        exact ⟨a ▸ deep,a ▸ low,yz,fun _=>a ▸ four⟩) (lookup word (by decide))
  · constructor
    · intro a r
      exact run 5 (by decide) (by decide) (fun _ _=>by
        change T.y∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) T.y).card≤5 ∧ T.y≠T.z ∧ _
        exact ⟨a ▸ deep,a ▸ low,yz,fun e=>by omega⟩) r
    · intro a r
      exact run 6 (by decide) (by decide) (fun _ _=>by
        change T.z∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) T.z).card≤5 ∧ T.y≠T.z ∧ _
        exact ⟨a ▸ deep,a ▸ low,yz,fun e=>by omega⟩) r

private theorem pair_table : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w=>[5,6,7].any (fun m=>(List.finRange 33).any (fun i=>decide (key i=(w,m)))))=true:=by native_decide

theorem unique_deep_low (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (H : FullReadings M C h) (word : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords)
    (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) {a b : Fin (((Classification.MinimumStress.original M).val).m)} (ad : a∈deepSites (((Classification.MinimumStress.original M).val).center)) (bd : b∈deepSites (((Classification.MinimumStress.original M).val).center))
    (al : (neighbors (((Classification.MinimumStress.original M).val).center) a).card≤5) (bl : (neighbors (((Classification.MinimumStress.original M).val).center) b).card≤5) : a=b:=by
  obtain ⟨yz,location⟩:=original M hn hB S A two H word T
  obtain ⟨na,dA⟩:=original_degree M hn hB S A two H word T ad al
  obtain ⟨nb,dB⟩:=original_degree M hn hB S A two H word T bd bl
  obtain ⟨neq,ap⟩:=location a ad al
  have bp:=(location b bd bl).2
  have deg {u : Fin (((Classification.MinimumStress.original M).val).m)} (ud : u∈deepSites (((Classification.MinimumStress.original M).val).center)) (low : (neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5) (n4 : (neighbors (((Classification.MinimumStress.original M).val).center) u).card≠4) :
      (neighbors (((Classification.MinimumStress.original M).val).center) u).card=5:=by
    have four:=interior_degree_at_least_four (((Classification.MinimumStress.original M).val).normalizedCover) (((Classification.MinimumStress.original M).val).prepared.private_points) u (mem_interiorSites.mp (Finset.mem_sdiff.mp ud).1)
    omega
  have p (leftSite rightSite : Fin (((Classification.MinimumStress.original M).val).m)) (ld : leftSite∈deepSites (((Classification.MinimumStress.original M).val).center)) (rd : rightSite∈deepSites (((Classification.MinimumStress.original M).val).center))
      (dl : (neighbors (((Classification.MinimumStress.original M).val).center) leftSite).card=5) (dr : (neighbors (((Classification.MinimumStress.original M).val).center) rightSite).card=5)
      (leftEq : leftSite=T.y) (rightEq : rightSite=T.z)
      (missL : ¬∃i,key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev,5)) (missR : ¬∃i,key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev,6)) : False:=by
    obtain ⟨m,mem,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp pair_table _ word)
    obtain ⟨i,_,lab⟩:=List.any_eq_true.mp ok
    have entry:=of_decide_eq_true lab
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact missL ⟨i,entry⟩
    · exact missR ⟨i,entry⟩
    · obtain ⟨K,_⟩:=H.roots rev
      exact impossible M H.rim K (M.trace_initial.symm ▸ hB) T hn hB S A two H.filling H.legs
        ⟨by simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear,earMode,neq],fun e=>by omega,fun e=>by omega⟩
        (fun _ k=>False.elim (k rfl)) (fun _=>⟨leftEq ▸ ld,rightEq ▸ rd,yz,leftEq ▸ dl,rightEq ▸ dr⟩) ⟨i,entry⟩
  rcases ap with aL|aR <;> rcases bp with bL|bR
  · exact aL.trans bL.symm
  · exact (p a b ad bd (deg ad al na) (deg bd bl nb) aL bR (dA.1 aL) (dB.2 bR)).elim
  · exact (p b a bd ad (deg bd bl nb) (deg ad al na) bL aR (dB.1 bL) (dA.2 aR)).elim
  · exact aR.trans bR.symm

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
end
