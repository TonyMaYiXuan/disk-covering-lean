module

public import DiskCovering.N29.Lower.B17.Fan.Vector
meta import DiskCovering.N29.Lower.B17.Fan.Vector
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.Fan.VectorExit
meta import DiskCovering.N29.Lower.B17.Fan.VectorExit

@[expose] public section

section
section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords

def adjusted (p : Payment) : Payment := {p with cap:=p.cap-3/1000}
theorem original_rows : rows.all (fun p => checksAt 8 (adjusted p))=true := by native_decide

theorem checked_row {w : List Int} {p : Payment} (mem : p∈currentRows w) : checksAt 8 (adjusted p)=true := by
  obtain ⟨s,live,rfl⟩ := List.mem_map.mp mem
  have ok := List.all_eq_true.mp original_rows s live
  let v := if s.id<27 then (fs w s.id).getD 2 99 else s.c
  change _ && walk samples {adjusted s with c:=v} 8 fullBand fullBand=true
  rw [same_walk]
  exact ok

theorem tighter_inside {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} (book : insideCheck w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (hu : r≤(Root.cap:ℝ))
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    interior w (scaled d label)<(upper:ℝ)+221/10000 := by
  unfold insideCheck at book
  obtain ⟨angle,balance⟩ := Bool.and_eq_true_iff.mp book
  have each (s : Payment) (mem : s∈currentRows w) : localScore (scaled d label) s≤(s.cap:ℝ)+1/1000 := by
    have chart := s.actual_chart L freq hu real ((of_decide_eq_true angle).1 s mem)
    have bound := charged_at (scaled d label) (adjusted s) (checked_row mem) chart
    change localScore (scaled d label) s≤((s.cap-3/1000:ℚ):ℝ)+1/250 at bound
    push_cast at bound;linarith only [bound]
  have all := current_tolerance (1/1000) balance angle L freq hu real each
  linarith only [all]

def certificate := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.certificateAt (221/10000)

theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i k : Nat} (hit : words[i]?=some w)
    (live : needsFan w i=true) (cert : certificate w k=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (hu : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) : False :=
  DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.excludes_at hit live cert L freq coarse hu order H real (fun h => by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using tighter_inside h L freq hu real)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight
open DiskCovering.Exact.Certificate
def wordCutsPayload : CompactStream.Payload := ⟨126, String.intercalate "" [
    "00C1&0^Ehl5DyLwLsB&n0000Z(@EhbJ!!6Q5D,]EWu*x/P=8E&@LM7HLd~TLT2QrV7_gkKVXyUuxY%p~k1cjP$E4f[?oPvh&2[(%[?_D9?83xL&Jvr/yUsQ%",
    "3X6]Sj_SYLSAP/^U$,7n]$*z#;mg3P!7e?gKHx4s:Jk6S0ZI_85&:!wiV?_U0-&/M5(4THDiQ+.u!.4[lCbKMDw44ZvPzP&lCp_D:XNdmze*Cm62EE?iW0yo",
    "z?W3!62R&bDiXm80I)h"
  ]⟩
def wordCuts : Array (Nat × Nat) :=
  let flat := (wordCutsPayload.decode.getD #[]).map Int.toNat
  Array.ofFn (n := 63) fun i => (flat[2*i.val]!, flat[2*i.val+1]!)
def residualByGate : Array Nat := #[0,36,0,0,0,960,0,416,457,44,93,4,12]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt contains_index words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords

def itemCheck (domain : Array (List Int)) (q : Nat × Nat) :=
  match domain[q.1]? with
  | none => false
  | some w => DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.remaining w q.1 && certificate w q.2

theorem receipts : wordCuts.size=63 ∧ (wordCuts.toList.map Prod.fst).Nodup ∧
    wordCuts.all (itemCheck words.toArray)=true := by native_decide

def named (i : Nat) := wordCuts.toList.any fun q => decide (q.1=i)

def namedIndices : Std.HashSet Nat := Std.HashSet.ofList (wordCuts.toList.map fun q => q.1)
def namedByIndex (i : Nat) : Bool := namedIndices.contains i

@[csimp] theorem named_eq_index : named=namedByIndex := by
  funext i
  exact (contains_index Prod.fst wordCuts.toList i).symm
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.remaining w i && !named i

def countsByGate := words.zipIdx.foldl (fun acc p =>
  if remaining p.1 p.2 then
    let g := codeAt p.2
    acc.set! g (acc[g]?.getD 0+1)
  else acc) (Array.replicate 13 0)

theorem counts : countsByGate=residualByGate ∧ residualByGate.toList.sum=2022 ∧
    (words.zipIdx.filter (fun p => remaining p.1 p.2 || DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.isRadial p.1 p.2)).length=2026 := by native_decide

private theorem receipt_at {cuts : Array (Nat×Nat)} {domain : List (List Int)} {i : Nat} {w : List Int}
    (checked : cuts.all (itemCheck domain.toArray)=true)
    (listed : cuts.toList.any (fun q => decide (q.1=i))=true)
    (hit : domain[i]?=some w) : ∃ k,certificate w k=true := by
  obtain ⟨q,member,qi⟩ := List.any_eq_true.mp listed
  have eq : q.1=i := of_decide_eq_true qi
  have all : cuts.toList.all (itemCheck domain.toArray)=true := by simpa only [Array.all_toList] using checked
  have row := List.all_eq_true.mp all q member
  simp only [itemCheck,eq,List.getElem?_toArray,hit] at row
  exact ⟨q.2,(Bool.and_eq_true_iff.mp row).2⟩

theorem original_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int}
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (mem : w∈words) (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    ∃ i,words[i]?=some w ∧ (remaining w i=true ∨ (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.isRadial w i=true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,plain | special⟩ := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.original_word L freq coarse cap mem order H real
  · have outside : named i=false := Bool.eq_false_iff.mpr (fun yes => by
      unfold named at yes
      obtain ⟨k,paid⟩ := receipt_at (cuts:=wordCuts) (domain:=words) receipts.2.2 yes hit
      have test : needsFan w i=true := by
        unfold DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.remaining DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords.remaining at plain
        have original := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp plain).1).1
        unfold needsFan
        exact Bool.or_eq_true_iff.mpr (Or.inl original)
      exact excludes hit test paid L freq coarse cap order H real)
    exact ⟨i,hit,Or.inl (by simp only [remaining,plain,outside,Bool.not_false,Bool.and_true])⟩
  · exact ⟨i,hit,Or.inr special⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight
