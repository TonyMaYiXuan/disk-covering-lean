module

public import DiskCovering.N29.Lower.B17.Valence.FaceData
public import DiskCovering.N29.Lower.B17.RadialPropagationExit
meta import DiskCovering.N29.Lower.B17.Valence.FaceData
meta import DiskCovering.N29.Lower.B17.RadialPropagationExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Fan.B17Unit22.FanCentral DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanWords Fan.B17Unit22.FanScalar Classification.B17Unit22.FanTriangle Fan.B17Unit22.FanLedger Exact.Interval.ScalarTrigInterval

def atNode (v : Nat) : Int := if 17≤v ∧ v<27 then prices.getD (v-17) 0 else 0
def radiusCap (s : Payment) : ℚ := (charges.getD (s.id-17) 0:ℚ)/10000000+
  (height atNode s:ℚ)*piBounds.hi/100000+1/1000-1/250

theorem source_inputs : words[6526]?=some sourceWord ∧ codeAt 6526=8 ∧
    DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation.remaining sourceWord 6526=true ∧ insideCheck sourceWord=true ∧
    degrees=(List.range 10).map (fun k=>((Fan.B17Unit22.FanWords.currentStar sourceWord (17+k)).ids.length)) ∧
    prices=degrees.map (fun k=>max (-18000:Int) (min 18000 (6000*((k:Int)-6)))) ∧
    ((currentStars sourceWord).map (fun s=>atNode s.center)).sum=0 ∧
    (gammaFor (currentRows sourceWord)).all (fun x=>decide (atNode x.1=0))=true ∧
    ((currentRows sourceWord).map (fun s=>upperFace atNode s (radiusCap s))).sum-
      (18668+12132)*(2*piBounds.lo)/100000≤sourceCeiling+221/10000 := by native_decide

theorem runs_cover : (DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected.all fun i=>match words[i]? with
    | some w=>decide (((runs w).flatMap slots).Perm (1::ordinary))
    | none=>false)=true := by native_decide

theorem charts : ((currentRows sourceWord).all fun s=>checksAt 8 (shifted atNode s (radiusCap s)))=true := by native_decide

theorem sum_face_le {α : Type} (xs : List α) (v : α→ℝ) (u : α→ℚ) (h : ∀ x∈xs,v x≤u x) :
    (xs.map v).sum≤((xs.map u).sum:ℚ) := by
  induction xs with
  | nil => simp
  | cons x l ih=>
    simpa only [List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add (h x (by simp)) (ih (fun y m=>h y (by simp [m])))

theorem zero_owner_sum (xs : List Key) (p : Nat→Point) (h : ∀ x∈xs,atNode x.1=0) :
    (xs.map (weight (rate atNode) p)).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x l ih=>simp only [List.map_cons,List.sum_cons,weight,rate,h x (by simp),Int.cast_zero,zero_div,zero_mul,
      ih (fun y m=>h y (by simp [m])),add_zero]

theorem convert_star_totals (ss : List Link) :
    (ss.map (fun s=>rate atNode s.center)).sum=(((ss.map (fun s=>atNode s.center)).sum:Int):ℝ)/100000 := by
  induction ss with
  | nil=>simp
  | cons x l ih=>simp only [List.map_cons,List.sum_cons,rate,Int.cast_add,add_div,←ih]

noncomputable def Required (w : List Int) (p : Nat→Point) (i : Nat) : Prop :=
  (∀ μ : Nat→ℝ,2*(price:ℝ)*Real.pi+((runs w).map (segment μ w p)).sum≤ceiling μ w p) ∧
    (i=6526 → adjusted (rate atNode) w p≤(sourceCeiling:ℝ)+221/10000)

attribute [local irreducible] words DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected insideCheck currentRows currentStars in
set_option maxHeartbeats 600000 in
theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (word : words[i]?=some T.word) (last : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true) :
    Required T.word (scaled d T.label) i := by
  let p := scaled d T.label
  have supported := List.all_eq_true.mp DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected_inputs.2.2.1 (T.word,i) (List.mk_mem_zipIdx_iff_getElem?.mpr word)
  have mem : i∈DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected := of_decide_eq_true (by simpa only [last,Bool.not_true,Bool.false_or] using supported)
  have present := List.all_eq_true.mp DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected_inputs.2.2.2 i mem
  simp only [word] at present
  have inside := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp present).1).2
  have A (μ : Nat→ℝ) := sound μ T L cap inside (DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.original T L cap word last)
  have perm := List.all_eq_true.mp runs_cover i mem
  simp only [word] at perm
  have ring := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.from_original T.word D.incidences.recurs L.covering cap T.arcs
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp present).2).1 T.faces_mem
  refine ⟨fun μ=>(closed_ring μ ring (runs T.word) (of_decide_eq_true perm)).symm.le.trans (A μ),?_⟩
  rintro rfl
  have ident : T.word=sourceWord := Option.some.inj (word.symm.trans source_inputs.1)
  obtain ⟨_,_,_,_,_,_,zero0,allzero,bound⟩ := source_inputs
  have zero (q : Key) (m : q∈gammaFor (currentRows T.word)) : atNode q.1=0 :=
    of_decide_eq_true (List.all_eq_true.mp allzero q (ident ▸ m))
  have owners0 : owners (rate atNode) T.word p=0 := zero_owner_sum _ _ zero
  have stars0 : starTotal (rate atNode) T.word=0 := by
    unfold starTotal;rw [convert_star_totals,ident,zero0];norm_num
  let qr (s : Payment) := upperFace atNode s (radiusCap s)
  have insideBooks := inside
  unfold insideCheck at insideBooks
  have sum := sum_face_le (currentRows T.word) (centerCost (rate atNode) p) qr (by
    intro s ms
    have phys := s.actual_chart L D.incidences.recurs cap T.faces_mem ((of_decide_eq_true (Bool.and_eq_true_iff.mp insideBooks).1).1 s ms)
    exact shifted_upper atNode p s _ (current_checks T.word ms) (List.all_eq_true.mp charts s (ident ▸ ms)) phys)
  have ledger := A (rate atNode)
  change adjusted (rate atNode) T.word p≤_ at ledger ⊢
  unfold ceiling at ledger
  rw [stars0,owners0,zero_mul,add_zero,add_zero] at ledger
  have rational : (((currentRows T.word).map qr).sum:ℝ)-(18668+12132)*(2*(piBounds.lo:ℝ))/100000≤(sourceCeiling:ℝ)+221/10000 := by
    rw [ident]
    have le := (Rat.cast_le (K:=ℝ)).2 bound
    push_cast at le ⊢
    exact le
  linarith only [ledger,sum,rational,pi_contains.1]

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample
