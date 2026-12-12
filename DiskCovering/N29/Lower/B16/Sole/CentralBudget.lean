module

public import DiskCovering.N29.Lower.B16.Sole.CentralFaces
meta import DiskCovering.N29.Lower.B16.Sole.CentralFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen
open scoped BigOperators Classical
def limit (k : ℕ) : ℚ := if k=5 then 2311/100 else if k=6 then 2340/100 else if k=7 then 2342/100 else 2314/100

def tally (j : Fin 4) (a b c h : ℕ) : ℚ :=
  (j.val+5:ℕ)*charge j 0+h*(charge j 1-charge j 0)+a*charge j 2+b*charge j 3+c*charge j 4
def turn (j : Fin 4) := max (2*mu j*piBounds.lo) (2*mu j*piBounds.hi)

theorem budgets : ∀ (j : Fin 4) (a b c h : Fin 13),a.val+b.val+c.val+j.val+5=12 →
    h.val+b.val+2*c.val=12 → h.val<j.val+5 → (j.val=2 → h.val≠6) →
    tally j a.val b.val c.val h.val+turn j<limit (j.val+5) := by native_decide

theorem pi_turn (j : Fin 4) : 2*(mu j:ℝ)*Real.pi≤(turn j:ℝ) := by
  unfold turn;push_cast
  by_cases pos : 0≤2*(mu j:ℝ)
  · exact (mul_le_mul_of_nonneg_left pi_contains.2 pos).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left pi_contains.1 (le_of_not_ge pos)).trans (le_max_left _ _)

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable (P : ShellPatch (positiveOwners d) Q D.labels.1)

theorem countsActual (A : Autonomous d mark r D.labels Q) {x : Fin n} (C : Circle D Q x)
    (sz : P.size=12) (q13 : Q.card=13) (attach : n<(positiveOwners d).card+Q.card+4)
    (noDiam : ∀ i,P.vertices (opposite i)∉neighbors D.labels.1 (P.vertices i))
    (j : Fin 4) (deg : (neighbors D.labels.1 x).card=j.val+5) :
    let S:=pure D Q x;let G:=stars D Q x;let a:=cells P S 0;let b:=cells P S 1;let c:=cells P S 2;let h:=cells P G 1
    tally j a b c h+turn j<limit (j.val+5) := by
  let S:=pure D Q x;let G:=stars D Q x
  have Fsize : (F D Q).card=12 := by
    have h := P.face_count
    change (F D Q).card+P.size+2=2*Q.card at h
    omega
  have Gsize : G.card=j.val+5:=C.star.2.1.trans deg
  have both:=Finset.card_filter_add_card_filter_not (s:=F D Q) (p:=fun f=>x∈f)
  change G.card+S.card=_ at both
  have off := (Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2
  let h:=cells P G 1
  have less : h<G.card:=star_has_chord P A attach C sz (Finset.card_pos.mp (by change 0<S.card;have := j.isLt;omega))
  have p (f) (mem : f∈S) : arity P f≤2 :=(counts P sz x off (Finset.mem_filter.mp mem).1).1
  have g (f) (mem : f∈G) : arity P f≤1:= (counts P sz x off (Finset.mem_filter.mp mem).1).2 (Finset.mem_filter.mp mem).2
  have num : cells P S 0+cells P S 1+cells P S 2=S.card := by
    have ones : (∑ _ ∈ S,(1:ℕ))=S.card:=by simp
    rw [←ones]
    simp only [cells,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f mem;have:=p f mem;split_ifs <;> omega
  have part : (∑ f∈S,arity P f)=cells P S 1+2*cells P S 2 := by
    simp only [cells,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f mem;have:=p f mem;split_ifs <;> omega
  have grad : (∑ f∈G,arity P f)=h := by
    simp only [h,cells,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro f mem;have:=g f mem;split_ifs <;> omega
  have full:=Finset.sum_filter_add_sum_filter_not (F D Q) (fun f=>x∈f) (arity P)
  change (∑ f∈G,arity P f)+(∑ f∈S,arity P f)=_ at full
  rw [grad,part,total_arity,sz] at full
  have sevenCase (eq : j.val=2) : h≠6:=seven P sz noDiam C (by omega)
  exact budgets j ⟨cells P S 0,by omega⟩ ⟨cells P S 1,by omega⟩ ⟨cells P S 2,by omega⟩ ⟨h,by omega⟩ (by dsimp;omega)
    (by dsimp;omega) (by dsimp;omega) sevenCase

theorem upper (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {s : ℝ} (sp : 0<s) (unit : s*r≤1)
    {x : Fin n} (C : Circle D Q x) (sz : P.size=12) (q13 : Q.card=13) (attach : n<(positiveOwners d).card+Q.card+4)
    (noDiam : ∀ i,P.vertices (opposite i)∉neighbors D.labels.1 (P.vertices i))
    (j : Fin 4) (deg : (neighbors D.labels.1 x).card=j.val+5) :
    (∑ f∈F D Q,faceCost P s T f)<(limit (j.val+5):ℝ) := by
  let S:=pure D Q x
  let G:=stars D Q x
  let k:=arity P
  have pick (H : FaceSet n) (i : ℕ) (z : ℝ) :
      (∑ f∈H,if k f=i then z else 0)=(cells P H i:ℝ)*z:=by
    rw [←Finset.sum_filter];simp [cells,k]
  have separate (f) (mem : f∈S) : k f≤2:=(counts P sz x
    (Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2 (Finset.mem_filter.mp mem).1).1
  have purePrice : (∑ f∈S,(charge j (pureRole (k f)):ℝ))=
      (cells P S 0:ℝ)*charge j 2+(cells P S 1:ℝ)*charge j 3+(cells P S 2:ℝ)*charge j 4:=by
    rw [←pick,←pick,←pick,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f mem
    have lim:=separate f mem
    rcases (show k f=0 ∨ k f=1 ∨ k f=2 by omega) with e|e|e <;> simp [e,pureRole]
  have starPrice : (∑ f∈G,(charge j (starRole (k f)):ℝ))=((j.val+5:ℕ):ℝ)*(charge j 0:ℝ)+
      (cells P G 1:ℝ)*((charge j 1:ℝ)-charge j 0):=by
    have num : G.card=j.val+5:=C.star.2.1.trans deg
    have start : ((j.val+5:ℕ):ℝ)*(charge j 0:ℝ)=(∑ _f∈G,(charge j 0:ℝ)):=by simp [num]
    rw [start,←pick,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases e : k f=1 <;> simp [starRole,e]
  have starsPay:=Finset.sum_le_sum (s:=G) (f:=fun f=>faceCost P s T f-(mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)
    (g:=fun f=>(charge j (starRole (k f)):ℝ)) (fun f h=>by
      simpa only [(Finset.mem_filter.mp h).2,ite_true] using face P A M sp unit T pos j sz C (Finset.mem_filter.mp h).1)
  have purePay:=Finset.sum_le_sum (s:=S) (f:=faceCost P s T) (g:=fun f=>(charge j (pureRole (k f)):ℝ)) (fun f h=>by
    simpa only [(Finset.mem_filter.mp h).2,ite_false,sub_zero] using face P A M sp unit T pos j sz C (Finset.mem_filter.mp h).1)
  have sumAngles : (∑ f∈G,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=2*Real.pi:=C.star.2.2
  rw [starPrice,Finset.sum_sub_distrib,←Finset.mul_sum,sumAngles] at starsPay
  rw [purePrice] at purePay
  have all:=Finset.sum_filter_add_sum_filter_not (F D Q) (fun f=>x∈f) (faceCost P s T)
  change (∑ f∈G,faceCost P s T f)+(∑ f∈S,faceCost P s T f)=_ at all
  have h : (tally j (cells P S 0) (cells P S 1) (cells P S 2) (cells P G 1):ℝ)+(turn j:ℝ)<(limit (j.val+5):ℝ):=by
    exact_mod_cast countsActual P A C sz q13 attach noDiam j deg
  unfold tally at h;push_cast at h
  push_cast at starsPay
  have pi_bound : (mu j:ℝ)*(2*Real.pi)≤(turn j:ℝ) := by
    rw [←mul_assoc, mul_comm (mu j:ℝ) 2]
    exact pi_turn j
  linarith only [starsPay,purePay,all,pi_bound,h]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
