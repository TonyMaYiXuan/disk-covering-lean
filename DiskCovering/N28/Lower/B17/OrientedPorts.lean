module

public import DiskCovering.N28.Lower.B17.OriginalMarked
public import DiskCovering.N28.Lower.B18.OrientedLink
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.Perm.Fin
meta import DiskCovering.N28.Lower.B17.OriginalMarked
meta import DiskCovering.N28.Lower.B18.OrientedLink

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OrientedPorts
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Rod.TwoLayerBoundaryCount
open B18.SingleDeep.Links (neighbor)
open ClippedNinePorts.PortLinks DiskCovering.N28.Lower.B17.TwoDeep DiskCovering.N28.Lower.Energy.Area.BandWords ClippedNinePorts.MarkedWords
open scoped Classical BigOperators
noncomputable section

def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => unpack n (v/256) ++ [v%256-48]

theorem recover (w : List Nat) (hw : ∀ a∈w,a≤6) : unpack w.length (appendDigits "" w)=w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have ha:=hw a (by simp)
    have all:=ih (fun x hx=>hw x (by simp [hx]))
    have eq : appendDigits "" (w++[a])=256*appendDigits "" w+48+a := by simp [appendDigits]
    rw [List.length_append,eq]
    change unpack w.length ((256*appendDigits "" w+48+a)/256)++[(256*appendDigits "" w+48+a)%256-48]=_
    rw [show (256*appendDigits "" w+48+a)/256=appendDigits "" w by omega,
      show (256*appendDigits "" w+48+a)%256-48=a by omega,all]

private theorem bank_digits : banks.all (fun b=>decide (b.word.length=9 ∧ ∀a∈b.word,a≤6))=true := by native_decide

theorem bank_of_key (w : List Nat) (hl : w.length=9) (hw : ∀a∈w,a≤6) (hr : appendDigits "" w∈restKeys) :
    ∃ b∈banks,b.word=w := by
  rw [←exact_words] at hr
  obtain ⟨b,hb,he⟩:=List.mem_map.mp hr
  obtain ⟨len,bs⟩:=of_decide_eq_true (List.all_eq_true.mp bank_digits b hb)
  exact ⟨b,hb,by rw [← recover b.word bs,←recover w hw,len,hl,he]⟩

def order (flip : Bool) (t : Fin 9) : Equiv.Perm (Fin 9) :=
  if flip then (finCycle t).trans Fin.revPerm else finCycle t

private theorem ret_flip (a : Nat) : DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (reflectTag a)=DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance a := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

theorem move_slots (m : Move) (ht : m.turn<9) (v : Fin 9 → Nat) :
    m.word (List.ofFn v)=List.ofFn (v ∘ order m.flip ⟨m.turn,ht⟩) := by
  rw [B18.OrientedLink.same_word m ht v]
  apply congrArg List.ofFn
  funext i
  apply congrArg v
  have turn : Fin.ofNat 9 m.turn = ⟨m.turn,ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
  unfold B18.OrientedLink.reading
  rw [turn]
  have same : ∀ (b : Bool) (t i : Fin 9), B18.OrientedLink.slot b t i = order b t i := by
    decide +kernel
  exact same _ _ _

theorem represent (w : List Nat) (hw : w.length=9) : List.ofFn (fun i : Fin 9=>w.getD i.val 0)=w := by
  apply List.ext_getElem
  · simpa using hw.symm
  intro j h₁ h₂
  simp only [List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂,Option.getD_some]

theorem code_at {w : List Nat} (hw : w.length=9) (m : Move) (ht : m.turn<9) (i : Fin 9) :
    (action m w).getD i.val 0 =
      let x:=w.getD (order m.flip ⟨m.turn,ht⟩ i).val 0
      if m.flip then reflectTag x else x := by
  have mv : m.word w=List.ofFn (fun i : Fin 9=>w.getD (order m.flip ⟨m.turn,ht⟩ i).val 0) := by
    simpa only [represent w hw,Function.comp_def] using move_slots m ht (fun i : Fin 9=>w.getD i.val 0)
  have value (f : Fin 9 → Nat) : (List.ofFn f).getD i.val 0 = f i := by
    have hi : i.val < (List.ofFn f).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
  unfold action
  rw [mv]
  split
  · rw [List.map_ofFn, value]
    rfl
  · exact value _

theorem reading_at {w : List Nat} (hw : w.length=9) (m : Move) (ht : m.turn<9) :
    (action m w).length=9 ∧ ∀ i : Fin 9,DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance ((action m w).getD i.val 0)=
      DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (w.getD (order m.flip ⟨m.turn,ht⟩ i).val 0) := by
  have mv : m.word w=List.ofFn (fun i : Fin 9=>w.getD (order m.flip ⟨m.turn,ht⟩ i).val 0) := by
    simpa only [represent w hw,Function.comp_def] using move_slots m ht (fun i : Fin 9=>w.getD i.val 0)
  refine ⟨?_,fun i=>?_⟩
  · unfold action
    rw [mv]
    split <;> simp only [List.length_map,List.length_ofFn]
  · rw [code_at hw m ht i]
    split
    · exact ret_flip _
    · rfl

theorem digits_act {w : List Nat} (hw : ∀a∈w,a≤6) (m : Move) : ∀a∈action m w,a≤6 := by
  let x:=if m.flip then w.reverse else w
  have hx (a) (h : a∈x) : a≤6 := by
    apply hw
    by_cases flag : m.flip = true
    · simpa only [x, ite_eq_left flag, List.mem_reverse] using h
    · simpa only [x, ite_eq_right flag] using h
  have mv (a) (h : a∈m.word w) : a≤6 := by
    change a∈x.drop m.turn++x.take m.turn at h
    rcases List.mem_append.mp h with hd|ht
    · exact hx a (List.mem_of_mem_drop hd)
    · exact hx a (List.mem_of_mem_take ht)
  intro a ha
  by_cases h : m.flip=true
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp (by simpa only [action,h,ite_true] using ha)
    have hh:=mv b hb
    interval_cases b <;> decide
  · exact mv a (by simpa only [action,ite_eq_right h] using ha)

theorem step (b : Bool) (t i : Fin 9) :
    order b t (i+1)=if b then order b t i-1 else order b t i+1 := by
  cases b <;> simp [order,finCycle_apply,Fin.rev_add] <;> abel

private theorem two_step (b : Bool) (t i : Fin 9) :
    order b t (i+2)=if b then order b t i-2 else order b t i+2 := by
  have next : ∀ j : Fin 9, j+1+1=j+2 := by decide +kernel
  rw [←next i,step,step]
  cases b
  · exact next _
  · change order true t i - 1 - 1 = order true t i - 2
    rw [sub_sub]
    rfl

private theorem symmetric {a b : Colour} (h : sameSide a b) : sameSide b a := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

/-- Relabeling reads the same neighboring geometrical sectors. Reversal
reverses the ordered pairs and fixes the unlabeled side relation. -/
theorem local_comp {c : Fin 9 → Colour} (hc : localRule c) (b : Bool) (t : Fin 9) :
    localRule (c ∘ order b t) := by
  obtain ⟨z,one,two,⟨a,ha⟩,⟨d,hd⟩⟩:=hc
  refine ⟨?_,?_,?_,⟨(order b t).symm a,by simp [ha]⟩,⟨(order b t).symm d,by simp [hd]⟩⟩
  · intro i
    cases b
    · change c (order false t i) = 0 → c (order false t (i+1)) ≠ 0
      rw [show order false t (i+1)=order false t i+1 from step false t i]
      exact z _
    · change c (order true t i) = 0 → c (order true t (i+1)) ≠ 0
      rw [show order true t (i+1)=order true t i-1 from step true t i]
      intro hm hpre
      exact z _ hpre (by simpa only [sub_add_cancel] using hm)
  · intro i
    cases b
    · simp only [Function.comp_apply]
      rw [show order false t (i+1)=order false t i+1 from step false t i]
      exact one _
    · simp only [Function.comp_apply]
      rw [show order true t (i+1)=order true t i-1 from step true t i]
      intro h h'
      exact symmetric (by simpa only [sub_add_cancel] using one (order true t i-1) h' (by simpa only [sub_add_cancel] using h))
  · intro i
    cases b
    · simp only [Function.comp_apply]
      rw [show order false t (i+1)=order false t i+1 from step false t i,
        show order false t (i+2)=order false t i+2 from two_step false t i]
      exact two _
    · simp only [Function.comp_apply]
      rw [show order true t (i+1)=order true t i-1 from step true t i,
        show order true t (i+2)=order true t i-2 from two_step true t i]
      intro hm
      have h : order true t i-2+1=order true t i-1 := by abel
      have h' : order true t i-2+2=order true t i := sub_add_cancel _ _
      exact symmetric (by simpa only [h'] using two (order true t i-2) (by rw [h]; exact hm))

private theorem degree_comp (c : Fin 9 → Colour) (R : Equiv.Perm (Fin 9)) (k : Colour) :
    degreeOf (c ∘ R) k=degreeOf c k := by
  apply congrArg (fun n=>1+n)
  let p (i : Fin 9):=c i=k ∨ c i=3
  have h := Equiv.sum_comp R (fun j=>if p j then (1:Nat) else 0)
  simp only [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

private theorem separated (a b : Fin 9) (hab : a<b) (h : b≠a+1) (h' : a≠b+1) :
    a.val+2≤b.val ∧ b.val≤a.val+7 := by revert a b; decide
private theorem nonadj (a b : Fin 9) (h : a.val+2≤b.val ∧ b.val≤a.val+7) :
    b≠a+1 ∧ a≠b+1 := by revert a b; decide

private theorem choose_order {a b : Fin 9} (h : a≠b) :
    ∃ u v : Fin 9,u<v ∧ ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) := by
  rcases lt_or_gt_of_ne h with hh|hh
  · exact ⟨a,b,hh,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨b,a,hh,Or.inr ⟨rfl,rfl⟩⟩

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

theorem actual_shape {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (b : Bool) (t : Fin 9) : ∃ P : Ports A h9 x y, ∃ a f : Fin 9,
      let R:=order b t
      let c:=colour A (h9:=h9) x y ∘ R
      let s:=shapeOf c a f
      ((R a=P.first ∧ R f=P.second) ∨ (R a=P.second ∧ R f=P.first)) ∧
      allowed s ∧
      ((leftDegree s=(neighbors d x).card ∧ rightDegree s=(neighbors d y).card) ∨
       (leftDegree s=(neighbors d y).card ∧ rightDegree s=(neighbors d x).card)) := by
  let R:=order b t
  let c:=colour A (h9:=h9) x y
  obtain ⟨P⟩:=original_ports A h9 hd hne hu hn hp
  have adj:=adjacent A h9 hd hne hu hn hp
  have co:=TwoDeep.Ports.end_colours A P hd adj hp
  have split:=nonadj _ _ P.separated
  have sep : P.first≠P.second := by intro eq; have h:=P.separated.1; rw [eq] at h; omega
  have ne:=R.symm.injective.ne sep
  obtain ⟨a,f,haf,swap⟩:=choose_order ne
  have ends : ((R a=P.first ∧ R f=P.second) ∨ (R a=P.second ∧ R f=P.first)) := by
    rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have ends' (i) : (c ∘ R) i=3 ↔ i=a ∨ i=f := by
    show c (R i)=3 ↔ _
    rw [co]
    rcases ends with ⟨ea,ef⟩|⟨ea,ef⟩
    · rw [←ea,←ef,R.injective.eq_iff,R.injective.eq_iff]
    · rw [←ea,←ef,R.injective.eq_iff,R.injective.eq_iff,or_comm]
  have neighboring (i : Fin 9) : R (i+1)=R i+1 ∨ R i=R (i+1)+1 := by
    dsimp only [R]; rw [step]; cases b <;> simp
  have off : ¬(R f=R a+1 ∨ R a=R f+1) := by
    rcases ends with ⟨ea,ef⟩|⟨ea,ef⟩ <;> rw [ea,ef] <;> simp [split.1,split.2]
  have sep' : a.val+2≤f.val ∧ f.val≤a.val+7 := by
    apply separated _ _ haf
    · intro h; apply off; rw [h]; exact neighboring a
    · intro h; apply off; rw [h]; exact (neighboring f).symm
  have rule:=local_comp (TwoDeep.Ports.local_rule A P hd hne hu hn hp) b t
  have sd:=side_degrees (c ∘ R) haf ends' rule
  obtain ⟨hx,hy⟩:=actual_degree_values A (h9:=h9) hd adj
  rw [degree_comp,degree_comp,hx,hy] at sd
  refine ⟨P,a,f,ends,?_,sd⟩
  let s:=shapeOf (c ∘ R) a f
  have hi (u : Fin 28) (hm : u∈deepSites d) := interior_degree_at_least_four A.diagram.normalized hp u
    (mem_interiorSites.mp (Finset.mem_sdiff.mp hm).1)
  have h4x:=hi x (by rw [hd]; simp)
  have h4y:=hi y (by rw [hd]; simp)
  have upperL : leftDegree s≤9 := by dsimp only [s,leftDegree,shapeOf]; omega
  have upperR : rightDegree s≤9 := by dsimp only [s,rightDegree,shapeOf]; omega
  have zero (i) : neighbor s.tips i=true ↔ (c ∘ R) i=0 := by
    simp [s,shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf]
  refine ⟨sep'.1,sep'.2,?_,?_,?_,?_⟩
  · have ha:=(ends' a).2 (Or.inl rfl)
    exact Bool.eq_false_iff.mpr (fun h => (by decide : (3:Colour) ≠ 0) (ha.symm.trans ((zero a).mp h)))
  · have hf:=(ends' f).2 (Or.inr rfl)
    exact Bool.eq_false_iff.mpr (fun h => (by decide : (3:Colour) ≠ 0) (hf.symm.trans ((zero f).mp h)))
  · intro i h
    have ns:=rule.1 i ((zero i).mp h)
    exact Bool.eq_false_iff.mpr (fun h => ns ((zero (i+1)).mp h))
  · rcases sd with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨l.symm ▸ h4x,upperL,r.symm ▸ h4y,upperR⟩
    · exact ⟨l.symm ▸ h4y,upperL,r.symm ▸ h4x,upperR⟩
/-- The row and its physical DDS/ear star are selected in the same moved chart.
Its first two area caps are inequalities on the two polygons of this actual diagram. -/
def Payment {x y : Fin 28} (h9 : A.rim.size=9) (E : OwnerFace d) (m : Move)
    (ht : m.turn<9) (w : List Nat) : Prop :=
  let R:=order m.flip ⟨m.turn,ht⟩
  let c:=colour A (h9:=h9) x y ∘ R
  ∃ (P : Ports A h9 x y) (a f : Fin 9),
    ((R a=P.first ∧ R f=P.second) ∨ (R a=P.second ∧ R f=P.first)) ∧
    ∃ e ∈ entries, ∃ block ∈ DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks, ∃ r∈block.2.rows,
      allowed (shapeOf c a f) ∧ Fits e (shapeOf c a f) ∧ r.key=originalKey (action m w) e ∧
      ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]?=some r.key ∧
      (∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point,¬ (∀ q∈r.charges,q.Physical z)) ∧
      ∃ p s : ℚ, ∃ rest,r.charges.filterMap cap=p::s::rest ∧
        clippedPolygon C E ≤ (p:ℝ)*upperRadius^2 ∧ B16.LowDegree.DeepPayment.outerArea A ≤ (s:ℝ)*upperRadius^2

theorem transported {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (E : OwnerFace d) (m : Move) (ht : m.turn<9) (w : List Nat) (hlen : w.length=9)
    (digits : ∀ v∈w,v≤6) (hr : appendDigits "" (action m w)∈restKeys)
    (hread : ∀i : Fin 9,retainedAdvance (w.getD i.val 0)=A.advance (Fin.cast h9.symm i)) :
    Payment A (x:=x) (y:=y) h9 E m ht w := by
  let t : Fin 9:=⟨m.turn,ht⟩
  let R:=order m.flip t
  let c:=colour A (h9:=h9) x y ∘ R
  obtain ⟨len,read⟩:=reading_at hlen m ht
  obtain ⟨bank,hb,word⟩:=bank_of_key _ len (digits_act digits m) hr
  obtain ⟨P,a,f,hends,hs,H⟩:=actual_shape A h9 hd hne hu hn hp m.flip t
  let s:=shapeOf c a f
  have hw : consistent bank.word s := by
    intro i hi zero
    have hc : c i=0 := by simpa only [s,shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf,decide_eq_true_eq] using hi
    have ear:= (tip_colour A h9 hd hne hu hn hp (R i)).mp hc
    have hpos:=tip_positive A h9 hd hne (saturated17 A h17 h9 hd hne) hu hn hp (R i) ear
    have eq:= (read i).trans (hread (R i))
    rw [word] at zero
    rw [zero] at eq
    change 0=_ at eq
    omega
  obtain ⟨e,he,fit,B,hB,r,hr,hk,source,ha,ex⟩:=routed bank hb s hs hw
  obtain ⟨z,hz,paid⟩:=star_pays A hd hu hp s hs e fit H
  exact ⟨P,a,f,hends,e,he,B,hB,r,hr,hs,fit,by simpa only [word] using hk,source,ex,
    price_caps A h17 h9 hd hne (hd.symm ▸ hz) hu E s e r fit ha paid⟩

/-- Dispatch both original rings and all residual port rows directly from
one actual marked annulus. It also reports the location of any longer fan. -/
theorem from_cover {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) :
    ∃ T : Classification.OuterEar.Reading A (saturated17 A h17 h9 hd hne) E,
      (∃ i,4≤T.advances i) ∨
        (let w:=mark (DiskCovering.N28.Lower.B17.OriginalMarked.raw T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T)
         ∃ (m : Move) (ht : m.turn<9),
          (∃ B∈DiskCovering.N28.Lower.B17.ClippedNineShell.blocks, ∃ r∈B.2.rows,r.key=appendDigits "" (action m w) ∧
            (∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point,¬ (∀ q∈r.charges,q.Physical z))) ∨
          Payment A (x:=x) (y:=y) h9 E m ht w) := by
  obtain ⟨T⟩:=Classification.OuterEar.original_reading A (Or.inl h17) (saturated17 A h17 h9 hd hne) E hE
  refine ⟨T,?_⟩
  by_cases h : ∃ i,4≤T.advances i
  · exact Or.inl h
  · have small (i) : T.advances i≤3 := by by_contra! hi; exact h ⟨i,hi⟩
    obtain ⟨hl,hs,hds,hz,hmark,read⟩:=DiskCovering.N28.Lower.B17.OriginalMarked.actual_word T h17 h9 hE hu hn small
    let w:=mark (DiskCovering.N28.Lower.B17.OriginalMarked.raw T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T)
    have hw : w.length=9 := by simp [w,mark,hl]
    have digits (a) (ha : a∈w) : a≤6 := by
      rcases List.mem_or_eq_of_mem_set ha with hv|eq
      · have ds:=hds a hv; simp [DiskCovering.N28.Lower.Energy.Area.IndexedWords.digits] at ds; omega
      · rw [eq]; unfold DiskCovering.N28.Lower.B17.OriginalMarked.tag; split_ifs <;> decide
    obtain ⟨m,hm,direct|⟨hr,_⟩⟩:=at_marked _ hl hs hds hz (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T) hmark
    · have ht:m.turn<9 := by change m.turn<w.length at hm; simpa only [hw] using hm
      exact Or.inr ⟨m,ht,Or.inl direct⟩
    · have ht:m.turn<9 := by change m.turn<w.length at hm; simpa only [hw] using hm
      exact Or.inr ⟨m,ht,Or.inr (transported A h17 h9 hd hne hu hn hp E m ht w hw digits hr read)⟩

end
end DiskCovering.N28.Lower.B17.OrientedPorts
