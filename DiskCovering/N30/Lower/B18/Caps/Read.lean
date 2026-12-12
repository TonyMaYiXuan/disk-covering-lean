module

public import DiskCovering.N30.Lower.B18.Caps.Annulus
meta import DiskCovering.N30.Lower.B18.Caps.Annulus

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead
open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels K10.B18Actual.TenOuter DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan Classification.EighteenFan.OuterPairs Classification.ShortCaps
open scoped BigOperators

def marked (W : Word) (t : Fin 10) (h : Nat) := ∀ i j,W.skip i j=decide (i=t ∧ j.val=h)
def atShell (s : Fin 10) (rev : Bool) (i : Fin 10) := Single.B18Actual.OneCap.Frame.move s rev i
def reading (W : Word) (s : Fin 10) (rev : Bool) (t : Fin 10) (h : Nat) : Cut where
  steps:=List.ofFn (fun k : Fin 10=>let i:=atShell s rev k;W.width i + if i=t then 1 else 0)
  ear:=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev t).val
  offset:=if rev then W.width t-1-h else h

theorem inverse : ∀(s : Fin 10) (rev : Bool) (i j : Fin 10),
    atShell s rev (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i)=i ∧
    ((DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i).val=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev j).val ↔ i=j) := by native_decide

private theorem sizes (W : Word) (s : Fin 10) (rev : Bool) (t : Fin 10) (h : Nat) (i : Fin 10) :
    DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step (reading W s rev t h) (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i).val =
    W.width i + if i=t then 1 else 0 := by
  set k:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i
  dsimp only [DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step,reading]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  simpa [k] using congrArg (fun j=>W.width j + if j=t then 1 else 0) (inverse s rev i t).1

private theorem word_ext (a b : Word) (hw : ∀i,a.width i=b.width i)
    (hs : ∀i j,a.skip i j=b.skip i (j.cast (hw i))) : a=b := by
  obtain ⟨wa,sa⟩:=a
  obtain ⟨wb,sb⟩:=b
  change ∀i,wa i=wb i at hw
  have same:=funext hw
  subst wb
  have equal : sa=sb:=by funext i j;exact hs i j
  subst sb;rfl

/-- Read the cut in the same orientation chosen from the central fans.
In reverse order the distinguished jump is counted from the opposite end
of its own receiver. This also applies to a jump at the end of the cycle. -/
theorem realizes (W : Word) (s : Fin 10) (rev : Bool) (t : Fin 10) (h : Fin (W.width t))
    (unique : marked W t h.val) : W=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.realWord s rev (reading W s rev t h.val) := by
  let w:=reading W s rev t h.val
  have idx (i : Fin 10) : (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i).val=w.ear ↔ i=t:=(inverse s rev i t).2
  have lookup (i : Fin 10) : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i).val=W.width i+(if i=t then 1 else 0):=
    sizes W s rev t h.val i
  have widths (i : Fin 10) : W.width i=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.realWord s rev w).width i:=by
    change W.width i=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w _ - (if _=w.ear then 1 else 0)
    rw [lookup]; simp only [idx i]
    split <;> omega
  apply word_ext _ _ widths
  intro i j
  rw [unique i j]
  change decide (i=t ∧ j.val=h.val)=decide ((DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev i).val=w.ear ∧
    j.val=(if rev then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear-2-w.offset else w.offset))
  have count : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear=W.width t+1:=by simpa [w,reading] using lookup t
  have pos:=h.isLt
  have off : (if rev then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear-2-w.offset else w.offset)=h.val:=by
    rw [count]
    change (if rev then W.width t+1-2-(if rev then W.width t-1-h.val else h.val)
      else (if rev then W.width t-1-h.val else h.val))=h.val
    cases rev
    · simp
    · simp only [ite_true]; omega
  rw [off]; simp only [idx i]

def regular (W : Word) (s t : Fin 10) :=
  ∀i,W.width i+(if i=t then 1 else 0)=(if i=s then 0 else 2)

private theorem at_base : ∀(s : Fin 10) (rev : Bool) (k : Fin 10),atShell s rev k=s ↔ k=0 := by native_decide

private theorem regular_steps :
    List.ofFn (fun k : Fin 10=>if k=0 then (0:Nat) else 2)=0::List.replicate 9 2 := by native_decide

local instance : DecidableEq Cut := fun a b =>
  decidable_of_iff (a.steps = b.steps ∧ a.ear = b.ear ∧ a.offset = b.offset) (by cases a; cases b; simp)

private theorem regular_words (wide : Bool) : ∀e : Fin 9,balanced e∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide := by
  cases wide <;> native_decide

theorem undo : ∀(s : Fin 10) (r : Bool) (k : Fin 10),DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s r (atShell s r k)=k := by native_decide

def circle (s : Fin 10) (r : Bool) : Fin 10 ≃ Fin 10 :=
  ⟨atShell s r,DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s r,undo s r,fun i=>(inverse s r i i).1⟩

theorem true_steps (W : Word) (t : Fin 10) (h : Fin (W.width t)) (unique : marked W t h.val) (i : Fin 10) :
    steps W i=W.width i+(if i=t then 1 else 0) := by
  unfold K10.B18Actual.TenOuter.steps offset
  rw [←Fin.sum_univ_eq_sum_range (cost W i) (W.width i)]
  by_cases same : i=t
  · subst i
    have get (j : Fin (W.width t)) : cost W t j.val=1+(if j=h then 1 else 0):=by
      rw [cost,dite_eq_left j.isLt,unique]
      by_cases eq : j=h
      · subst j;simp
      · have miss : j.val≠h.val:=fun e=>eq (Fin.ext e)
        simp [eq,miss]
    simp [get,Finset.sum_add_distrib]
  · have get (j : Fin (W.width i)) : cost W i j.val=1:=by
      rw [cost,dite_eq_left j.isLt,unique]
      simp [same]
    simp [get,same]

theorem read_steps (W : Word) (s : Fin 10) (rev : Bool) (t : Fin 10) (h : Fin (W.width t))
    (unique : marked W t h.val) :
    (reading W s rev t h.val).steps=List.ofFn (fun k : Fin 10=>steps W (atShell s rev k)) := by
  apply congrArg List.ofFn
  funext k
  exact (true_steps W t h unique _).symm

theorem admitted (W : Word) (s : Fin 10) (rev : Bool) (t : Fin 10) (h : Fin (W.width t))
    (unique : marked W t h.val) (wide : Bool)
    (zero : steps W s=0) (other : ∀ i : Fin 10,i≠s → steps W i=1 ∨ steps W i=2 ∨ steps W i=3)
    (sum : ∑i : Fin 10,steps W i=18)
    (triples : (reading W s rev t h.val).steps.count 3≤(if wide then 3 else 2))
    (close : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.near wide (reading W s rev t h.val)=true) :
    reading W s rev t h.val∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide := by
  let w:=reading W s rev t h.val
  let p:=List.ofFn (fun j : Fin 9=>steps W (atShell s rev j.succ))
  have original:=read_steps W s rev t h unique
  have data : w.steps=0::p:=by
    change (reading W s rev t h.val).steps=_
    rw [original,List.ofFn_succ,(at_base s rev 0).mpr rfl,zero]
  have total : w.steps.sum=18:=by
    change (reading W s rev t h.val).steps.sum=_
    rw [original,List.sum_ofFn]
    exact ((circle s rev).sum_comp (steps W)).trans sum
  have letters (v : Nat) (hv : v∈p) : v=1 ∨ v=2 ∨ v=3:=by
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
    have pos : j.succ≠0:=Fin.succ_ne_zero j
    exact other _ (fun eq=>pos ((at_base s rev j.succ).mp eq))
  have ear : w.ear<10:=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev t).isLt
  have span : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear=W.width t+1:=by
    simpa [w,reading] using sizes W s rev t h.val t
  have slot : w.offset<DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear-1:=by
    rw [span]
    change (if rev then W.width t-1-h.val else h.val)<W.width t+1-1
    have owned:=h.isLt
    split <;> omega
  have box := DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word_of_original wide p (by simp [p]) letters (data ▸ total) (data ▸ triples)
    w.ear w.offset ear (by rw [←data];exact slot)
    (by rw [←data]; exact close)
  have cut : reading W s rev t h.val=⟨0::p,w.ear,w.offset⟩:=by change CapModels.Cut.mk w.steps w.ear w.offset = _; rw [data]
  exact cut.symm ▸ box

/-- Nine two-step receivers and an empty shell admit every position of the
single original ear, in either orientation of any central mother. -/
theorem regular_input (W : Word) (s : Fin 10) (rev : Bool) (t : Fin 10) (h : Fin (W.width t))
    (shape : regular W s t) (wide : Bool) : reading W s rev t h.val∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide := by
  have no : t≠s:=by
    intro same
    have a:=shape t
    simp [same] at a
  have unit : W.width t=1:=by
    have a:=shape t
    simp [no] at a
    omega
  have slot : h.val=0:=by have hr:=h.isLt;omega
  let k:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.oldIndex s rev t
  have left : k.val≠0:=by
    intro zero
    have kn : k=0:=Fin.ext zero
    have source:=(inverse s rev t s).1
    change atShell s rev k=t at source
    exact no (source.symm.trans ((at_base s rev k).mpr kn))
  let j : Fin 9:=⟨k.val-1,by have hi:=k.isLt;omega⟩
  have ear : k.val=j.val+1:=by change k.val=k.val-1+1;omega
  have digits : (reading W s rev t h.val).steps=0::List.replicate 9 2:=by
    change List.ofFn (fun u : Fin 10=>W.width (atShell s rev u) + if atShell s rev u=t then 1 else 0)=_
    rw [←regular_steps]
    apply congrArg List.ofFn
    funext u
    rw [shape]; simp only [at_base s rev u]
  have offset : (reading W s rev t h.val).offset=0:=by cases rev <;> simp [reading,unit,slot]
  have exactWord : reading W s rev t h.val=balanced j:=by
    change CapModels.Cut.mk _ k.val _=CapModels.Cut.mk _ (j.val+1) 0
    rw [show (List.ofFn (fun u : Fin 10=>W.width (atShell s rev u)+if atShell s rev u=t then 1 else 0))=_
      from digits,ear,show (if rev then W.width t-1-h.val else h.val)=0 from offset]
  exact exactWord.symm ▸ regular_words wide j

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram)

theorem original_sum (hb : M.diagram.B=18) (one : ears D=1) : ∑i : Fin 10,steps (originalWord M P hk whole) i=18 := by
  let W:=originalWord M P hk whole
  have part (i : Fin 10) : steps W i=∑j,jump M P whole (shellIdx M P hk i) j:=by
    have read:=true_offset M P hk whole (mixed_span M P whole one.le) i (W.width i)
    exact read.trans (Planar.B18Actual.RunGeometry.sum_steps M P whole _)
  change ∑i : Fin 10,steps W i=18
  simp_rw [part]
  exact ((finCongr hk.symm).sum_comp (fun i=>∑j,jump M P whole i j)).trans ((runs M P whole one.le).total.trans hb)

/-- Exactly one skipped jump in the actual fan traversal, with both the
receiver and the position of the jump returned from the original disk. -/
theorem original (one : ears D=1) :
    ∃t : Fin 10,∃h : Fin ((originalWord M P hk whole).width t),
    marked (originalWord M P hk whole) t h.val := by
  have few : ears D≤1:=one.le
  have count : (Planar.B18Actual.RunGeometry.marked M P whole).card=1:=(Planar.B18Actual.RunGeometry.ear_count M P whole few).trans one
  obtain ⟨⟨t,h⟩,only⟩:=Finset.card_eq_one.mp count
  have tagged (i : Fin P.size) (j : Fin (width M P whole i)) :
      jump M P whole i j=2 ↔ i.val=t.val ∧ j.val=h.val := by
    have eq : jump M P whole i j=2 ↔ (⟨i,j⟩ : Port M P whole)=⟨t,h⟩ := by
      have membership : (⟨i,j⟩ : Port M P whole)∈Planar.B18Actual.RunGeometry.marked M P whole ↔ jump M P whole i j=2:=by
        simp only [Planar.B18Actual.RunGeometry.marked,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [←membership,only,Finset.mem_singleton]
    rw [eq]
    constructor
    · intro same
      constructor
      · exact congrArg (fun z : Port M P whole=>z.1.val) same
      · exact congrArg (fun z : Port M P whole=>z.2.val) same
    · rintro ⟨site,slot⟩
      have same : i=t:=Fin.ext site
      subst i
      have same : j=h:=Fin.ext slot
      subst j;rfl
  let a:=t.cast hk
  have same : shellIdx M P hk a=t:=by apply Fin.ext;rfl
  have size : (originalWord M P hk whole).width a=width M P whole t:=congrArg (width M P whole) same
  refine ⟨a,h.cast size.symm,?_⟩
  intro i j
  change decide (jump M P whole (shellIdx M P hk i) j=2)=decide (i=a ∧ j.val=h.val)
  have component : (shellIdx M P hk i).val=t.val ↔ i=a:=by
    change i.val=a.val ↔ i=a
    exact Fin.ext_iff.symm
  simp only [tagged (shellIdx M P hk i) j,component]

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead
