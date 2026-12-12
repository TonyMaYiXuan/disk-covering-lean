module

public import DiskCovering.N25.Lower.Exact.StagedLinearCertificate

@[expose] public section

/-!
Finite integer partitions followed by exact rational linear certificates.
The integer search is over compositions of the declared total.  Every
composition must lie in one checked leaf box.  Thus a flattened source
split tree is accepted only when its leaves really cover all integer
possibilities; no branch number or external tree traversal is trusted.

Leaf inequalities use the original continuous box and add the integer
box bounds as explicit rows.  This keeps every chronological scalar fact
on the same original vector and prevents a leaf from changing a previously
proved fact or silently tightening a continuous coordinate.
-/
namespace DiskCovering.N25.Lower.Exact.LinearCertificate.IntegerPartition

open scoped BigOperators

def compositions : Nat → Nat → List (List Nat)
  | 0, t => if t=0 then [[]] else []
  | k+1, t => (List.range (t+1)).flatMap fun a =>
      (compositions k (t-a)).map (fun z=>a::z)

theorem compositions_complete (z : List Nat) :
    z∈compositions z.length z.sum := by
  induction z with
  | nil => simp [compositions]
  | cons a z ih =>
      simp only [List.length_cons,List.sum_cons,compositions]
      apply List.mem_flatMap.mpr
      refine ⟨a,?_,?_⟩
      · simp only [List.mem_range]
        omega
      · apply List.mem_map.mpr
        refine ⟨z,?_,rfl⟩
        simpa using ih

abbrev Domain := Array (Nat×Nat)

def contains (d : Domain) (z : List Nat) : Bool :=
  decide (d.size=z.length ∧
    ∀i:Fin d.size,d[i].1≤z.getD i.val 0 ∧ z.getD i.val 0≤d[i].2)

structure Leaf where
  domain : Domain
  closing : Combination
  deriving Repr,Inhabited

def checkCover (k total : Nat) (leaves : Array Leaf) : Bool :=
  (compositions k total).all fun z =>
    leaves.toList.any fun leaf=>contains leaf.domain z

theorem checkCover_sound {k total : Nat} {leaves : Array Leaf}
    (h:checkCover k total leaves=true) (z : List Nat)
    (hlen:z.length=k) (hsum:z.sum=total) :
    ∃leaf∈leaves.toList,contains leaf.domain z=true := by
  have hz:z∈compositions k total := by
    simpa only [hlen,hsum] using compositions_complete z
  have hh:=List.all_eq_true.mp h z hz
  exact List.any_eq_true.mp hh

def upperRow (slot bound : Nat) : Row := ⟨#[(slot,1)],bound⟩
def lowerRow (slot bound : Nat) : Row := ⟨#[(slot,-1)],-(bound:ℚ)⟩

def domainRows (slots : Array Nat) (d : Domain) : Array Row :=
  ((List.range slots.size).flatMap fun i=>
    [upperRow (slots.getD i 0) (d.getD i (0,0)).2,
     lowerRow (slots.getD i 0) (d.getD i (0,0)).1]).toArray

def allRows (p : Program) : Array Row := stageRows p p.derived.size

def leafRows (p : Program) (slots : Array Nat) (leaf : Leaf) : Array Row :=
  allRows p ++ domainRows slots leaf.domain

def checkLeaf (p : Program) (slots : Array Nat) (leaf : Leaf) : Bool :=
  decide (leaf.domain.size=slots.size ∧ leaf.closing.objective=#[] ∧
    leaf.closing.claimed<0) &&
  checkCombination p.box (leafRows p slots leaf) leaf.closing

def check (p : Program) (firstUse slots : Array Nat) (total : Nat)
    (leaves : Array Leaf) : Bool :=
  (((decide (∀i:Fin slots.size,slots[i]<p.box.lower.size) &&
    checkStages p firstUse) &&
    leaves.toList.all (checkLeaf p slots)) &&
    checkCover slots.size total leaves)

theorem check_parts {p : Program} {firstUse slots : Array Nat} {total : Nat}
    {leaves : Array Leaf} (h:check p firstUse slots total leaves=true) :
    (∀i:Fin slots.size,slots[i]<p.box.lower.size) ∧
    checkStages p firstUse=true ∧
    (∀leaf∈leaves.toList,checkLeaf p slots leaf=true) ∧
    checkCover slots.size total leaves=true := by
  obtain ⟨ha,hcover⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨hb,hleaves⟩:=Bool.and_eq_true_iff.mp ha
  obtain ⟨hslots,hstage⟩:=Bool.and_eq_true_iff.mp hb
  exact ⟨of_decide_eq_true hslots,hstage,
    fun leaf hl=>List.all_eq_true.mp hleaves leaf hl,hcover⟩

noncomputable section

private theorem eval_singleton {n slot : Nat} (hslot:slot<n)
    (weight : ℚ) (x : Fin n→ℝ) :
    eval n #[(slot,weight)] x=(weight:ℝ)*x ⟨slot,hslot⟩ := by
  unfold eval
  rw [Finset.sum_eq_single (⟨slot,hslot⟩:Fin n)]
  · simp [coefficient]
  · intro j _ hj
    have hne:slot≠j.val := by
      intro he
      apply hj
      exact Fin.ext he.symm
    simp [coefficient,hne]
  · simp

theorem domainRows_sound {p : Program} {slots : Array Nat} {d : Domain}
    (hslots:∀i:Fin slots.size,slots[i]<p.box.lower.size)
    (x : Fin p.box.lower.size→ℝ) (z : List Nat)
    (hz:z.length=slots.size) (hd:contains d z=true)
    (hvalue:∀i:Fin slots.size,x ⟨slots[i],hslots i⟩=(z.getD i.val 0:ℝ)) :
    ∀row∈(domainRows slots d).toList,row.Holds x := by
  obtain ⟨hsize,hbounds⟩:=of_decide_eq_true hd
  have hsize':d.size=slots.size:=hsize.trans hz
  intro row hr
  change row∈(List.range slots.size).flatMap _ at hr
  obtain ⟨i,hi,hr⟩:=List.mem_flatMap.mp hr
  have hi':i<slots.size:=List.mem_range.mp hi
  have hiD:i<d.size:=by omega
  let j:Fin slots.size:=⟨i,hi'⟩
  have hbound:=hbounds ⟨i,hiD⟩
  have hv:=hvalue j
  have hslot:slots.getD i 0<p.box.lower.size:=by simpa [j,hi'] using hslots j
  have hv':x ⟨slots.getD i 0,hslot⟩=(z.getD i 0:ℝ):=by simpa [j,hi'] using hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · change eval _ #[(slots.getD i 0,1)] x≤(upperRow (slots.getD i 0) (d.getD i (0,0)).2).upper
    dsimp only [upperRow]
    rw [eval_singleton hslot,hv']
    norm_num
    simpa using (Nat.cast_le (α := ℝ)).mpr (show z.getD i 0≤(d.getD i (0,0)).2 by simpa [hiD] using hbound.2)
  · change eval _ #[(slots.getD i 0,-1)] x≤(lowerRow (slots.getD i 0) (d.getD i (0,0)).1).upper
    dsimp only [lowerRow]
    rw [eval_singleton hslot,hv']
    push_cast
    have hh:(d.getD i (0,0)).1≤z.getD i 0:=by simpa [hiD] using hbound.1
    have hh':((d.getD i (0,0)).1:ℝ)≤z.getD i 0:=by exact_mod_cast hh
    linarith

theorem allRows_sound (p : Program) (firstUse : Array Nat)
    (hstage:checkStages p firstUse=true)
    (x : Fin p.box.lower.size→ℝ) (hx:p.box.Contains x)
    (hsem:StageSemantics p firstUse x) :
    ∀row∈(allRows p).toList,row.Holds x := by
  have hp:=staged_primitive_sound p firstUse hstage x hx hsem
  have hd:=staged_derived_sound p firstUse hstage x hx hsem
  intro row hr
  obtain ⟨i,hi_lt,rfl⟩:=List.mem_iff_getElem.mp hr
  have his:i<p.primitive.size+p.derived.size:=by
    simpa [allRows,stageRows] using hi_lt
  change ((allRows p).toList[i]).Holds x
  rw [Array.getElem_toList]
  change (stageRows p p.derived.size)[i].Holds x
  have hget:(stageRows p p.derived.size)[i]=getRow (stageRows p p.derived.size) i:=by
    simp [getRow,stageRows,his]
  rw [hget]
  by_cases hprim:i<p.primitive.size
  · rw [getRow_stage_primitive p p.derived.size i hprim]
    exact hp _ (Array.getElem_mem_toList hprim)
  · have hk:i-p.primitive.size<p.derived.size:=by omega
    rw [show i=p.primitive.size+(i-p.primitive.size) by omega,
      getRow_stage_derived p p.derived.size _ hk hk]
    exact hd ⟨_,hk⟩

/-- Every genuine natural owner-count partition reaches a rational
contradiction leaf. Continuous values are never enumerated or rounded. -/
theorem excludes {p : Program} {firstUse slots : Array Nat} {total : Nat}
    {leaves : Array Leaf} (hcheck:check p firstUse slots total leaves=true)
    (x : Fin p.box.lower.size→ℝ) (hx:p.box.Contains x)
    (hsem:StageSemantics p firstUse x)
    (z : List Nat) (hz:z.length=slots.size) (hsum:z.sum=total)
    (hvalue:∀i:Fin slots.size,∀hi:slots[i]<p.box.lower.size,
      x ⟨slots[i],hi⟩=(z.getD i.val 0:ℝ)) : False := by
  obtain ⟨hslots,hstage,hleaves,hcover⟩:=check_parts hcheck
  obtain ⟨leaf,hmem,hcontains⟩:=checkCover_sound hcover z hz hsum
  obtain ⟨hshape,hlinear⟩:=Bool.and_eq_true_iff.mp (hleaves leaf hmem)
  obtain ⟨_,hempty,hnegative⟩:=of_decide_eq_true hshape
  have hrows:∀row∈(leafRows p slots leaf).toList,row.Holds x:=by
    intro row hr
    simp only [leafRows,Array.toList_append,List.mem_append] at hr
    rcases hr with hr | hr
    · exact allRows_sound p firstUse hstage x hx hsem row hr
    · exact domainRows_sound hslots x z hz hcontains
        (fun i=>hvalue i (hslots i)) row hr
  have hu:=combination_sound p.box (leafRows p slots leaf) leaf.closing
    hlinear x hx hrows
  have hzero:∀k,coefficient #[] k=0:=by
    intro k
    unfold coefficient
    rw [Finset.sum_eq_zero]
    intro j _
    exact absurd j.isLt (by simp)
  have hz':eval p.box.lower.size leaf.closing.objective x=0:=by
    simp [hempty,eval,hzero]
  have hn:(leaf.closing.claimed:ℝ)<0:=by exact_mod_cast hnegative
  linarith

end
end DiskCovering.N25.Lower.Exact.LinearCertificate.IntegerPartition
