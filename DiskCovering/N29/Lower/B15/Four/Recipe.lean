module

public import DiskCovering.N29.Lower.B15.Four.Filled
meta import DiskCovering.N29.Lower.B15.Four.Filled

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical BigOperators Fin.NatCast
noncomputable section

structure Recipe where
  k : Fin 4
  offset : Corner k
  counts : Corner k→ℕ
  ears : Finset ℕ

def Recipe.width (R : Recipe):=∑ i,R.counts i
def Recipe.before (R : Recipe) (m : ℕ):=∑ t∈Finset.range m,if h : t<(sourceWalk.get R.k).length then R.counts ⟨t,h⟩ else 0
def Recipe.sh (R : Recipe) (t : ℕ) : Fin 10:=(attachIndex R.ears t:Fin 10)
def Recipe.fill (R : Recipe) {α : Type*} [DecidableEq α] (shell : Fin 10→α) (deep : Fin 4→α) : Finset (Finset α) :=
  R.ears.image (fun t=>{shell (R.sh t),shell (R.sh t+1),shell (R.sh t+2)}) ∪
  Finset.univ.biUnion (fun h : Corner R.k=>(Finset.range (R.counts h)).image (fun t=>
    let q:=R.before h.val+t
    {shell (R.sh q),shell (R.sh (q+1)),deep (atCorner R.k (spin R.k R.offset h))})) ∪
  Finset.univ.image (fun h : Corner R.k=>insert (shell (R.sh (R.before (h.val+1)))) ((walkEdge R.k (spin R.k R.offset h)).image deep)) ∪
  (sourceTriangles.get R.k).image (fun f=>f.image deep)

def Recipe.Valid (R : Recipe):=5≤R.width ∧ R.width≤10 ∧ R.width+R.ears.card=10 ∧ ∀ t∈R.ears,t<R.width

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} {N : Network D Q v} {T : Routed N}
def recipe (C : Cut T) : Recipe:=⟨N.k,C.offset,fun h=>fanSize C h.val,marks (starts D Q v) C.start⟩

theorem raw_before (C : Cut T) {m : ℕ} (h : m≤(sourceWalk.get N.k).length) : (recipe C).before m=keptBelow C m:=by
  induction m with
  | zero=>simp [Recipe.before,(cut_ends C).1]
  | succ m ih=>
    have lt : m<(sourceWalk.get N.k).length:=by omega
    change (∑ t∈Finset.range (m+1),if _h : t<(sourceWalk.get N.k).length then fanSize C t else 0)=_
    rw [Finset.sum_range_succ,dite_eq_left lt,cut_sum]
    exact congrArg (fun a=>a+fanSize C m) (ih (by omega))

def Recipe.Shifted (R : Recipe) {α : Type*} [DecidableEq α] (shell : Fin 10→α) (deep : Fin 4→α)
    (s : Fin 10) := R.fill (fun i=>shell (s+i)) deep

theorem physical_recipe (C : Cut T) : (recipe C).Valid ∧
    (recipe C).Shifted v (N.w ∘ rename C.perm) C.start=central D Q := by
  let B:=starts D Q v
  let W:=(active B C.start).card
  have width : (recipe C).width=W:=compose C
  have mark:=reattach B C.start N.disjointTips C.start_live
  have sep:=(finite_pairs B N.disjointTips).1
  have lim : B.card≤5:=(by native_decide : ∀ A : Finset (Fin 10),
    (∀ i∈A,B18.K9.Classification.Eighteen.Chord.slot i 1∉A) → A.card≤5) B N.disjointTips
  refine ⟨?_,?_⟩
  · change 5≤(recipe C).width ∧ _;rw [width]
    have total : W+B.card=10:=mark.1
    have ec : (recipe C).ears.card=B.card:=mark.2.1
    exact ⟨by omega,by omega,by omega,mark.2.2.1⟩
  · rw [←all_faces C]
    have dss (i : Corner N.k) : (recipe C).before i.val=keptBelow C i.val:=raw_before C i.isLt.le
    have sdd (i : Corner N.k) : (recipe C).before (i.val+1)=keptBelow C (i.val+1):=raw_before C i.isLt
    simp only [recipe] at dss sdd
    unfold Recipe.Shifted Recipe.fill sourceSSS sourceDSS sourceSDD sourceDDD
    simp only [dss,sdd,Recipe.sh,recipe,atRank,phase,sideEdge,Function.comp_apply,Finset.image_image,add_assoc]
    with_unfolding_all rfl

def OriginalRecipe {m : ℕ} (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop :=
  ∀ sz : m=10,let u:=fun i : Fin 10=>v (finCongr sz.symm i)
    ∃ (R : Recipe) (s : Fin 10) (w : Fin 4 ↪ Fin n),R.Valid ∧ Finset.univ.image w=deepSet D Q ∧
      R.Shifted u w s=central D Q

theorem original_recipe {v : Fin m→Fin n} (h : Original D Q v) : OriginalRecipe D Q v := by
  intro size
  obtain ⟨N,⟨T⟩⟩:=h size
  obtain ⟨C⟩:=cut T
  let w : Fin 4 ↪ Fin n:=⟨N.w ∘ rename C.perm,N.w.injective.comp (perm_injective _)⟩
  have ws : Finset.univ.image w=deepSet D Q:=by
    change Finset.univ.image (N.w ∘ rename C.perm)=_
    rw [←Finset.image_image,perm_image,N.sites]
  have result:=physical_recipe C
  exact ⟨recipe C,C.start,w,result.1,ws,result.2⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
