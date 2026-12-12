module

public import DiskCovering.N29.Lower.B15.Four.ToursReal
meta import DiskCovering.N29.Lower.B15.Four.ToursReal

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin m→Fin n}
def Original {m : ℕ} (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop :=
  ∀ size : m=10,let u:=fun i : Fin 10=>v (finCongr size.symm i)
    ∃ N : Network D Q u,Nonempty (Routed N)

theorem original (paths : OriginalPaths D Q v) : Original D Q v := by
  intro size
  obtain ⟨N,traces⟩:=paths size
  exact ⟨N,route N traces⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} {N : Network D Q v}

def read (T : Routed N) (s : Fin 10) (n : ℕ):=chain (fun i=>T.word (s+i)) n
def cursor (T : Routed N) (s : Fin 10) (n : ℕ):=(read T s n).length
def side (N : Network D Q v) (j : Fin 10):=N.back (ownerIndex (starts D Q v) j)
def phase (k : Fin 4) (p : Fin 24) (a i : Corner k):=rename p (atCorner k (spin k a i))
def sideEdge (k : Fin 4) (p : Fin 24) (a i : Corner k):=(walkEdge k (spin k a i)).image (rename p)

theorem ends (T : Routed N) (s : Fin 10) (n : ℕ) :
    travel (side N s) (read T s n)=some (side N (s+(n:Fin 10))) := by
  have run:=endAt (fun i=>T.word (s+i)) (fun i=>side N (s+i)) (fun i=>by
    simpa only [side,←add_sub_assoc] using T.path (s+i)) n
  simpa [read,add_zero] using run

theorem oriented (T : Routed N) (s : Fin 10) :
    ∃ p : Fin 24,∃ a : Corner N.k,preserves N.k p ∧ side N s=rename p (atCorner N.k a) ∧
      read T s 10=canonical N.k p a := by
  have close := ends T s 10
  rw [show ((10:ℕ):Fin 10)=0 by decide,add_zero] at close
  apply winding N.k _ _ close
  intro e
  have each : (read T s 10).count e=(chain T.word 10).count e:=by
    rw [read,tally,tally];exact Equiv.sum_comp (Equiv.addLeft s) (fun i=>(T.word i).count e)
  rw [each,tally];simp only [T.count,Finset.sum_boole]
  by_cases m : e∈sourceSides.get N.k
  · have q : Finset.univ.filter (fun j=>e∈N.fanSides j)=shellChoices (central D Q) v N.w e:=by
      ext j;simp only [shellChoices,Finset.mem_filter,Finset.mem_univ,true_and];exact (N.getSDD m).symm
    rw [q];exact outer_fiber rfl rfl N.shell_labels N.vi N.sites N.DD N.DDD N.incidence m
  · have none (j : Fin 10) : e∉N.fanSides j:=fun h=>m (Finset.mem_filter.mp h).1
    have no : crossings N.k e=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun i im=>m ((Finset.mem_filter.mp im).2 ▸ walk_sides N.k i))
    simp [none,no]

theorem prefixes : ∀ (k : Fin 4) (p : Fin 24) (s : Corner k) (i : Corner k),
    travel (rename p (atCorner k s)) ((canonical k p s).take i.val)=some (phase k p s i) ∧
      (canonical k p s)[i.val]?=some (sideEdge k p s i) := by native_decide

theorem cursor_succ (T : Routed N) (s : Fin 10) (t : ℕ) :
    cursor T s (t+1)=cursor T s t+(T.word (s+(t:Fin 10)+1)).length:=by simp [cursor,read,chain,add_assoc]
theorem cursor_mono (T : Routed N) (s : Fin 10) : Monotone (cursor T s):=
  monotone_nat_of_le_succ (fun t=>by rw [cursor_succ];omega)

theorem extend (T : Routed N) (s : Fin 10) (i n : ℕ) :
    ∃ tail,read T s (i+n)=read T s i++tail:=by
  induction n with
  | zero=>exact ⟨[],by simp⟩
  | succ n ih=>
    obtain ⟨post,eq⟩:=ih
    exact ⟨post++T.word (s+((i+n:Nat):Fin 10)+1),by
      rw [Nat.add_succ,show read T s (i+n+1)=read T s (i+n)++T.word (s+((i+n:Nat):Fin 10)+1) by simp [read,chain,add_assoc],eq,List.append_assoc]⟩

def before (V : ℕ→ℕ) (j : ℕ) := (Finset.univ.filter (fun i : Fin 10=>V i.val<j)).card

theorem ordinal (V : ℕ→ℕ) (mono : Monotone V) (j : ℕ) (i : Fin 10) : i.val<before V j ↔ V i.val<j := by
  let A:=Finset.univ.filter (fun t : Fin 10=>V t.val<j)
  by_cases yes : V i.val<j
  · have sub : Finset.univ.filter (fun t : Fin 10=>t.val≤ i.val)⊆A:=by
      intro t hm;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mono (Finset.mem_filter.mp hm).2).trans_lt yes⟩
    have h:=Finset.card_le_card sub
    rw [(by decide : ∀ i : Fin 10,(Finset.univ.filter (fun t : Fin 10=>t.val≤ i.val)).card=i.val+1) i] at h
    exact ⟨fun _=>yes,fun _=>h⟩
  · have sub : A⊆Finset.univ.filter (fun t : Fin 10=>t.val< i.val):=by
      intro t hm;refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! rev;exact yes ((mono rev).trans_lt (Finset.mem_filter.mp hm).2)
    have h:=Finset.card_le_card sub
    rw [(by decide : ∀ i : Fin 10,(Finset.univ.filter (fun t : Fin 10=>t.val< i.val)).card=i.val) i] at h
    exact ⟨fun wrong=>(not_lt_of_ge h wrong).elim,fun wrong=>(yes wrong).elim⟩

theorem cut_at (T : Routed N) (s : Fin 10) (total : cursor T s 10=(sourceWalk.get N.k).length) (j : Corner N.k) :
    ∃ (i : Fin 10) (t : ℕ),before (cursor T s) (j.val+1)=i.val+1 ∧
      cursor T s i.val+t=j.val ∧ t<(T.word (s+i+1)).length := by
  let V:=cursor T s
  let c:=before V (j.val+1)
  have pos : 0<c:=Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [V,cursor,read,chain]⟩⟩
  have hi : c≤10:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let i : Fin 10:=⟨c-1,by omega⟩
  have idx : i.val+1=c:=by dsimp [i];omega
  have left : V i.val<j.val+1:=(ordinal V (cursor_mono T s) _ i).mp (by change i.val<c;omega)
  have right : j.val<V (i.val+1):=by
    by_cases last : c=10
    · rw [idx,last];change j.val<cursor T s 10;rw [total];exact j.isLt
    · let y : Fin 10:=⟨c,by omega⟩
      have low : ¬V y.val<j.val+1:=by rw [←ordinal V (cursor_mono T s)];exact not_lt.mpr le_rfl
      rw [idx];change j.val<V y.val;omega
  refine ⟨i,j.val-V i.val,idx.symm,?_,?_⟩
  · change V i.val+(j.val-V i.val)=j.val
    omega
  · change j.val<cursor T s (i.val+1) at right
    rw [cursor_succ] at right
    have fin : (i.val:Fin 10)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [fin] at right
    change j.val-cursor T s i.val<_
    change cursor T s i.val<j.val+1 at left
    omega

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
