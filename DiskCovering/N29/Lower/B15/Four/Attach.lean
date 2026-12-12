module

public import DiskCovering.N29.Lower.B15.Four.WalkCuts
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling
meta import DiskCovering.N29.Lower.B15.Four.WalkCuts
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Fin.NatCast

def active (B : Finset (Fin 10)) (s : Fin 10) := Finset.univ.filter (fun j : Fin 10=>s+j∈live B)
def marks (B : Finset (Fin 10)) (s : Fin 10) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin 10=>s+i∈B)).image (fun i=>Geometry.FiniteComplex.FiniteDirectedCycles.before (active B s) i.val)
def attachIndex (E : Finset ℕ) (p : ℕ) := p+(E.filter (fun i=>i<p)).card
def atRank (B : Finset (Fin 10)) (s : Fin 10) (p : ℕ) : Fin 10:=s+(attachIndex (marks B s) p:Fin 10)
def reduced (B : Finset (Fin 10)) (s : Fin 10) := Fin (active B s).card
instance (B : Finset (Fin 10)) (s : Fin 10) : Fintype (reduced B s) :=
  inferInstanceAs (Fintype (Fin (active B s).card))
def old (B : Finset (Fin 10)) (s : Fin 10) (j : reduced B s) := (active B s).orderEmbOfFin rfl j

/-- The physical mask is exactly the source's insertion of distinct tips into the reduced rim. The last endpoint wraps to the first live site. -/
theorem reattach : ∀ (B : Finset (Fin 10)) (s : Fin 10),(∀ i∈B,B18.K9.Classification.Eighteen.Chord.slot i 1∉B) → s∈live B →
    (active B s).card+B.card=10 ∧ (marks B s).card=B.card ∧ (∀ j∈marks B s,j<(active B s).card) ∧
    (marks B s).image (atRank B s)=B ∧
    (∀ j : reduced B s,atRank B s j.val=s+old B s j ∧
      atRank B s (j.val+1)=coreNext B (atRank B s j.val)) ∧
    (∀ j : Fin 11,slotAt s j.val∈live B →
      atRank B s (Geometry.FiniteComplex.FiniteDirectedCycles.before (active B s) j.val)=slotAt s j.val) ∧
    (∀ j : reduced B s,∀ t : Fin 11,j.val<Geometry.FiniteComplex.FiniteDirectedCycles.before (active B s) t.val ↔ (old B s j).val<t.val) := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} {N : Network D Q v} {T : Routed N}
open scoped Classical BigOperators
noncomputable section

def keptBelow (C : Cut T) (j : ℕ) := ((active (starts D Q v) C.start).filter (fun i=>cursor T C.start i.val<j)).card
def fanSize (C : Cut T) (j : ℕ) := ((active (starts D Q v) C.start).filter (fun i=>cursor T C.start i.val=j)).card

theorem cut_sum (C : Cut T) (j : ℕ) : keptBelow C (j+1)=keptBelow C j+fanSize C j := by
  let K:=active (starts D Q v) C.start
  let U:=K.filter (fun i=>cursor T C.start i.val<j)
  let V:=K.filter (fun i=>cursor T C.start i.val=j)
  have no : Disjoint U V:=Finset.disjoint_left.mpr (fun _ u v=>(Finset.mem_filter.mp u).2.ne (Finset.mem_filter.mp v).2)
  have eq : K.filter (fun i=>cursor T C.start i.val<j+1)=U∪V:=by
    ext i
    simp only [U,V,Finset.mem_filter,Finset.mem_union, ← and_or_left]
    exact and_congr_right (fun _ => by omega)
  change (K.filter _).card=U.card+V.card
  rw [eq,Finset.card_union_of_disjoint no]

theorem cut_ends (C : Cut T) : keptBelow C 0=0 ∧ keptBelow C (sourceWalk.get N.k).length=(active (starts D Q v) C.start).card:=by
  constructor
  · simp [keptBelow]
  · unfold keptBelow
    congr 1
    exact Finset.filter_true_of_mem (fun i _=>C.proper i)

theorem cut_ordinal (C : Cut T) (j : ℕ) :
    keptBelow C j=Geometry.FiniteComplex.FiniteDirectedCycles.before (active (starts D Q v) C.start) (before (cursor T C.start) j) := by
  unfold keptBelow Geometry.FiniteComplex.FiniteDirectedCycles.before
  congr 1
  ext i
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  exact (ordinal _ (cursor_mono T C.start) _ i).symm

theorem compose (C : Cut T) : (∑ j : Corner N.k,fanSize C j.val)=(active (starts D Q v) C.start).card:=by
  have telesc (m : ℕ) : (∑ i∈Finset.range m,fanSize C i)=keptBelow C m:=by
    induction m with
    | zero=>simp [(cut_ends C).1]
    | succ m ih=>rw [Finset.sum_range_succ,ih,cut_sum]
  rw [Fin.sum_univ_eq_sum_range,telesc,(cut_ends C).2]

theorem which (C : Cut T) (u : reduced (starts D Q v) C.start) (h : ℕ) :
    u.val<keptBelow C h ↔ cursor T C.start (old (starts D Q v) C.start u).val<h := by
  let B:=starts D Q v
  have hi : before (cursor T C.start) h≤10:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [cut_ordinal]
  exact ((reattach B C.start N.disjointTips C.start_live).2.2.2.2.2.2 u ⟨before (cursor T C.start) h,Nat.lt_succ_of_le hi⟩).trans
    (ordinal _ (cursor_mono T C.start) _ _)

theorem source_seam (C : Cut T) (j : Corner N.k) :
    atRank (starts D Q v) C.start (keptBelow C (j.val+1))=seam T C.start j := by
  let t:=before (cursor T C.start) (j.val+1)
  have hi : t≤10:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [cut_ordinal]
  exact (reattach _ C.start N.disjointTips C.start_live).2.2.2.2.2.1 (⟨t,by omega⟩ : Fin 11) (C.seams_live j)

theorem source_sector (C : Cut T) (j : Corner N.k) (u : reduced (starts D Q v) C.start)
    (lo : keptBelow C j.val≤u.val) (hi : u.val<keptBelow C (j.val+1)) :
    let B:=starts D Q v
    N.back (atRank B C.start u.val)=phase N.k C.perm C.offset j := by
  let B:=starts D Q v
  let i:=old B C.start u
  have pLo : ¬cursor T C.start i.val<j.val:=fun h=>(not_lt_of_ge lo) ((which C u j.val).mpr h)
  have pHi : cursor T C.start i.val<j.val+1:=(which C u _).mp hi
  have val : cursor T C.start i.val=j.val:=by omega
  have liveI : C.start+i∈live B:=(Finset.mem_filter.mp ((active B C.start).orderEmbOfFin_mem rfl u)).2
  have rank:=(reattach B C.start N.disjointTips C.start_live).2.2.2.2.1 u
  change N.back (atRank B C.start u.val)=_
  rw [rank.1]
  have bound:=C.supports i
  have slotEq : (⟨cursor T C.start i.val,C.proper i⟩ : Corner N.k)=j := Fin.ext val
  change N.back (if C.start+i∈live B then C.start+i else C.start+i-1)=_ at bound
  rw [ite_eq_left liveI,slotEq] at bound
  exact bound

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
