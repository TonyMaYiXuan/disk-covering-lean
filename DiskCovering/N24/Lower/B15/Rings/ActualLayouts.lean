module

public import DiskCovering.N24.Lower.B15.Rings.Admissible
public import DiskCovering.N24.Lower.B15.Rings.LayoutPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.ActualLayouts
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Circle DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Rings.ActualClock
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (a : Action)

theorem digits (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) (i : Fin 8) :
    let p:=DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a
    tDigit p i.val=len D C H a i ∧ earDigit p i.val=DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a i := by
  have facts:=DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm
  apply DiskCovering.N24.Lower.B15.Rings.Wedges.decode
  · intro j
    have byFan:=facts.byFan (DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a j)
    have small:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a j)
    change DiskCovering.N24.Lower.B15.OuterSizes.steps D C (DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a j)<5
    omega
  · intro j
    have le:=Finset.single_le_sum (s:=Finset.univ) (f:=DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H)
      (fun k _=>Nat.zero_le _) (Finset.mem_univ (DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a j))
    rw [facts.total] at le
    have small:=facts.count
    change DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H (DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a j)<3;omega

theorem guard_count (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) :
    DiskCovering.N24.Lower.B15.Rings.Layout.guardCount (DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a)=(B14.SupportCircle.used D C.rim).card := by
  rw [DiskCovering.N24.Lower.B15.Rings.Admissible.active_count D C H a hr hb]
  simp only [DiskCovering.N24.Lower.B15.Rings.Layout.guardCount,DiskCovering.N24.Lower.B15.Rings.Layout.packSteps,List.filter_map,List.length_map]
  apply congrArg List.length;apply List.filter_congr;intro j _
  have dig:=digits D C H a hr hb hm j
  have le:=Finset.card_filter_le (Finset.univ : Finset (Fin (len D C H a j)))
    (fun k=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨order D C H a j,k⟩=2)
  simp only [Finset.card_univ,Fintype.card_fin] at le
  change DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a j≤len D C H a j at le
  simp only [Function.comp_apply,dig.1,dig.2,decide_eq_decide]
  omega

private def localEars (j : Fin 8) :=
  Finset.univ.filter (fun k : Fin (len D C H a j)=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H (physical D C H a j k)=2)

private theorem local_count (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) (i : Fin 8) :
    (localEars D C H a i).card=DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a i := by
  have facts:=DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm
  let n:=len D C H a i
  let d (k : Fin n):=DiskCovering.N24.Lower.B15.OuterPrices.span D C H (physical D C H a i k)
  have each (k : Fin n) : d k=1+if d k=2 then 1 else 0 := by
    have lo := (DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb (physical D C H a i k)).1
    have hi := facts.short (physical D C H a i k)
    change 1≤d k at lo;change d k≤2 at hi;split_ifs <;> omega
  have sum:=DiskCovering.N24.Lower.B15.Rings.Admissible.row_width D C H hb a hr i
  change (List.ofFn d).sum=_ at sum
  rw [Fin.sum_ofFn] at sum
  conv_lhs at sum => enter [2,k];rw [each k]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.mul_one,Finset.sum_boole] at sum
  have count:=facts.byFan (order D C H a i)
  change n+(localEars D C H a i).card=_ at sum
  change n+DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a i=_ at count
  omega

private theorem empty_placement (p : ℕ)
    (empty : (List.finRange 8).filter (fun j => 0 < earDigit p j.val) = []) :
    (0 : ℕ) ∈ DiskCovering.N24.Lower.B15.Rings.Layout.placements p := by
  unfold DiskCovering.N24.Lower.B15.Rings.Layout.placements
  dsimp only
  rw [empty]
  exact List.mem_cons_self ..

private theorem single_placement (p : ℕ) (host : Fin 8) (k : ℕ)
    (only : (List.finRange 8).filter (fun j => 0 < earDigit p j.val) = [host])
    (bound : k < tDigit p host.val) : 1 + 4 * host.val + k ∈ DiskCovering.N24.Lower.B15.Rings.Layout.placements p := by
  unfold DiskCovering.N24.Lower.B15.Rings.Layout.placements
  dsimp only
  rw [only]
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr bound, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Read the actual SOO positions of the sole possible remaining ear in the
charged frame. The face order within a reflected shell fan has already been
reversed by ActualClock.physical. -/
theorem placement (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24)
    (few : (∑ j : Fin 8,earDigit (DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a) j.val)≤1) :
    let p:=DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a
    ∃ ear∈DiskCovering.N24.Lower.B15.Rings.Layout.placements p,DiskCovering.N24.Lower.B15.Rings.Layout.strip p ear=row D C H a := by
  let p:=DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a
  let n:=len D C H a
  let f (j : Fin 8) (k : Fin (n j)):=DiskCovering.N24.Lower.B15.OuterPrices.span D C H (physical D C H a j k)
  let E:=localEars D C H a
  let all:=(Finset.univ : Finset (Fin 8)).sigma E
  let active:=(List.finRange 8).filter (fun j=>0<earDigit p j.val)
  have facts:=DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm
  have atJ:=digits D C H a hr hb hm
  have ct (j : Fin 8) : (E j).card=earDigit p j.val :=
    (local_count D C H a hr hb hm j).trans (atJ j).2.symm
  have card : all.card≤1 := by
    change ((Finset.univ : Finset (Fin 8)).sigma E).card≤1
    rw [Finset.card_sigma];simpa only [ct] using few
  have slot (j : Fin 8) (k : Fin (n j)) : (⟨j,k⟩ : (s : Fin 8) × Fin (n s))∈all ↔ f j k=2 := by
    simp only [all,E,localEars,f,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]
  have bind (ear : ℕ) (isTwo : ∀ j,∀ k : Fin (n j),f j k=2 ↔ ear=1+4*j.val+k.val) :
      DiskCovering.N24.Lower.B15.Rings.Layout.strip p ear=row D C H a := by
    funext j
    apply List.ext_getElem
    · simpa only [DiskCovering.N24.Lower.B15.Rings.Layout.strip,row,List.length_map,List.length_range,List.length_ofFn] using (atJ j).1
    · intro k x y
      let u : Fin (n j):=⟨k,by simpa only [row,List.length_ofFn] using y⟩
      simp only [DiskCovering.N24.Lower.B15.Rings.Layout.strip,List.getElem_map,List.getElem_range,row,List.getElem_ofFn]
      change (if ear=1+4*j.val+k then 2 else 1)=f j u
      have m:=isTwo j u
      have low:=(DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb (physical D C H a j u)).1
      have high:=facts.short (physical D C H a j u)
      change 1≤f j u at low;change f j u≤2 at high
      split_ifs with hit
      · exact (m.mpr hit).symm
      · have ne:=mt m.mp hit;omega
  by_cases empty : all=∅
  · have nod (j : Fin 8) : earDigit p j.val=0 := by
      rw [←ct,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k h
      have hit : (⟨j,k⟩ : (s : Fin 8) × Fin (n s))∈all:=Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩
      rw [empty] at hit;simp at hit
    have nil : active=[] := List.filter_eq_nil_iff.mpr (fun j _=>by simp [nod j])
    refine ⟨0, empty_placement p nil, bind 0 ?_⟩
    intro j k
    have m:=slot j k
    rw [empty] at m
    simp only [Finset.notMem_empty,false_iff] at m
    exact ⟨fun two=>False.elim (m two),by omega⟩
  · have singleton:=Finset.card_eq_one.mp (show all.card=1 by have z:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty);omega)
    obtain ⟨⟨host,u⟩,single⟩:=singleton
    let ear:=1+4*host.val+u.val
    have same (j : Fin 8) (k : Fin (n j)) : f j k=2 ↔ j=host ∧ k.val=u.val := by
      rw [←slot,single,Finset.mem_singleton]
      constructor
      · intro e;cases e;exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,e⟩;rw [Fin.ext e]
    have inHost : ∀ j : Fin 8,0<earDigit p j.val ↔ j=host := by
      intro j;rw [←ct,Finset.card_pos];constructor
      · rintro ⟨k,h⟩;exact ((same j k).mp (Finset.mem_filter.mp h).2).1
      · rintro rfl;exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same _ _).mpr ⟨rfl,rfl⟩⟩⟩
    have only : active=[host] := by
      have filter : active=(List.finRange 8).filter (fun j=>decide (j=host)) :=
        List.filter_congr (fun j _=>by simp only [decide_eq_decide];exact inHost j)
      rw [filter];fin_cases host <;> decide +kernel
    have member : ear ∈ DiskCovering.N24.Lower.B15.Rings.Layout.placements p :=
      single_placement p host u.val only (by rw [(atJ host).1]; exact u.isLt)
    refine ⟨ear,member,bind ear ?_⟩
    intro j k
    rw [same]
    have small (v : Fin 8) : n v≤4 := by
      have q:=facts.byFan (order D C H a v)
      have lim:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (order D C H a v)
      change DiskCovering.N24.Lower.B15.OuterSizes.steps D C (order D C H a v)≤4;omega
    have K : k.val < 4 := k.isLt.trans_le (small j)
    have U : u.val < 4 := (show u.val < n host from u.isLt).trans_le (small host)
    change (j=host ∧ k.val=u.val) ↔ 1+4*host.val+u.val=1+4*j.val+k.val
    constructor
    · rintro ⟨h, eq⟩
      exact congrArg₂ (fun i v : ℕ => 1 + 4 * i + v) (congrArg Fin.val h.symm) eq.symm
    · intro matchId;exact ⟨Fin.ext (by omega),by omega⟩

end
end DiskCovering.N24.Lower.B15.Rings.ActualLayouts
