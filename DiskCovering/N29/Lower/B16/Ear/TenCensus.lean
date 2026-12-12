module

public import DiskCovering.N29.Lower.B16.Ear.TenConnected
meta import DiskCovering.N29.Lower.B16.Ear.TenConnected

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}
abbrev Kind := Finset (Fin 3) × Fin 3
def kind (H : Observed D Q hb P i R) (f : Finset (Fin n)) : Kind :=
  (incid H f,⟨min (slots P f).card 2,by omega⟩)
def count (H : Observed D Q hb P i R) (u : Kind) :=
  ((onBlock D.labels.1 Q).filter (fun f=>kind H f=u)).card

theorem grouped (H : Observed D Q hb P i R) (pay : Kind→ℕ) :
    (∑ u,count H u*pay u)=∑ f∈onBlock D.labels.1 Q,pay (kind H f) := by
  let C:=onBlock D.labels.1 Q
  have group : (∑ u : Kind,∑ f∈C.filter (fun f=>kind H f=u),pay (kind H f))=∑ f∈C,pay (kind H f) :=
    Finset.sum_fiberwise_of_maps_to (fun f (_ : f∈C)=>Finset.mem_univ (kind H f)) _
  rw [←group];apply Finset.sum_congr rfl;intro u _
  have fixed : (∑ f∈C.filter (fun f=>kind H f=u),pay (kind H f))=∑ _f∈C.filter (fun f=>kind H f=u),pay u := by
    apply Finset.sum_congr rfl;intro f ff;rw [(Finset.mem_filter.mp ff).2]
  rw [fixed,Finset.sum_const,nsmul_eq_mul];rfl

def Total (c : Kind→ℕ) (ok : Kind→Prop) [DecidablePred ok] := ∑ u,c u*(if ok u then 1 else 0)

theorem marked (H : Observed D Q hb P i R) (ok : Kind→Prop) [DecidablePred ok] :
    Total (count H) ok=((onBlock D.labels.1 Q).filter (fun f=>ok (kind H f))).card := by
  rw [Total,grouped,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp

structure Original (H : Observed D Q hb P i R) : Prop where
  faces : (∑ u,count H u)=14
  shellSides : (∑ u,count H u*u.2.val)=10
  degrees : ∀ j,Total (count H) (fun u=>j∈u.1)=(neighbors D.labels.1 (H.site j)).card
  deepPairs : ∀ j k,j≠k → Total (count H) (fun u=>j∈u.1 ∧ k∈u.1)=
    if H.site k∈neighbors D.labels.1 (H.site j) then 2 else 0
  deepTriple : Total (count H) (fun u=>u.1=Finset.univ)=
    if H.site 1∈neighbors D.labels.1 (H.site 0) ∧ H.site 2∈neighbors D.labels.1 (H.site 1) ∧
        H.site 0∈neighbors D.labels.1 (H.site 2) then 1 else 0
  role : ∀ u,0<count H u → u.1.Nonempty → u.2.val≤1 ∧ (0<u.2.val → u.1.card=1)

theorem original (ten : P.size=10) (H : Observed D Q hb P i R) : Original H := by
  let C:=onBlock D.labels.1 Q
  have frame : Frame P.size:=by rw [ten];unfold Frame Function.Injective;native_decide
  have arity (f) (ff:f∈C) : (kind H f).2.val=(slots P f).card:=min_eq_left
    (slots_le_two P (Finset.mem_filter.mp ff).1 frame)
  have inc (f) (j:Fin 3) : j∈(kind H f).1 ↔ H.site j∈f:=by simp [kind,incid]
  let g:Finset (Fin n):={H.site 0,H.site 1,H.site 2}
  have tr (f) (ff:f∈C) : (kind H f).1=Finset.univ ↔ f=g := by
    constructor
    · intro eq
      have each (j : Fin 3) : H.site j∈f:=(inc f j).mp (eq.symm ▸ Finset.mem_univ _)
      exact (pos_three (Finset.mem_filter.mp ff).1 (each 0) (each 1) (each 2) (H.injective.ne (by decide))
        (H.injective.ne (by decide)) (H.injective.ne (by decide))).symm
    · rintro rfl;apply Finset.eq_univ_of_forall;intro j;apply (inc _ j).mpr;fin_cases j <;> simp [g]
  constructor
  · simpa only [mul_one,Finset.sum_const,nsmul_eq_mul] using (grouped H (fun _=>1)).trans
      (show (∑ _f∈C,(1:ℕ))=14 by simp [C,H.core])
  · rw [grouped];calc
      _ = ∑ f∈C,(slots P f).card:=Finset.sum_congr rfl arity
      _ = 10:=(Sole.Classification.SixteenSole.RimCounts.total_arity P).trans ten
  · intro j;rw [marked]
    have eq : C.filter (fun f=>j∈(kind H f).1)=C.filter (fun f=>H.site j∈f):=by ext f;simp only [Finset.mem_filter,inc]
    rw [eq];exact (H.stars j).1
  · intro j k neq;rw [marked]
    have eq : C.filter (fun f=>j∈(kind H f).1 ∧ k∈(kind H f).1)=DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces C (H.site j) (H.site k):=by
      ext f;simp only [DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces,Finset.mem_filter,inc]
    rw [eq];exact H.pairs j k neq
  · rw [marked]
    have eq : C.filter (fun f=>(kind H f).1=Finset.univ)=C.filter (fun f=>f=g):=by
      ext f;simp only [Finset.mem_filter];exact and_congr_right (tr f)
    rw [eq];by_cases hit : g∈C
    · have h:=H.triangle.mp hit
      have one : C.filter (fun f=>f=g)={g}:=by ext f;simp only [Finset.mem_filter,Finset.mem_singleton];grind
      rw [ite_eq_left h,one,Finset.card_singleton]
    · have h:=fun z=>hit (H.triangle.mpr z)
      have none : C.filter (fun f=>f=g)=∅:=by ext f;simp only [Finset.mem_filter,Finset.notMem_empty,iff_false];grind
      rw [ite_eq_right h,none,Finset.card_empty]
  · intro u positive nonempty
    obtain ⟨f,ff⟩:=Finset.card_pos.mp positive
    obtain ⟨fc,kindEq⟩:=Finset.mem_filter.mp ff
    obtain ⟨j,hj⟩:=nonempty
    have hj' : j∈incid H f := by
      change j∈(kind H f).1
      rw [kindEq]
      exact hj
    obtain ⟨one,alone⟩:=deep_slot H frame f fc hj'
    have cs := arity f fc;rw [kindEq] at cs
    refine ⟨cs.symm ▸ one,?_⟩;intro sp
    obtain ⟨s,sm⟩:=Finset.card_pos.mp (cs ▸ sp)
    have eq : u.1={j}:=(congrArg Prod.fst kindEq).symm.trans (alone s sm)
    rw [eq,Finset.card_singleton]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
