module

public import DiskCovering.N29.Lower.Classification.FullOwnerAnnulus
public import DiskCovering.N29.Lower.Classification.OriginalSmallStar

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin k→Fin n}

/-- Count every nonowner incidence on the actual 3/2/1 nonowner faces of the full annulus. -/
theorem nonowner_degree_sum (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hk : P.size=k) (full : Q=Finset.univ \ positiveOwners d) (R : Full D Q v o) :
    (∑ z∈Q,(neighbors D.labels.1 z).card)=3*(onBlock D.labels.1 Q).card+2*k+(positiveOwners d).card := by
  let F:=onBlock D.labels.1 Q;let S:=Finset.univ.image (shellSide v o);let O:=Finset.univ.image (side D R.third)
  let w:=fun f:Finset (Fin n)=>(f.filter (·∈Q)).card
  have owner (i) : D.owner i∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ i)
  have iffQ (i : Fin n) : i∈Q ↔ i∉positiveOwners d:=by simp [full]
  have vo (j) : v j∈Q:=(Finset.mem_filter.mp (R.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))).1
  have so (j) : o j∉Q:=fun h=>(iffQ _).mp h (R.labels.2.2.1 j)
  have ow (i) : D.owner i∉Q:=fun h=>(iffQ _).mp h (owner i)
  have inn (i) : R.third i∈Q:=by obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (R.onShell i);exact eq ▸ vo j
  have edge (j) : v j≠v (finRotate k j):=R.labels.1.ne ((Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have:=P.size_ge;omega) j).symm)
  have wf (f) (mf:f∈F) : w f=3:=by
    have eq : f.filter (·∈Q)=f:=Finset.filter_true_of_mem (fun z h=>(Finset.mem_filter.mp mf).2 h)
    exact (congrArg Finset.card eq).trans (D.incidences.faces f (Finset.mem_filter.mp mf).1).1
  have ws (i) : w (shellSide v o i)=2 := by
    have pure : ({v i, v (finRotate k i), o i} : Finset (Fin n)).filter (· ∈ Q) =
        {v i, v (finRotate k i)} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (so i hz).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, vo i⟩
        · exact ⟨Or.inr (Or.inl rfl), vo _⟩
    change (({v i, v (finRotate k i), o i} : Finset (Fin n)).filter (· ∈ Q)).card = 2
    rw [pure]
    exact Finset.card_pair_eq_two_iff.mpr (edge i)
  have wo (i) : w (side D R.third i)=1:=by simp [w,side,Finset.filter_insert,Finset.filter_singleton,inn,ow]
  have fs : Disjoint F S:=by
    apply Finset.disjoint_left.mpr;rintro f mf ms;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ms
    exact so i ((Finset.mem_filter.mp mf).2 (by simp [shellSide]))
  have fo : Disjoint F O:=by
    apply Finset.disjoint_left.mpr;rintro f mf mo;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mo
    exact ow i ((Finset.mem_filter.mp mf).2 (by simp [side]))
  have all : D.labels.1=(F∪S)∪O:=R.fill
  have a : (∑ f∈F,w f)=3*F.card:=by rw [Finset.sum_congr rfl wf];simp [mul_comm]
  have b : (∑ f∈S,w f)=2*k:=by
    rw [show S=Finset.univ.image (shellSide v o) from rfl,Finset.sum_image (fun _ _ _ _ eq=>R.distinctShell eq)]
    simp [ws,mul_comm]
  have c : (∑ f∈O,w f)=(positiveOwners d).card:=by
    rw [show O=Finset.univ.image (side D R.third) from rfl,Finset.sum_image (fun _ _ _ _ eq=>R.distinctRim eq)]
    simp [wo,Index]
  calc
    _=∑ z∈Q,(D.labels.1.filter (fun f=>z∈f)).card:=Finset.sum_congr rfl (fun z mz=>(original_degree D ((iffQ z).mp mz)).2.symm)
    _=∑ f∈D.labels.1,(Q.filter (fun z=>z∈f)).card:=by simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _=∑ f∈D.labels.1,w f:=Finset.sum_congr rfl (fun f _ => congrArg Finset.card (by ext z;simp [and_comm] : Q.filter (fun z=>z∈f)=f.filter (·∈Q)))
    _=3*F.card+2*k+(positiveOwners d).card:=by rw [all,Finset.sum_union (Finset.disjoint_union_left.mpr ⟨fo,R.apart.symm⟩),Finset.sum_union fs,a,b,c]

def WholeTax (D : PhysicalDiagram d mark r) :=
  (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)≤(40*(faceCap:ℝ)-27/100)*r^2

def LowStar (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  (∃ z∈Q,(neighbors D.labels.1 z).card∈Finset.Icc 4 5) ∧ WholeTax D

theorem paid_low (M : CappedMinimum 29 n r d) (hn : n=29) (hb : (positiveOwners d).card=16)
    (full : Q=Finset.univ \ positiveOwners d) {z : Fin n} (q:z∈Q) (low:(neighbors D.labels.1 z).card≤5) : LowStar D Q := by
  have out:=(Finset.mem_sdiff.mp (full ▸ q)).2
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have tax:=DiskCovering.N29.Lower.Classification.SmallStar.contained M T pos z out low D.labels.1 (Finset.Subset.refl _) (Finset.filter_subset _ _)
  have f40 : D.labels.1.card=40:=by have h:=D.incidences.face_count;omega
  rw [raw_stokes,f40] at tax
  exact ⟨⟨z,q,Finset.mem_Icc.mpr ⟨(original_degree D out).1,low⟩⟩,tax⟩

theorem split (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hk : P.size=k) (q13:Q.card=13) (hb : (positiveOwners d).card=16)
    (hn:n=29) (M:CappedMinimum 29 n r d) (full:Q=Finset.univ \ positiveOwners d) (R:Full D Q v o) :
    ((∑ z∈Q,(neighbors D.labels.1 z).card)+k=88) ∧
    (10≤k → LowStar D Q ∨ k=10 ∧ ∀ z∈Q,(neighbors D.labels.1 z).card=6) := by
  have h:=nonowner_degree_sum P hk full R
  have c:=P.face_count
  have total : (∑ z∈Q,(neighbors D.labels.1 z).card)+k=88:=by omega
  refine ⟨total,?_⟩;intro lo
  by_cases small : ∃ z∈Q,(neighbors D.labels.1 z).card≤5
  · obtain ⟨z,zq,low⟩:=small;exact Or.inl (paid_low M hn hb full zq low)
  have six (z) (zq:z∈Q) : 6≤(neighbors D.labels.1 z).card:=by by_contra! bad;exact small ⟨z,zq,by omega⟩
  have lower:=Finset.sum_le_sum (s:=Q) six
  simp only [Finset.sum_const,nsmul_eq_mul,q13] at lower
  refine Or.inr ⟨by omega,?_⟩
  intro z zq;by_contra ne
  have strict:=Finset.sum_lt_sum six ⟨z,zq,lt_of_le_of_ne (six z zq) (Ne.symm ne)⟩
  simp only [Finset.sum_const,nsmul_eq_mul,q13] at strict
  omega
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
