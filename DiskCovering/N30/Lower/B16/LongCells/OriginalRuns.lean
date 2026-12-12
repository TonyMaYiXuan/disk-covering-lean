module

public import DiskCovering.N30.Lower.B16.LongCells.Extraction

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel
open Classification.MinimumWeights Classification.LocalBalance B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

/-- All original circular runs between isolated positive pins, having at
least one intermediate pin. The second coordinate counts intervening owners. -/
def originalRuns (w : Leg (original M).val→ℝ) :
    Finset (Fin (original M).val.B × Fin (original M).val.B) :=
  Finset.univ.filter (fun d=>∃ G : IsolatedGap M w,G.first=d.1 ∧ G.inside=d.2.val)

theorem equal_width (A B : IsolatedGap M w) (fi : A.first=B.first) : A.inside=B.inside := by
  have one (G F : IsolatedGap M w) (same : G.first=F.first) : F.inside≤G.inside:=by
    by_contra! lt
    have h:=F.gap (G.inside+2) (by omega) (by omega)
    rw [←same] at h
    exact h.not_gt G.end_load
  exact le_antisymm (one B A fi.symm) (one A B fi)

private theorem coincident (A B : IsolatedGap M w) (a b : ℕ) (le : a≤b) (hb : b<B.inside+2)
    (eq : afterPin M A.first a=afterPin M B.first b) : A.first=B.first := by
  have next : afterPin M (afterPin M B.first (b-a)) a=afterPin M B.first b:=by
    unfold afterPin
    rw [←Function.iterate_add_apply,show a+(b-a)=b by omega]
  have same : afterPin M B.first (b-a)=A.first :=
    ((finRotate (original M).val.B).injective.iterate a) (next.trans eq.symm)
  by_cases e : a=b
  · simpa only [e,Nat.sub_self,afterPin,Function.iterate_zero,id_eq] using same.symm
  · have no:=B.gap (b-a) (by omega) (by omega)
    rw [same] at no
    exact (no.not_gt A.start_load).elim

theorem runs_disjoint (A B : IsolatedGap M w) (ne : A.first≠B.first) :
    Disjoint (gapArcs M A) (gapArcs M B) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,ha,ea⟩:=Finset.mem_image.mp hp
  obtain ⟨b,hb,eb⟩:=Finset.mem_image.mp hq
  have eq:=ea.trans eb.symm
  rcases le_total a b with le|le
  · exact ne (coincident M A B a b le (Finset.mem_range.mp hb) eq)
  · exact ne (coincident M B A b a le (Finset.mem_range.mp ha) eq.symm).symm

def holes (j : Fin 5) : ℕ := match j.val with
  | 0=>2 | 1=>2 | 2=>3 | 3=>4 | _=>5

private theorem limits {n : ℕ} (g : Fin n→Fin 5) (ok : DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census g)) :
    n≤2 ∧ (∑ i,holes (g i))≤6 := by
  let k:=fun j : Fin 5=>(Finset.univ.filter (g ·=j)).card
  have grouped (f : Fin 5→ℕ) : (∑ i,f (g i))=∑ j,k j*f j:=by
    have h:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ)
      (g:=g) (fun _ _=>Finset.mem_univ _) f
    simpa only [k,Finset.sum_const,smul_eq_mul] using h.symm
  have cnt:=grouped (fun _=>1)
  have fees:=grouped holes
  conv at cnt => lhs; simp
  conv at cnt => rhs; simp [Fin.sum_univ_five]
  conv at fees => rhs; simp [Fin.sum_univ_five,holes]
  change DiskCovering.N30.Lower.B16.LongCellPacking.allowed ⟨k 0,k 1,k 2,k 3,k 4⟩ at ok
  simp only [DiskCovering.N30.Lower.B16.LongCellPacking.allowed,LongCellPacking.Counts.mk.injEq] at ok
  omega

/-- The census is taken over every qualifying gap of the same physical
minimum. No family of intervals or disjointness witness is supplied. -/
structure RunBudget (w : Leg (original M).val→ℝ) : Prop where
  count : (originalRuns M w).card≤2
  holes_bound : (∑ d∈originalRuns M w,(d.2.val+1))≤6
  bands : ∃ (e : Fin (originalRuns M w).card ≃ ↥(originalRuns M w))
      (l : Fin (originalRuns M w).card→LengthBand),
    (∀ i,Priced (l i) (e i).val.2.val (sweep M (e i).val.1 ((e i).val.2.val+2))) ∧
    DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun i=>kind (l i) (e i).val.2.val)
  prices : ∀ d∈originalRuns M w,∃ l : LengthBand,Priced l d.2.val (sweep M d.1 (d.2.val+2))

theorem original_packing (hb : M.diagram.B=16) : ∃ w,ReactionSum.Gaps M w ∧ RunBudget M w := by
  classical
  obtain ⟨w,S,pack⟩:=extracted_packing M hb
  let R:=originalRuns M w
  let e:Fin R.card ≃ ↥R:=(Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  have existsG (i : Fin R.card) : ∃ G : IsolatedGap M w,G.first=(e i).val.1 ∧ G.inside=(e i).val.2.val:=
    (Finset.mem_filter.mp (e i).property).2
  choose G first width using existsG
  have apart (i j : Fin R.card) (ne : i≠j) : Disjoint (gapArcs M (G i)) (gapArcs M (G j)):=by
    apply runs_disjoint
    intro fi
    have sz:=equal_width M (G i) (G j) fi
    simp only [first] at fi
    simp only [width] at sz
    exact ne (e.injective (Subtype.ext (Prod.ext fi (Fin.ext sz))))
  obtain ⟨l,paid,ok⟩:=pack R.card G apart
  obtain ⟨card,fee⟩:=limits _ ok
  have value (i : Fin R.card) : holes (kind (l i) (G i).inside)=(G i).inside+1:=by
    rcases paid i with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> rw [a,b] <;> decide
  have sumEq : (∑ i : Fin R.card,((e i).val.2.val+1))=∑ d∈R,(d.2.val+1):=by
    calc
      _ = ∑ t : ↥R,(t.val.2.val+1) := e.sum_comp (fun t=>t.val.2.val+1)
      _ = _ := Finset.sum_coe_sort R (fun d=>d.2.val+1)
  refine ⟨w,S,card,?_,?_,?_⟩
  · have hsum : (∑ i : Fin R.card, ((e i).val.2.val + 1)) ≤ 6 := by
      have heq : ∀ i : Fin R.card, holes (kind (l i) (G i).inside) = (e i).val.2.val + 1 := fun i => by
        rw [value i, width i]
      simpa only [heq] using fee
    simpa only [sumEq] using hsum
  · refine ⟨e,l,fun i=>?_,?_⟩
    · simpa only [first,width] using paid i
    · simpa only [width] using ok
  · intro d hd
    obtain ⟨i,ei⟩:=e.surjective ⟨d,hd⟩
    refine ⟨l i,?_⟩
    simpa only [first,width,ei] using paid i

end
end DiskCovering.N30.Lower.B16.LongCells
