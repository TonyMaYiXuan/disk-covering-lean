module

public import DiskCovering.N30.Lower.B16.LongCells.Anchors

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

def loadedPins (w : Leg (original M).val→ℝ) : Finset (Fin (original M).val.B) :=
  Finset.univ.filter (fun i=>0<radialWeight (scaled M) w i)

theorem unforced_exact (S : ReactionSum.Gaps M w) (A : Anchors M w) :
    Finset.univ \ loadedPins M w=(originalRuns M w).biUnion (runInterior M) := by
  ext z
  constructor
  · intro hz
    have notpos : ¬0<radialWeight (scaled M) w z:=fun h=>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact unforced_mem M S (fun _ _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h=>A.injective h⟩)
      z (le_of_not_gt notpos)
  · intro hz
    obtain ⟨d,hd,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨G,fi,sz⟩:=(Finset.mem_filter.mp hd).2
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hk
    have zero:=G.gap k lo (by rw [sz];exact hi)
    rw [fi] at zero
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun pos=>zero.not_gt (Finset.mem_filter.mp pos).2⟩

theorem run_count :
    ((originalRuns M w).biUnion (runInterior M)).card=
    ∑ d∈originalRuns M w,(d.2.val+1) := by
  have subset (G : IsolatedGap M w) (d : Fin (original M).val.B × Fin (original M).val.B)
      (fi : G.first=d.1) (sz : G.inside=d.2.val) : runInterior M d⊆gapArcs M G := by
    intro z hz
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    exact ⟨t,Finset.mem_range.mpr (by rw [sz];exact (Finset.mem_Ico.mp ht).2),by rw [fi]⟩
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨G,fi,sz⟩:=(Finset.mem_filter.mp hd).2
    have room : d.2.val+2≤(original M).val.B:=sz ▸ G.room
    have inj : Set.InjOn (afterPin M d.1) (Finset.Ico 1 (d.2.val+2) : Set ℕ):=by
      intro a ha b hb eq
      exact sweep_inj M d.1 (d.2.val+2) room
        (Finset.mem_range.mpr (Finset.mem_Ico.mp ha).2) (Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2) eq
    calc
      (runInterior M d).card = (Finset.Ico 1 (d.2.val+2)).card := Finset.card_image_of_injOn inj
      _ = d.2.val+1 := by rw [Nat.card_Ico];omega
  · intro d hd e he ne
    obtain ⟨G,fi,sz⟩:=(Finset.mem_filter.mp hd).2
    obtain ⟨H,fj,st⟩:=(Finset.mem_filter.mp he).2
    have apart : G.first≠H.first:=by
      intro same
      apply ne
      apply Prod.ext (fi.symm.trans (same.trans fj))
      exact Fin.ext (sz.symm.trans ((equal_width M G H same).trans st))
    exact Disjoint.mono (subset G d fi sz) (subset H e fj st) (runs_disjoint M G H apart)

/-- Exact number of positively loaded switches for the actual minimum stress.
Each original long interval removes one load per interior switch. -/
theorem positive_count (hb : M.diagram.B=16)
    (S : ReactionSum.Gaps M w) (A : Anchors M w) :
    (loadedPins M w).card+(∑ d∈originalRuns M w,(d.2.val+1))=16 := by
  have count:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (loadedPins M w))
  have hB : (original M).val.B=16 := by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  rw [unforced_exact M S A,run_count,Finset.card_univ,Fintype.card_fin] at count
  omega

/-- Row order is the order of the long-cell multiplicity census.
The final component is the number of original positive boundary reactions. -/
def profile (c : DiskCovering.N30.Lower.B16.LongCellPacking.Counts) (n : ℕ) : Prop :=
  (c=⟨0,0,0,0,0⟩ ∧ n=16) ∨ (c=⟨1,0,0,0,0⟩ ∧ n=14) ∨
  (c=⟨0,1,0,0,0⟩ ∧ n=14) ∨ (c=⟨0,0,1,0,0⟩ ∧ n=13) ∨
  (c=⟨0,0,0,1,0⟩ ∧ n=12) ∨ (c=⟨0,0,0,0,1⟩ ∧ n=11) ∨
  (c=⟨1,0,1,0,0⟩ ∧ n=11) ∨ (c=⟨0,0,2,0,0⟩ ∧ n=10)

def cost (j : Fin 5) : ℕ := match j.val with
  | 0=>2 | 1=>2 | 2=>3 | 3=>4 | _=>5

theorem from_census {n : ℕ} {g : Fin n→Fin 5} {m : ℕ}
    (ok : DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census g)) (eq : m+(∑ i,cost (g i))=16) :
    profile (census g) m := by
  let k:=fun j : Fin 5=>(Finset.univ.filter (g ·=j)).card
  have grp:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ)
    (g:=g) (fun _ _=>Finset.mem_univ _) cost
  have sumEq : (∑ i,cost (g i))=2*k 0+2*k 1+3*k 2+4*k 3+5*k 4:=by
    simpa [k,cost,Fin.sum_univ_succ,nsmul_eq_mul,Nat.mul_comm,Nat.add_assoc] using grp.symm
  rw [sumEq] at eq
  change DiskCovering.N30.Lower.B16.LongCellPacking.allowed ⟨k 0,k 1,k 2,k 3,k 4⟩ at ok
  change profile ⟨k 0,k 1,k 2,k 3,k 4⟩ m
  simp only [DiskCovering.N30.Lower.B16.LongCellPacking.allowed,LongCellPacking.Counts.mk.injEq] at ok
  simp only [profile,LongCellPacking.Counts.mk.injEq]
  clear_value k
  rcases ok with h|h|h|h|h|h|h|h <;>
    (obtain ⟨h0,h1,h2,h3,h4⟩ := h
     simp only [h0,h1,h2,h3,h4] at eq ⊢
     simp
     omega)

theorem reaction_profile (hb : M.diagram.B=16) (S : ReactionSum.Gaps M w) (A : Anchors M w) :
    ∃ (e : Fin (originalRuns M w).card ≃ ↥(originalRuns M w))
      (l : Fin (originalRuns M w).card→LengthBand),
      (∀ i,Priced (l i) (e i).val.2.val (sweep M (e i).val.1 ((e i).val.2.val+2))) ∧
      profile (census fun i=>kind (l i) (e i).val.2.val) (loadedPins M w).card := by
  obtain ⟨e,l,paid,ok⟩:=A.runs.bands
  refine ⟨e,l,paid,from_census ok ?_⟩
  have costEq (i) : cost (kind (l i) (e i).val.2.val)=(e i).val.2.val+1:=by
    rcases paid i with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> rw [a,b] <;> decide
  have sumEq : (∑ i : Fin (originalRuns M w).card,((e i).val.2.val+1))=∑ d∈originalRuns M w,(d.2.val+1):=by
    calc
      _ = ∑ t : ↥(originalRuns M w),(t.val.2.val+1) := e.sum_comp (fun t=>t.val.2.val+1)
      _ = _ := Finset.sum_coe_sort (originalRuns M w) (fun d=>d.2.val+1)
  simp only [costEq]
  rw [sumEq]
  exact positive_count M hb S A

end
end DiskCovering.N30.Lower.B16.LongCells
