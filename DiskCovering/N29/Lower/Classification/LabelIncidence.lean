module

public import DiskCovering.N29.Lower.Classification.ShellPatch

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.LabelIncidence

open scoped Classical BigOperators

variable {m n : ℕ}

/-- Relabel the original faces supported on the image of an embedding. -/
def pull (e : Fin m ↪ Fin n) (F : FaceSet n) : FaceSet m := Finset.univ.filter (fun f=>f.map e∈F)

theorem push (e : Fin m ↪ Fin n) (F : FaceSet n) :
    (pull e F).image (fun s=>s.map e)=onBlock F (Finset.univ.image e) := by
  ext f
  constructor
  · intro h
    obtain ⟨s,mem,rfl⟩:=Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).2,?_⟩
    intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro h
    obtain ⟨mem,sub⟩:=Finset.mem_filter.mp h
    let s:=Finset.univ.filter (fun i=>e i∈f)
    have back : s.map e=f := by
      ext x;constructor
      · intro z;obtain ⟨i,b,rfl⟩:=Finset.mem_map.mp z
        exact (Finset.mem_filter.mp b).2
      · intro z;obtain ⟨i,_,eq⟩:=Finset.mem_image.mp (sub z)
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(by simpa only [eq] using z)⟩,eq⟩
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(by simpa only [back] using mem)⟩,back⟩

/-- Double-count original edge endpoints. An edge disjoint from the specified
inner sites consumes one full edge in the exterior. An internal pair can
contribute one additional endpoint and all remaining edges contribute one. -/
theorem endpoint_budget {n : ℕ} (E : FaceSet n) (T : Finset (Fin n))
    (edgeTwo : ∀ e∈E,e.card=2) :
    (∑ i∈T,(E.filter (fun e => i∈e)).card)+(E.filter (fun e => Disjoint e T)).card
      ≤ E.card+(E.filter (fun e => e⊆T)).card := by
  let SS := E.filter (fun e => Disjoint e T)
  let DD := E.filter (fun e => e⊆T)
  have per (e) (he : e∈E) : (T.filter (fun i => i∈e)).card +
      (if Disjoint e T then 1 else 0) ≤ 1+(if e⊆T then 1 else 0) := by
    have bij : T.filter (fun i => i∈e)=e∩T := by ext i; simp [and_comm]
    rw [bij]
    by_cases h : Disjoint e T
    · rw [Finset.disjoint_iff_inter_eq_empty.mp h,Finset.card_empty,ite_eq_left h]
      omega
    · rw [ite_eq_right h,add_zero]
      by_cases sub : e⊆T
      · rw [Finset.inter_eq_left.mpr sub,edgeTwo _ he,ite_eq_left sub]
      · have lt : e∩T ⊂ e := ⟨Finset.inter_subset_left,fun rev => sub (fun i hi => (Finset.mem_inter.mp (rev hi)).2)⟩
        have hcard := Finset.card_lt_card lt
        rw [edgeTwo _ he] at hcard
        rw [ite_eq_right sub]; omega
  have cap := Finset.sum_le_sum (fun e (he : e∈E) => per e he)
  have swap : (∑ i∈T,(E.filter (fun e => i∈e)).card)=∑ e∈E,(T.filter (fun i => i∈e)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←swap,Finset.sum_boole,Finset.sum_boole] at cap
  change (∑ i∈T,(E.filter (fun e => i∈e)).card)+SS.card≤(∑ _e∈E,1)+DD.card at cap
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using cap

/-- A simple 24-edge block with nine perimeter edges and three vertices
of degree at least six has precisely the three possible deep-deep edges.
Every edge avoiding the three deep vertices is a perimeter edge. -/
theorem deep_edge_saturation {n : ℕ} (E R : FaceSet n) (T : Finset (Fin n))
    (edgeTwo : ∀ e∈E,e.card=2) (count : E.card=24) (three : T.card=3)
    (rim : R⊆E) (nine : R.card=9) (away : ∀ e∈R,Disjoint e T)
    (six : ∀ i∈T,6≤(E.filter (fun e => i∈e)).card) :
    T.powersetCard 2⊆E ∧ E.filter (fun e => Disjoint e T)=R ∧
      ∀ i∈T,(E.filter (fun e => i∈e)).card=6 := by
  let SS := E.filter (fun e => Disjoint e T)
  let DD := E.filter (fun e => e⊆T)
  have rsub : R⊆SS := fun e he => Finset.mem_filter.mpr ⟨rim he,away _ he⟩
  have dsub : DD⊆T.powersetCard 2 := by
    intro e he
    obtain ⟨he',hT⟩ := Finset.mem_filter.mp he
    exact Finset.mem_powersetCard.mpr ⟨hT,edgeTwo _ he'⟩
  have ds : DD.card≤3 := by
    have h := Finset.card_le_card dsub
    simpa [Finset.card_powersetCard,three] using h
  have rs : 9≤SS.card := nine ▸ Finset.card_le_card rsub
  have cap := endpoint_budget E T edgeTwo
  change (∑ i∈T,(E.filter (fun e => i∈e)).card)+SS.card≤E.card+DD.card at cap
  simp [count] at cap
  have lo := Finset.sum_le_sum six
  change (∑ _i∈T,6)≤_ at lo
  simp [three] at lo
  have dc : DD.card=3 := by omega
  have rc : SS.card=9 := by omega
  have full : DD=T.powersetCard 2 := Finset.eq_of_subset_of_card_le dsub (by simp [dc,Finset.card_powersetCard,three])
  refine ⟨fun e he => (Finset.mem_filter.mp (full.symm ▸ he : e∈DD)).1,
    (Finset.eq_of_subset_of_card_le rsub (by omega)).symm,?_⟩
  intro i hi
  have low := Finset.sum_le_sum (s:=T.erase i) (fun j hj => six j (Finset.mem_of_mem_erase hj))
  have del := Finset.sum_erase_add T (fun j => (E.filter (fun e => j∈e)).card) hi
  simp [Finset.card_erase_of_mem hi,three] at low
  have := six i hi
  omega

theorem pair_map {n : ℕ} (x : Fin n) : Function.Injective (fun j : Fin n => ({x,j}:Finset (Fin n))) := by
  intro i j h
  change ({x,i}:Finset (Fin n))={x,j} at h
  have hi : i∈({x,j}:Finset (Fin n)) := by rw [←h];simp
  have hj : j∈({x,i}:Finset (Fin n)) := by rw [h];simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with a | a
  · rcases hj with b | b
    · exact a.trans b.symm
    · exact b.symm
  · exact a

end DiskCovering.N29.Lower.Classification.LabelIncidence
