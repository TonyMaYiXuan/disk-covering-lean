module

public import DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-! The fan-switch resource partition is an exact finite statement
about the original eight-fan word. Every gate traverses its actual
finite set with checkAll; no finite-set universe is enumerated. -/
namespace DiskCovering.N23.Lower.Residual.R1.FanSwitchWords

open DiskCovering.N23.Lower.Residual.R1.UncappedModel DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
open scoped BigOperators

def support (f : Fan) (i : Fin 8) : Fin 14 :=
  ⟨(«prefix» f i+f i)%14,Nat.mod_lt _ (by decide)⟩

def rest (z i : Fin 8) : Finset (Fin 8) :=
  Finset.univ \ {((finRotate 8).symm z),z,((finRotate 8).symm i),i}

def NonAdjacentCheck (f : Fan) (z i : Fin 8) : Bool :=
  decide ((rest z i).card = 4 ∧ (owners f i).card = 4 ∧ support f z ∉ owners f i) &&
    (rest z i).checkAll (fun k =>
      decide (support f k ≠ support f z ∧ support f k ∉ owners f i) &&
        (rest z i).checkAll (fun l => decide (support f k = support f l → k = l)))

def BasicZero (f : Fan) : Prop :=
  (∑ i, f i) = 14 ∧ (∀ i, f i ≤ 3) ∧
    ((Finset.univ : Finset (Fin 8)).filter (fun i => f i = 0)).card = 1

instance (f : Fan) : Decidable (BasicZero f) := by unfold BasicZero; infer_instance

def wordCheck (f : Fan) : Bool :=
  if BasicZero f then
    (Finset.univ : Finset (Fin 8)).checkAll (fun z =>
      if f z = 0 then
        (Finset.univ : Finset (Fin 8)).checkAll (fun i =>
          if f i = 3 ∧ i ≠ (finRotate 8).symm z ∧ i ≠ finRotate 8 z then
            NonAdjacentCheck f z i else true)
      else true)
  else true

private theorem words_checked :
    decide (∀ a : Fin 7 → Fin 4, wordCheck (complete 0 4 a) = true) = true := by
  native_decide

theorem nonadjacent_checked (f : Fan) (hf : BasicZero f)
    (z i : Fin 8) (hz : f z = 0) (hi : f i = 3)
    (hp : i ≠ (finRotate 8).symm z) (hn : i ≠ finRotate 8 z) :
    NonAdjacentCheck f z i = true := by
  obtain ⟨a,ha⟩ := complete_of_sum 0 4 f hf.1 (fun i => by have h := hf.2.1 i; omega)
  have h := (of_decide_eq_true words_checked) a
  rw [ha,wordCheck,ite_eq_left hf] at h
  have hz' := ((Finset.checkAll_eq_true _ _).mp h) z (Finset.mem_univ z)
  rw [ite_eq_left hz] at hz'
  have hi' := ((Finset.checkAll_eq_true _ _).mp hz') i (Finset.mem_univ i)
  have gate : f i = 3 ∧ i ≠ (finRotate 8).symm z ∧ i ≠ finRotate 8 z := ⟨hi,hp,hn⟩
  simpa only [ite_eq_left gate] using hi'

theorem nonadjacent_facts {f : Fan} {z i : Fin 8}
    (h : NonAdjacentCheck f z i = true) :
    (rest z i).card = 4 ∧ (owners f i).card = 4 ∧ support f z ∉ owners f i ∧
      Set.InjOn (support f) (rest z i) ∧
      support f z ∉ (rest z i).image (support f) ∧
      Disjoint ((rest z i).image (support f)) (owners f i) := by
  rw [NonAdjacentCheck,Bool.and_eq_true_iff] at h
  have hc := of_decide_eq_true h.1
  have hr := (Finset.checkAll_eq_true _ _).mp h.2
  refine ⟨hc.1,hc.2.1,hc.2.2,?_,?_,?_⟩
  · intro k hk l hl he
    have hk' := (Bool.and_eq_true_iff.mp (hr k hk)).2
    exact of_decide_eq_true (((Finset.checkAll_eq_true _ _).mp hk') l hl) he
  · intro hm
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hm
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (hr k hk)).1).1 he
  · apply Finset.disjoint_left.mpr
    intro o ho hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ho
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (hr k hk)).1).2 hi

def flankRest (z : Fin 8) : Finset (Fin 8) :=
  Finset.univ \ {((finRotate 8).symm ((finRotate 8).symm z)),
    (finRotate 8).symm z,z,finRotate 8 z}

def FlankingCheck (f : Fan) (z : Fin 8) : Bool :=
  decide ((flankRest z).card = 4 ∧
    (owners f ((finRotate 8).symm z) ∪ owners f (finRotate 8 z)).card = 7 ∧
    owners f ((finRotate 8).symm z) ∩ owners f (finRotate 8 z) = {support f z}) &&
    (flankRest z).checkAll (fun k =>
      decide (support f k ∉ owners f ((finRotate 8).symm z) ∪ owners f (finRotate 8 z)) &&
        (flankRest z).checkAll (fun l => decide (support f k = support f l → k = l)))

def flankingWordCheck (f : Fan) : Bool :=
  if BasicZero f then
    (Finset.univ : Finset (Fin 8)).checkAll (fun z =>
      if f z = 0 ∧ f ((finRotate 8).symm z) = 3 ∧ f (finRotate 8 z) = 3 then
        FlankingCheck f z else true)
  else true

private theorem flanking_words_checked :
    decide (∀ a : Fin 7 → Fin 4, flankingWordCheck (complete 0 4 a) = true) = true := by
  native_decide

theorem flanking_checked (f : Fan) (hf : BasicZero f) (z : Fin 8)
    (hz : f z = 0) (hp : f ((finRotate 8).symm z) = 3)
    (hn : f (finRotate 8 z) = 3) : FlankingCheck f z = true := by
  obtain ⟨a,ha⟩ := complete_of_sum 0 4 f hf.1 (fun i => by have h := hf.2.1 i; omega)
  have h := (of_decide_eq_true flanking_words_checked) a
  rw [ha,flankingWordCheck,ite_eq_left hf] at h
  have hz' := ((Finset.checkAll_eq_true _ _).mp h) z (Finset.mem_univ z)
  have gate : f z = 0 ∧ f ((finRotate 8).symm z) = 3 ∧ f (finRotate 8 z) = 3 := ⟨hz,hp,hn⟩
  simpa only [ite_eq_left gate] using hz'

theorem flanking_facts {f : Fan} {z : Fin 8} (h : FlankingCheck f z = true) :
    (flankRest z).card = 4 ∧
      (owners f ((finRotate 8).symm z) ∪ owners f (finRotate 8 z)).card = 7 ∧
      owners f ((finRotate 8).symm z) ∩ owners f (finRotate 8 z) = {support f z} ∧
      Set.InjOn (support f) (flankRest z) ∧
      Disjoint ((flankRest z).image (support f))
        (owners f ((finRotate 8).symm z) ∪ owners f (finRotate 8 z)) := by
  rw [FlankingCheck,Bool.and_eq_true_iff] at h
  have hc := of_decide_eq_true h.1
  have hr := (Finset.checkAll_eq_true _ _).mp h.2
  refine ⟨hc.1,hc.2.1,hc.2.2,?_,?_⟩
  · intro k hk l hl he
    have hk' := (Bool.and_eq_true_iff.mp (hr k hk)).2
    exact of_decide_eq_true (((Finset.checkAll_eq_true _ _).mp hk') l hl) he
  · apply Finset.disjoint_left.mpr
    intro o ho hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ho
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hr k hk)).1 hi

end DiskCovering.N23.Lower.Residual.R1.FanSwitchWords
