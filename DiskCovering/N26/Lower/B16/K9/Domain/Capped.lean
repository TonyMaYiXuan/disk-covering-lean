module

public import DiskCovering.N26.Lower.B16.K9.Domain.CoreTable
public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
open Exact.Certificate.CompactStream CapsDispatch.Residual.B16NineCapsDispatch

def coversRows (w : List Nat) : List Nat → List (Nat × Nat) → Bool
  | [],[] => true
  | c::cs,(i,j)::rs => coversAt i j w c && coversRows w cs rs
  | _,_ => false

def closeRows : List CorePlan → List (List (Nat × Nat)) → Bool
  | [],[] => true
  | p::ps,r::rs => coversRows p.w p.next r && closeRows ps rs
  | _,_ => false

theorem coveredRows {w : List Nat} {cs rs} (ok : coversRows w cs rs=true)
    {c : Nat} (mem : c∈cs) : CapsDispatch.Residual.B16NineCapsDispatch.covers w c=true := by
  induction cs generalizing rs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons x xs ih =>
    cases rs with
    | nil => simp [coversRows] at ok
    | cons q qs =>
      obtain ⟨i,j⟩ := q
      obtain ⟨hit,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|member
      · exact at_implies hit
      · exact ih tail member

theorem closedRows {ps rs} (ok : closeRows ps rs=true) {p : CorePlan} (mem : p∈ps) :
    ∀c∈p.next,CapsDispatch.Residual.B16NineCapsDispatch.covers p.w c=true := by
  induction ps generalizing rs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons x xs ih =>
    cases rs with
    | nil => simp [closeRows] at ok
    | cons r rs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|h
      · exact fun _ m => coveredRows head m
      · exact ih tail h

def finishPass (b : CoreBlock) (p : Payload) : Bool :=
  (parse p (readList (readList readRun))).any (closeRows (plansOf b.data))

private def finishIndex : Array (List Nat × Array CapsDispatch.Residual.B16NineCapsDispatch.Plan) :=
  CapsDispatch.Residual.B16NineCapsDispatch.index.map fun g => (g.word, g.plans.toArray)

private def coverFast (table : Array (List Nat × Array CapsDispatch.Residual.B16NineCapsDispatch.Plan))
    (i j : Nat) (w : List Nat) (c : Nat) : Bool :=
  (table[i]?).any fun g => g.1 == w && (g.2[j]?).any fun p => p.core == c

private theorem cover_fast_eq (i j : Nat) (w : List Nat) (c : Nat) :
    coverFast finishIndex i j w c = coversAt i j w c := by
  simp only [coverFast, finishIndex, Array.getElem?_map, coversAt]
  cases CapsDispatch.Residual.B16NineCapsDispatch.index[i]? <;> rfl

private def coverFastRows (table : Array (List Nat × Array CapsDispatch.Residual.B16NineCapsDispatch.Plan))
    (w : List Nat) : List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | c::cs, (i,j)::rs => coverFast table i j w c && coverFastRows table w cs rs
  | _, _ => false

private theorem cover_fast_rows_eq (w cs : List Nat) (rs : List (Nat × Nat)) :
    coverFastRows finishIndex w cs rs = coversRows w cs rs := by
  induction cs generalizing rs with
  | nil => cases rs <;> rfl
  | cons c cs ih =>
    cases rs with
    | nil => rfl
    | cons q qs =>
      obtain ⟨i,j⟩ := q
      simp only [coverFastRows, coversRows, cover_fast_eq, ih]

private def closeFastRows (table : Array (List Nat × Array CapsDispatch.Residual.B16NineCapsDispatch.Plan)) :
    List CorePlan → List (List (Nat × Nat)) → Bool
  | [], [] => true
  | p::ps, r::rs => coverFastRows table p.w p.next r && closeFastRows table ps rs
  | _, _ => false

private theorem close_fast_rows_eq (ps : List CorePlan) (rs : List (List (Nat × Nat))) :
    closeFastRows finishIndex ps rs = closeRows ps rs := by
  induction ps generalizing rs with
  | nil => cases rs <;> rfl
  | cons p ps ih =>
    cases rs with
    | nil => rfl
    | cons r rs => simp only [closeFastRows, closeRows, cover_fast_rows_eq, ih]

private def checkFinish (table : Array (List Nat × Array CapsDispatch.Residual.B16NineCapsDispatch.Plan))
    (b : CoreBlock) (p : Payload) : Bool :=
  (parse p (readList (readList readRun))).any (closeFastRows table (plansOf b.data))

@[no_expose] def finishPassFast (b : CoreBlock) (p : Payload) : Bool :=
  checkFinish finishIndex b p

@[csimp] theorem finish_pass_eq_fast : finishPass = finishPassFast := by
  funext b p
  simp only [finishPass, finishPassFast, checkFinish]
  cases parse p (readList (readList readRun)) <;> simp only [Option.any_none, Option.any_some, close_fast_rows_eq]

private def checkFinishes (table : Array (List Nat × Array CapsDispatch.Residual.B16NineCapsDispatch.Plan))
    (tapes : List (CoreBlock × Payload)) : Bool :=
  tapes.all fun p => checkFinish table p.1 p.2

@[no_expose] def finishBatch (tapes : List (CoreBlock × Payload)) : Bool :=
  checkFinishes finishIndex tapes

theorem finish_batch_spec (tapes : List (CoreBlock × Payload)) :
    finishBatch tapes = tapes.all (fun p => finishPass p.1 p.2) := by
  simp only [finishBatch, checkFinishes, finish_pass_eq_fast, finishPassFast]


structure Completed where
  core : CoreBlock
  ticket : Payload
  valid : finishPass core ticket=true

theorem Completed.paid (b : Completed) {p : CorePlan} (mem : p∈plansOf b.core.data) :
    ∀c∈p.next,CapsDispatch.Residual.B16NineCapsDispatch.covers p.w c=true := by
  have ok := b.valid
  cases h : parse b.ticket (readList (readList readRun)) with
  | none => simp [finishPass,h] at ok
  | some rs => exact closedRows (by simpa only [finishPass,h,Option.any_some] using ok) mem

end DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
