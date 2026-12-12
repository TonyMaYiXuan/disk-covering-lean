module

public import DiskCovering.N29.Lower.B18.FanTangents

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open Geometry.Basic (cross dot length)
open Geometry.Circle (mirror sqDist_mirror sqNorm_mirror)
open Exact.Interval Geometry.Circle.HarmonicCapTree

def radialLeaf (S T V : Bounds) := decide (S.hi<T.lo ∨ (249/100≤V.lo ∧ spare S T V<0)) || tangentCheck S T V

def radialRun (S T V : Bounds) : ℕ → Bool
  | 0 => radialLeaf S T V
  | k+1 => radialLeaf S T V ||
    (if max (T.hi-T.lo) (V.hi-V.lo) ≤ S.hi-S.lo
     then radialRun (leftHalf S) T V k && radialRun (rightHalf S) T V k
     else if V.hi-V.lo ≤ T.hi-T.lo
     then radialRun S (leftHalf T) V k && radialRun S (rightHalf T) V k
     else radialRun S T (leftHalf V) k && radialRun S T (rightHalf V) k)

def shellRange : Bounds := ⟨151/100,249/100⟩
def ownerRange : Bounds := ⟨351/100,451/100⟩
def allRadial : Bool := radialRun shellRange shellRange ownerRange 43

noncomputable section

theorem radialRun_sound {S T V : Bounds} {s t v δ : ℝ} (H : EdgeDomain s t v δ)
    (ord : t≤s) (k : ℕ) (ok : radialRun S T V k=true) (hs : Contains S s) (ht : Contains T t)
    (hv : Contains V v) (j : Fin 3) : charge j s t v δ≤213/1000 := by
  have leaf {L M R : Bounds} (ck : radialLeaf L M R=true) (hl : Contains L s) (hm : Contains M t) (hr : Contains R v) :
      charge j s t v δ≤213/1000 := by
    rcases Bool.or_eq_true_iff.mp ck with empty|price
    · rcases of_decide_eq_true empty with wrong|⟨valid,bad⟩
      · have cmp : (L.hi:ℝ)<M.lo := by exact_mod_cast wrong
        linarith only [cmp,hl.2,hm.1,ord]
      · have cmp : (spare L M R:ℝ)<0 := by exact_mod_cast bad
        have owner : (249/100:ℝ) ≤ (R.lo:ℝ) := by
          simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 valid
        exact (not_lt_of_ge (spare_nonneg H hl hm hr owner) cmp).elim
    · exact tangent_sound H hl hm hr price j
  induction k generalizing S T V with
  | zero => exact leaf ok hs ht hv
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with good|sp
    · exact leaf good hs ht hv
    · split at sp
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp sp
        rcases midpoint_cases hs with h|h
        · exact ih l h ht hv
        · exact ih r h ht hv
      · split at sp
        · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp sp
          rcases midpoint_cases ht with h|h
          · exact ih l hs h hv
          · exact ih r hs h hv
        · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp sp
          rcases midpoint_cases hv with h|h
          · exact ih l hs ht h
          · exact ih r hs ht h

/-- Reversing endpoints and reflecting the same three rods preserves the
signed increment, including negative increments. -/
private theorem flipped {s t v δ : ℝ} (H : EdgeDomain s t v δ) : EdgeDomain t s v δ := by
  obtain ⟨p,z,o,w,hp,hz,ho,hD,hC,pr,zr,w₀⟩ := H.witness
  refine ⟨H.last,H.first,H.owner,H.turn,by nlinarith only [H.lens],mirror z,mirror p,mirror o,mirror w,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [length,sqNorm_mirror] using hz
  · simpa only [length,sqNorm_mirror] using hp
  · simpa only [length,sqNorm_mirror] using ho
  · have e : dot (mirror z) (mirror p)=dot p z := by dsimp [dot,mirror]; ring
    rw [e,hD]; ring
  · have e : cross (mirror z) (mirror p)=cross p z := by dsimp [cross,mirror]; ring
    rw [e,hC]; ring
  · simpa only [sqDist_mirror] using zr
  · simpa only [sqDist_mirror] using pr
  · simpa only [sqDist_mirror] using w₀

/-- Full root coverage with one explicit finite Boolean gate. Its
evaluation belongs to the large local check, separate from this proof. -/
theorem allRadial_sound (ok : allRadial=true) (j : Fin 3) {s t v δ : ℝ} (H : EdgeDomain s t v δ) :
    charge j s t v δ≤213/1000 := by
  have ordered {a b : ℝ} (h : EdgeDomain a b v δ) (ord : b≤a) : charge j a b v δ≤213/1000 :=
    radialRun_sound h ord 43 (S:=shellRange) (T:=shellRange) (V:=ownerRange) ok
      (by simpa [shellRange,Contains] using h.first)
      (by simpa [shellRange,Contains] using h.last)
      (by simpa [ownerRange,Contains] using h.owner) j
  rcases le_total t s with ord|ord
  · exact ordered H ord
  · have h := ordered (flipped H) ord
    simpa only [charge,add_comm (mass t) (mass s),mul_comm t s] using h

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
