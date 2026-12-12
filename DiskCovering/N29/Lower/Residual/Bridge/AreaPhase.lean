module

public import DiskCovering.N29.Lower.Residual.Bridge.AreaData
public import DiskCovering.N29.Lower.Residual.Twelve.AreaCharge
meta import DiskCovering.N29.Lower.Residual.Bridge.AreaData
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaCharge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
open Geometry.Basic (cross dot)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def sourceWindow (k : Fin 8) : Phase :=
  let p := (Exact.Certificate.PackedData.decode sourcePhases).getD #[]
  let x := fun j => p.getD (7*k.val+j) 0
  ⟨(x 0:ℚ)/10^9,(x 1:ℚ)/10^9,x 2,x 3,(x 4:ℚ)/10^12,(x 5:ℚ)/10^12,(x 6:ℚ)/10^12⟩

theorem windows_checked (k : Fin 8) : (sourceWindow k).checked=true ∧
    (sourceWindow k).lo=max 0 (1-(17-(k.val+1:ℚ))*cap) ∧ (sourceWindow k).hi=min 1 ((k.val+1:ℚ)*cap) :=
  (by native_decide : ∀ k : Fin 8,(sourceWindow k).checked=true ∧
    (sourceWindow k).lo=max 0 (1-(17-(k.val+1:ℚ))*cap) ∧ (sourceWindow k).hi=min 1 ((k.val+1:ℚ)*cap)) k

def span (g : Slot→ℝ) (i : Slot) (m : ℕ) := ∑ t∈Finset.range m,g (i+(t:Slot))
private theorem span_next (g : Slot→ℝ) (i : Slot) (m : ℕ) : span g i (m+1)=span g i m+g (i+(m:Slot)) := Finset.sum_range_succ _ _
private theorem more (g : Slot→ℝ) (i : Slot) (m l : ℕ) : span g i (m+l)=span g i m+span g (i+(m:Slot)) l := by
  induction l with
  | zero => simp [span]
  | succ l ih =>
    rw [←Nat.add_assoc,span_next,ih,span_next,Nat.cast_add]
    simp only [add_assoc]
private theorem turn {q : Slot→Point} {g : Slot→ℝ} (H : OrderedAnchors q g) (i : Slot) (m : ℕ) :
    q (i+(m:Slot))=rotate (span g i m) (q i) := by
  induction m with
  | zero => simp [span,rotate]
  | succ m ih =>
    have h := H.transport (i+(m:Slot))
    change q ((i+(m:Slot))+1)=_ at h
    rw [Nat.cast_succ,←add_assoc,h,ih,span_next]
    ext <;> dsimp [rotate] <;> simp only [Real.sin_add,Real.cos_add] <;> ring

theorem source_support {q : Slot→Point} {g : Slot→ℝ} (H : OrderedAnchors q g) (i : Slot) (k : Fin 8) :
    let j := i+((k.val+1:ℕ):Slot)
    let p := sourceWindow k
    (-(p.c:ℝ)*Geometry.Basic.dot (q i) (q j)-(p.s:ℝ)*cross (q i) (q j)≤(p.intercept:ℝ)) := by
  let m := k.val+1
  let s := span g i m
  have bounds (i : Slot) (a : ℕ) : 0≤span g i a ∧ span g i a≤a*(2*Real.pi*(cap:ℝ)) :=
    ⟨Finset.sum_nonneg (fun t _ => H.nonnegative _),by
      have step := Finset.sum_le_sum (s:=Finset.range a) (fun t _ => H.capped (i+(t:Slot)))
      simpa only [span,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using step⟩
  have full : span g i 17=2*Real.pi := by
    rw [span,←Fin.sum_univ_eq_sum_range (fun t : ℕ => g (i+(t:Slot))) 17]
    have f (j : Slot) : (j.val:Slot)=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp only [f]
    exact (Equiv.sum_comp (Equiv.addLeft i) g).trans H.degree_one
  have small : m≤17 := by dsimp [m];omega
  have two : s+span g (i+(m:Slot)) (17-m)=2*Real.pi := (more g i m (17-m)).symm.trans (by rw [Nat.add_sub_of_le small];exact full)
  have main := bounds i m
  have rest := bounds (i+(m:Slot)) (17-m)
  let p := sourceWindow k
  let unit := 2*Real.pi
  have pos : 0<unit := by dsimp [unit];positivity
  have check := windows_checked k
  have lo : (p.lo:ℝ)≤s/unit := by
    rw [show p.lo=_ from check.2.1];push_cast
    apply max_le ((le_div_iff₀ pos).mpr (by simpa [s] using main.1))
    apply (le_div_iff₀ pos).mpr
    rw [Nat.cast_sub small] at rest
    dsimp [unit,s,m] at *
    push_cast at *
    nlinarith only [two,rest.2]
  have hi : s/unit≤(p.hi:ℝ) := by
    rw [show p.hi=_ from check.2.2];push_cast
    apply le_min
    · apply (div_le_iff₀ pos).mpr;linarith only [two,rest.1]
    · apply (div_le_iff₀ pos).mpr
      dsimp [s,m,unit] at *;push_cast at *;nlinarith only [main.2]
  have v := p.sound check.1 lo hi
  rw [show 2*Real.pi*(s/unit)=s by change unit*(s/unit)=_;field_simp] at v
  let j := i+(m:Slot)
  have qr : q j=rotate s (q i) := turn H i _
  have unitq := H.unit_length i
  have dot : Geometry.Basic.dot (q i) (q j)=Real.cos s := by
    rw [qr];dsimp [Geometry.Basic.dot,rotate,normSq] at *;linear_combination Real.cos s*unitq
  have wedge : cross (q i) (q j)=Real.sin s := by
    rw [qr];dsimp [cross,rotate,normSq] at *;linear_combination Real.sin s*unitq
  change -(p.c:ℝ)*Geometry.Basic.dot (q i) (q j)-(p.s:ℝ)*cross (q i) (q j)≤(p.intercept:ℝ)
  rw [dot,wedge];exact v

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
