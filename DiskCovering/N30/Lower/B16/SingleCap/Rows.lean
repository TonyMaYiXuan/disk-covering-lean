module

public import DiskCovering.N30.Lower.B16.Individual.Rows
meta import DiskCovering.N30.Lower.B16.Individual.Rows
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.SingleCap
open Geometry.Basic (length)

open DiskCovering.N30.Lower.B16.Individual Individual.Hermitian

/-- The three extra rods have the same witness and their other ends are
the indicated original shell sites, in the frame of the ring price. -/
structure Price where
  ring : Row
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

def readScaledCS : DiskCovering.N30.Lower.B16.Individual.ReaderCS Price := do
  let scale ← Exact.Certificate.CompactStream.readNat
  DiskCovering.N30.Lower.B16.Individual.requireCS (decide (0 < scale))
  let r ← DiskCovering.N30.Lower.B16.Individual.readRowScaledCoreCS scale
  let a ← Exact.Certificate.CompactStream.readNat
  let b ← Exact.Certificate.CompactStream.readNat
  let c ← Exact.Certificate.CompactStream.readNat
  let u ← Exact.Certificate.CompactStream.readNat
  let v ← Exact.Certificate.CompactStream.readNat
  let w ← Exact.Certificate.CompactStream.readNat
  return ⟨r,a,b,c,u*scale,v*scale,w*scale⟩

def unpackScaledCS (payload : Exact.Certificate.CompactStream.Payload) : List Price :=
  (Exact.Certificate.CompactStream.parse payload (Exact.Certificate.CompactStream.readList readScaledCS)).getD []

def Price.extra (p : Price) : Energy.Schur.Exact.HermitianSchur.Terms 57 :=
  [(8*(p.u:ℚ),.rod (Fin.last 56) (shell p.ring.k p.a).castSucc),
   (8*(p.v:ℚ),.rod (Fin.last 56) (shell p.ring.k p.b).castSucc),
   (8*(p.w:ℚ),.rod (Fin.last 56) (shell p.ring.k p.c).castSucc)]

def Price.terms (p : Price) : Energy.Schur.Exact.HermitianSchur.Terms 57 :=
  Energy.Schur.SharedSchurKernel.relabel Fin.castSucc (systemTerms p.ring.system) ++ p.extra

def Price.budget (p : Price) : ℚ := max 0 p.ring.budget + p.u + p.v + p.w

structure Conditions (p : Price) : Prop where
  small : p.ring.k ≤ 12
  total : (digits p.ring.k p.ring.code).sum=16
  face : p.a < p.b ∧ p.b < p.c ∧ p.c < p.ring.k
  lengths : p.ring.rodPrices.length = 48+3*p.ring.k
  prices : (p.ring.rodPrices.drop 32).all (fun x => decide (0≤x)) = true
  pins : p.ring.diagonals.length = 16
  margin : radiusCap^2*p.budget + p.ring.diagBudget < (den:ℚ)*jointFloor

instance (p : Price) : Decidable (Conditions p) :=
  decidable_of_iff (p.ring.k ≤ 12 ∧
      (digits p.ring.k p.ring.code).sum=16 ∧
      (p.a < p.b ∧ p.b < p.c ∧ p.c < p.ring.k) ∧
      p.ring.rodPrices.length = 48+3*p.ring.k ∧
      (p.ring.rodPrices.drop 32).all (fun x => decide (0≤x)) = true ∧
      p.ring.diagonals.length = 16 ∧
      radiusCap^2*p.budget + p.ring.diagBudget < (den:ℚ)*jointFloor)
    ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ => ⟨h0, h1, h2, h3, h4, h5, h6⟩, fun h => ⟨h.small, h.total, h.face, h.lengths, h.prices, h.pins, h.margin⟩⟩

@[no_expose] def check (p : Price) : Bool :=
  decide (Conditions p) && Energy.Schur.Exact.HermitianSchur.check (Energy.Schur.SharedSchurKernel.relabel Fin.rev p.terms)

theorem conditions {p : Price} (ok : check p=true) : Conditions p := by
  unfold check at ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

noncomputable section
variable (p : Price) (z : Site → Point) (x : Point)

def Price.cost : ℝ :=
  8*(p.u:ℝ)*sqDist x (z (shell p.ring.k p.a)) +
  8*(p.v:ℝ)*sqDist x (z (shell p.ring.k p.b)) +
  8*(p.w:ℝ)*sqDist x (z (shell p.ring.k p.c))

theorem schur (ok : check p=true) :
    8*(den:ℝ)*jointEnergy z ≤ shapeEnergy p.ring z + anchorBill p.ring z + p.cost z x := by
  let y : Fin 57 → Point := Fin.lastCases x z
  unfold check at ok
  have h := Energy.Schur.Exact.HermitianSchur.check_sound _ (Bool.and_eq_true_iff.mp ok).2 (y ∘ Fin.rev)
  have cancel : (y ∘ Fin.rev) ∘ Fin.rev = y := by funext i; simp [Function.comp_def]
  have initial : y ∘ Fin.castSucc = z := by
    funext i
    change Fin.lastCases x z i.castSucc = z i
    exact Fin.lastCases_castSucc i
  rw [Energy.Schur.SharedSchurKernel.eval_relabel, cancel, Price.terms, Energy.Schur.SharedSchurKernel.eval_append,
    Energy.Schur.SharedSchurKernel.eval_relabel, initial, eval_system] at h
  have extra : Energy.Schur.Exact.HermitianSchur.eval y p.extra = p.cost z x := by
    have last : Fin.lastCases x z (56 : Fin 57) = x := by
      change Fin.lastCases x z (Fin.last 56) = x
      exact Fin.lastCases_last
    simp [Price.extra, Price.cost, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, y, last, add_assoc]
  rw [extra] at h
  simp only [Individual.Row.system,List.map_append,List.sum_append] at h
  unfold shapeEnergy anchorBill jointEnergy lengthEnergy atomEnergy
  norm_num [den] at h ⊢
  linarith only [h]

end
end DiskCovering.N30.Lower.B16.SingleCap
