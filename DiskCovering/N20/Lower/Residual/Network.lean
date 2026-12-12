module

public import DiskCovering.N20.Lower.Classification.LiteralTransport
public import DiskCovering.N20.Lower.Residual.ArcCaps
public import DiskCovering.N20.Lower.Residual.Domain

@[expose] public section

/-! Physical binding of a force leaf to the same actual network realization.
The finite checks inspect every rod endpoint; a matching graph label alone
is not treated as a geometric identification. -/

namespace DiskCovering.N20.Lower.Residual.Forest
open Geometry.Basic (dot length length_le_of_sq_le vsub)

open Classification.LiteralTransport Geometry.UnitDiskVoronoi

def flatten {m B F : ℕ} {G : Network m B F} {r : ℝ}
    (x : Realization G r) (v : ℕ) : Point :=
  if hA : v < B then x.anchor ⟨v, hA⟩
  else if hC : v < B+m then x.center ⟨v-B, by omega⟩
  else if hF : v < B+m+F then x.witness ⟨v-B-m, by omega⟩
  else (0,0)

theorem flatten_anchor {m B F : ℕ} {G : Network m B F} {r : ℝ}
    (x : Realization G r) (i : Fin B) : flatten x i.val = x.anchor i := by
  simp [flatten, i.isLt]

theorem flatten_center {m B F : ℕ} {G : Network m B F} {r : ℝ}
    (x : Realization G r) (i : Fin m) : flatten x (B+i.val) = x.center i := by
  have hn : ¬ B+i.val < B := by omega
  have hc : B+i.val < B+m := by omega
  have hi : B+i.val-B = i.val := by omega
  simp [flatten, hn, hc, hi]

theorem flatten_witness {m B F : ℕ} {G : Network m B F} {r : ℝ}
    (x : Realization G r) (i : Fin F) : flatten x (B+m+i.val) = x.witness i := by
  have hn : ¬ B+m+i.val < B := by omega
  have hc : ¬ B+m+i.val < B+m := by omega
  have hf : B+m+i.val < B+m+F := by omega
  have hi : B+m+i.val-B-m = i.val := by omega
  simp [flatten, hn, hc, hf, hi]

def RodBinding {m B F : ℕ} (G : Network m B F) (e : RodForce) : Prop :=
  (∃ i : Fin B, e.source = i.val ∧ e.target = B+(G.owner i).val) ∨
  (∃ i : Fin B, e.source = i.val ∧
    e.target = B+(G.owner (finRotate B i)).val) ∨
  (∃ f : Fin F, ∃ j : Fin 3, e.source = B+m+f.val ∧
    e.target = B+(G.face f j).val)

instance {m B F : ℕ} (G : Network m B F) (e : RodForce) :
    Decidable (RodBinding G e) := by unfold RodBinding; infer_instance

def rodsCheck {m B F : ℕ} (G : Network m B F) (c : ForceCertificate) : Bool :=
  c.rods.all (fun e => decide (RodBinding G e))

theorem rodsCheck_sound {m B F : ℕ} {G : Network m B F}
    {c : ForceCertificate} (hc : rodsCheck G c = true)
    {r : ℝ} (x : Realization G r) (hr : 0 ≤ r) :
    ∀ e ∈ c.rods, length (vsub (flatten x e.source) (flatten x e.target)) ≤ r := by
  have he : ∀ e ∈ c.rods, RodBinding G e := by
    simpa only [rodsCheck, List.all_eq_true, decide_eq_true_eq] using hc
  intro e hem
  apply length_le_of_sq_le hr
  rcases he e hem with ⟨i,hs,ht⟩ | ⟨i,hs,ht⟩ | ⟨f,j,hs,ht⟩
  · rw [hs, ht, flatten_anchor, flatten_center]
    exact x.left_rod i
  · rw [hs, ht, flatten_anchor, flatten_center]
    exact x.right_rod i
  · rw [hs, ht, flatten_witness, flatten_center]
    exact x.face_rod f j

def capsCheck {n : ℕ} (c : ForceCertificate) (b : AngleBox n) : Bool :=
  if h : c.caps.length = n then
    decide (∀ i : Fin c.caps.length, arcCheck (c.caps.get i) (b (Fin.cast h i)) = true)
  else false

theorem capsCheck_sound {n : ℕ} {c : ForceCertificate} {b : AngleBox n}
    (hc : capsCheck c b = true) :
    ∃ h : c.caps.length = n,
      ∀ i : Fin c.caps.length, arcCheck (c.caps.get i) (b (Fin.cast h i)) = true := by
  unfold capsCheck at hc
  split at hc
  · rename_i h
    exact ⟨h, of_decide_eq_true hc⟩
  · simp at hc

def directLeafCheck {n F : ℕ} (G : Network 20 (n+1) F)
    (c : ForceCertificate) (b : AngleBox n) : Bool :=
  c.check && decide (c.boundary = n+1) && rodsCheck G c && capsCheck c b

theorem directLeaf_sound {n F : ℕ} (G : Network 20 (n+1) F)
    (c : ForceCertificate) (b : AngleBox n)
    (hc : directLeafCheck G c b = true)
    {r : ℝ} (x : Realization G r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hu : InBox b u) : False := by
  have hchecks : c.check = true ∧ c.boundary = n+1 ∧
      rodsCheck G c = true ∧ capsCheck c b = true := by
    simpa only [directLeafCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  obtain ⟨hlen,hcaps⟩ := capsCheck_sound hchecks.2.2.2
  have hz0 : flatten x 0 = (1,0) := by
    simpa using (flatten_anchor x (0 : Fin (n+1))).trans hbase
  have hpoint (i : Fin c.caps.length) :
      flatten x (i.val+1) = boundaryPoint (u (Fin.cast hlen i)) := by
    have hidx : (Fin.cast hlen i).succ.val = i.val+1 := rfl
    rw [← hidx, flatten_anchor, hangle]
  have hunit (i : Fin c.caps.length) : length (flatten x (i.val+1)) = 1 := by
    rw [hpoint, length, boundaryPoint_sqNorm]
    norm_num
  have hcap (i : Fin c.caps.length) :
      ((c.caps.get i).offset : ℝ) ≤
        1000 * dot (c.caps.get i).normal.real (flatten x (i.val+1)) := by
    rw [hpoint]
    exact arcCheck_sound _ _ _ (hcaps i) (hu (Fin.cast hlen i))
  have hrods := rodsCheck_sound hchecks.2.2.1 x hr
  exact c.excludes (c.valid_of_check hchecks.1) (flatten x) hz0 hunit hcap
    (fun e he => (hrods e he).trans hrU)

end DiskCovering.N20.Lower.Residual.Forest
