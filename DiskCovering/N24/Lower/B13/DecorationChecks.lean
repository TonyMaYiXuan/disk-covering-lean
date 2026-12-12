module

public import DiskCovering.N24.Lower.B13.CoreDirectory
public import DiskCovering.N24.Lower.B13.DualShapes
public import DiskCovering.N24.Lower.B13.DecorationData

@[expose] public section

namespace DiskCovering.N24.Lower.B13.DecorationChecks
open DiskCovering.N24.Lower.B13.CoreDirectory
open scoped BigOperators

abbrev Shape := Finset (Finset (Fin 11))
def hits (G : Shape) (v : Fin 11) := (G.filter (fun f=>v∈f)).card
def degree (a b v : Fin 11) := if v=a ∨ v=b then 5 else 6
def guess (G : Shape) (a b : Fin 11) (v : Fin 9) :=
  degree a b (Fin.castAdd 2 v)-hits G (Fin.castAdd 2 v)-2
def feasible (G : Shape) (a b : Fin 11) : Prop :=
  a<b ∧ (∀ f∈G,¬(a∈f ∧ b∈f)) ∧
  (∀ v : Fin 2,hits G (Fin.natAdd 9 v)=degree a b (Fin.natAdd 9 v)) ∧
  (∀ v : Fin 9,hits G (Fin.castAdd 2 v)+2+guess G a b v=degree a b (Fin.castAdd 2 v)) ∧
  (∀ v,guess G a b v≤2) ∧ (∑ v,guess G a b v)=13 ∧
  8≤(Finset.univ.filter (fun v=>0<guess G a b v)).card

instance (G : Shape) (a b : Fin 11) : Decidable (feasible G a b) := by unfold feasible; infer_instance

def shellAct (t : Fin 36) (i : Fin 9) : Fin 9 :=
  ⟨(t.val/2%9+(if t.val/18=0 then i.val else 9-i.val))%9,Nat.mod_lt _ (by decide)⟩

theorem act_shell (t : Fin 36) (i : Fin 9) : act t (Fin.castAdd 2 i)=Fin.castAdd 2 (shellAct t i) := by
  apply Fin.ext
  simp only [act,Fin.val_castAdd,dite_eq_left i.isLt,shellAct]

theorem act_injective (t : Fin 36) : Function.Injective (act t) := by
  intro a b eq
  have e:=congrArg Fin.val eq
  apply Fin.ext
  have aw:=a.isLt
  have bw:=b.isLt
  have sw : t.val/2%9<9 := Nat.mod_lt _ (by decide)
  have value (v : Fin 11) : (act t v).val =
      if v.val < 9 then (t.val / 2 % 9 + (if t.val / 18 = 0 then v.val else 9 - v.val)) % 9
      else if t.val % 2 = 0 then v.val else 19 - v.val := by
    by_cases h : v.val < 9
    · simp only [act, dite_eq_left h, ite_eq_left h]
    · by_cases parity : t.val % 2 = 0 <;> simp [act, h, parity]
  rw [value a, value b] at e
  split_ifs at e <;> omega

theorem shell_injective (t : Fin 36) : Function.Injective (shellAct t) := by
  intro a b eq
  have joined:=((act_shell t a).trans (congrArg (Fin.castAdd 2) eq)).trans (act_shell t b).symm
  have h := congrArg Fin.val (act_injective t joined)
  exact Fin.ext h

def «matches» (G : Shape) (a b : Fin 11) (r : Fin 14) (t : Fin 36) : Prop :=
  G=(DiskCovering.N24.Lower.B13.DualShapes.central r).image (fun f=>f.image (act t)) ∧
    ∀ i : Fin 9,guess G a b (shellAct t i)=DiskCovering.N24.Lower.B13.DualShapes.fan r i

instance (G : Shape) (a b : Fin 11) (r : Fin 14) (t : Fin 36) : Decidable («matches» G a b r t) := by
  unfold «matches»; infer_instance

def matchRoute (routes : Array Int) (id : ℕ) (G : Shape) (a b : Fin 11) : Bool :=
  match routes.binSearch (Int.ofNat (1024 * id)) (fun x y => decide (x.toNat / 1024 < y.toNat / 1024)) with
  | none => false
  | some result =>
    let code := result.toNat % 1024
    if h : code / 36 < 14 then
      decide («matches» G a b ⟨code / 36, h⟩ ⟨code % 36, Nat.mod_lt _ (by decide)⟩)
    else false

private theorem matchRoute_sound (routes : Array Int) (id : ℕ) (G : Shape) (a b : Fin 11)
    (checked : matchRoute routes id G a b = true) : ∃ r t, «matches» G a b r t := by
  unfold matchRoute at checked
  split at checked
  · contradiction
  · dsimp only at checked
    split at checked
    · rw [decide_eq_true_eq] at checked
      exact ⟨_, _, checked⟩
    · contradiction

def atPair (k : Fin 1728) (G : Shape) (a b : Fin 11) : Bool :=
  if feasible G a b then matchRoute DiskCovering.N24.Lower.B13.DecorationData.routes ((11 * k.val + a.val) * 11 + b.val) G a b
  else true

def tested (k : Fin 1728) : Bool :=
  let G:=shapeAt k
  (List.finRange 11).all (fun a=>(List.finRange 11).all (atPair k G a))
def testedAt (n : ℕ) : Bool := if h : n<1728 then tested ⟨n,h⟩ else false

theorem sound {k : Fin 1728} (test : tested k=true) (a b : Fin 11)
    (ok : feasible (shapeAt k) a b) : ∃ r t,«matches» (shapeAt k) a b r t := by
  unfold tested at test
  have row := List.all_eq_true.mp test a (List.mem_finRange a)
  have checked := List.all_eq_true.mp row b (List.mem_finRange b)
  unfold atPair at checked
  rw [ite_eq_left ok] at checked
  exact matchRoute_sound _ _ _ _ _ checked
end DiskCovering.N24.Lower.B13.DecorationChecks
