module

public import DiskCovering.N23.Lower.Certificates.Source
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Finite face identities for an original cap-free fourteen-owner,
eight-shallow annulus. The mask records adjacency to the one actual root.
The two triangles at an isolated nonneighbor are retained separately.
All tests use lists or fixed finite index types. -/
namespace DiskCovering.N23.Lower.Residual.R1.UncappedModel

open scoped BigOperators

abbrev Fan := Fin 8 → ℕ
abbrev RootMask := Fin 8 → Bool
abbrev Face := ℕ × ℕ × ℕ

def «prefix» (f : Fan) (i : Fin 8) : ℕ := ∑ j : Fin 8, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0 = 0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 7) :
    «prefix» f i.succ = «prefix» f i.castSucc + f i.castSucc := by
  fin_cases i <;> simp [«prefix», Fin.sum_univ_succ] <;> omega

inductive Role
  | fan : Fin 8 → ℕ → Role
  | rim : Fin 8 → Role
  | root : Fin 8 → Role
  | ear : Fin 8 → Role
  | bridge : Fin 8 → Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) (root : RootMask) : Role → Prop
  | .fan i k => k < f i
  | .rim _ => True
  | .root i => root i = true ∧ root (finRotate 8 i) = true
  | .ear i => root i = false ∧ root ((finRotate 8).symm i) = true ∧
      root (finRotate 8 i) = true
  | .bridge i => root i = false ∧ root ((finRotate 8).symm i) = true ∧
      root (finRotate 8 i) = true

instance (f : Fan) (root : RootMask) (r : Role) : Decidable (r.Valid f root) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role :=
  (List.finRange 8).flatMap fun i =>
    (List.range (f i)).map (Role.fan i) ++ [.rim i, .root i, .ear i, .bridge i]

def Role.face (f : Fan) : Role → Face
  | .fan i k => (14 + i.val, («prefix» f i + k) % 14, («prefix» f i + k + 1) % 14)
  | .rim i => (14 + i.val, 14 + (finRotate 8 i).val, («prefix» f i + f i) % 14)
  | .root i => (22, 14 + i.val, 14 + (finRotate 8 i).val)
  | .ear i => (14 + ((finRotate 8).symm i).val, 14 + i.val, 14 + (finRotate 8 i).val)
  | .bridge i => (22, 14 + ((finRotate 8).symm i).val, 14 + (finRotate 8 i).val)

def vertices (t : Face) : Finset ℕ := {t.1, t.2.1, t.2.2}

def normalize (t : Face) : Face :=
  let lo := min t.1 (min t.2.1 t.2.2)
  let hi := max t.1 (max t.2.1 t.2.2)
  (lo, t.1 + t.2.1 + t.2.2 - lo - hi, hi)

theorem normalize_vertices (t : Face) : vertices (normalize t) = vertices t := by
  rcases t with ⟨a, b, c⟩
  ext v
  simp only [vertices, normalize, Finset.mem_insert, Finset.mem_singleton, min_def, max_def]
  split_ifs <;> omega

structure Symmetry where
  shift : Fin 8
  reversed : Bool
  deriving DecidableEq, Repr

def Symmetry.rim (a : Symmetry) (i : Fin 8) : Fin 8 :=
  if a.reversed then ⟨(a.shift.val + 8 - i.val) % 8, Nat.mod_lt _ (by decide)⟩
  else ⟨(a.shift.val + i.val) % 8, Nat.mod_lt _ (by decide)⟩

def Symmetry.word (a : Symmetry) (f : Fan) : List ℕ := List.ofFn (fun i => f (a.rim i))

def Symmetry.boundaryShift (a : Symmetry) (f : Fan) : Fin 14 :=
  ⟨(«prefix» f a.shift + if a.reversed then f a.shift else 0) % 14,
    Nat.mod_lt _ (by decide)⟩

def outerMap (b : Fin 14) (reversed : Bool) (j : ℕ) : ℕ :=
  if reversed then (b.val + 14 - j) % 14 else (b.val + j) % 14

def Symmetry.label (a : Symmetry) (f : Fan) (v : ℕ) : ℕ :=
  if h : v < 14 then outerMap (a.boundaryShift f) a.reversed v
  else if h : v < 22 then 14 + (a.rim ⟨v - 14, by omega⟩).val
  else 22

def Symmetry.face (a : Symmetry) (f : Fan) (t : Face) : Face :=
  (a.label f t.1, a.label f t.2.1, a.label f t.2.2)

def symmetries : List Symmetry :=
  (List.finRange 8).flatMap (fun i => [⟨i, false⟩, ⟨i, true⟩])

def matchCheck (f : Fan) (root : RootMask) (a : Symmetry)
    (s : Certificates.AreaCertificate.Source) : Bool :=
  decide (s.boundary = 14 ∧ (s.centers = 22 ∨ s.centers = 23)) &&
  s.faces.all (fun t =>
    decide (t.1 < s.centers ∧ t.2.1 < s.centers ∧ t.2.2 < s.centers) &&
    (roles f).any (fun r => decide (r.Valid f root) &&
      decide (normalize (a.face f t) = normalize (r.face f))))

structure Matching (f : Fan) (root : RootMask) (a : Symmetry)
    (s : Certificates.AreaCertificate.Source) : Prop where
  boundary : s.boundary = 14
  centers : s.centers = 22 ∨ s.centers = 23
  face : ∀ t ∈ s.faces,
    t.1 < s.centers ∧ t.2.1 < s.centers ∧ t.2.2 < s.centers ∧
      ∃ r : Role, r.Valid f root ∧ vertices (a.face f t) = vertices (r.face f)

theorem matchCheck_sound {f : Fan} {root : RootMask} {a : Symmetry}
    {s : Certificates.AreaCertificate.Source} (h : matchCheck f root a s = true) :
    Matching f root a s := by
  rw [matchCheck, Bool.and_eq_true_iff] at h
  obtain ⟨hb, hc⟩ := of_decide_eq_true h.1
  refine ⟨hb, hc, ?_⟩
  intro t ht
  have hf := List.all_eq_true.mp h.2 t ht
  rw [Bool.and_eq_true_iff] at hf
  obtain ⟨ha, hb, hc⟩ := of_decide_eq_true hf.1
  obtain ⟨r, _, hmatch⟩ := List.any_eq_true.mp hf.2
  rw [Bool.and_eq_true_iff] at hmatch
  have he := congrArg vertices (of_decide_eq_true hmatch.2)
  rw [normalize_vertices, normalize_vertices] at he
  exact ⟨ha, hb, hc, r, of_decide_eq_true hmatch.1, he⟩

def advance (first : Fin 14) (j : ℕ) : Fin 14 :=
  ⟨(first.val + j) % 14, Nat.mod_lt _ (by decide)⟩

end DiskCovering.N23.Lower.Residual.R1.UncappedModel
