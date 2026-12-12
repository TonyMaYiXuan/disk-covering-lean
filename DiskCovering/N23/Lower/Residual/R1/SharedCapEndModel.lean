module

public import DiskCovering.N23.Lower.Certificates.Catalog.SharedCapEnd
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Certificates.Catalog.SharedCapEnd
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Literal incidences of the supplied seventeen one-cap collars. The
only reflection reverses both the eight shallow sites and the fourteen
original owners. The peeled owner is still present in the cap face. -/
namespace DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel

open scoped BigOperators
abbrev Fan := Fin 8 → ℕ
abbrev Face := ℕ × ℕ × ℕ

def «prefix» (f : Fan) (i : Fin 8) : ℕ := ∑ j : Fin 8, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0 = 0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 7) :
    «prefix» f i.succ = «prefix» f i.castSucc + f i.castSucc := by
  fin_cases i <;> simp [«prefix», Fin.sum_univ_succ] <;> omega

def original (j : ℕ) : ℕ := let a := j % 13; if a = 0 then 0 else a + 1

inductive Role
  | fan : Fin 8 → ℕ → Role
  | rim : Fin 8 → Role
  | cap : Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) : Role → Prop
  | .fan i k => k < f i
  | .rim _ => True
  | .cap => True

instance (f : Fan) (r : Role) : Decidable (r.Valid f) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role :=
  ((List.finRange 8).flatMap fun i => (List.range (f i)).map (Role.fan i) ++ [.rim i]) ++ [.cap]

def Role.face (f : Fan) : Role → Face
  | .fan i k => (14 + i.val, original («prefix» f i + k), original («prefix» f i + k + 1))
  | .rim i => (14 + i.val, 14 + (finRotate 8 i).val, original («prefix» f i + f i))
  | .cap => (0, 1, 2)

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

def label (rev : Bool) (v : ℕ) : ℕ :=
  if rev then if v < 14 then (16 - v) % 14
    else if v < 22 then 14 + (8 - (v - 14)) % 8 else v
  else v

theorem label_owner_lt (rev : Bool) (j : Fin 14) : label rev j.val < 14 := by
  cases rev
  · exact j.isLt
  · change (if j.val < 14 then (16-j.val)%14 else
      if j.val < 22 then 14+(8-(j.val-14))%8 else j.val) < 14
    rw [ite_eq_left j.isLt]
    exact Nat.mod_lt _ (by decide)

def faceMap (rev : Bool) (t : Face) : Face := (label rev t.1, label rev t.2.1, label rev t.2.2)

def matchCheck (f : Fan) (rev : Bool) (s : Certificates.AreaCertificate.Source) : Bool :=
  decide (s.boundary = 14 ∧ s.centers = 22) && s.faces.all (fun t =>
    decide (t.1 < s.centers ∧ t.2.1 < s.centers ∧ t.2.2 < s.centers) &&
    (roles f).any (fun r => decide (r.Valid f) &&
      decide (normalize (faceMap rev t) = normalize (r.face f))))

structure Matching (f : Fan) (rev : Bool) (s : Certificates.AreaCertificate.Source) : Prop where
  boundary : s.boundary = 14
  centers : s.centers = 22
  face : ∀ t ∈ s.faces, t.1 < s.centers ∧ t.2.1 < s.centers ∧ t.2.2 < s.centers ∧
    ∃ r : Role, r.Valid f ∧ vertices (faceMap rev t) = vertices (r.face f)

theorem matchCheck_sound {f : Fan} {rev : Bool} {s : Certificates.AreaCertificate.Source}
    (h : matchCheck f rev s = true) : Matching f rev s := by
  rw [matchCheck, Bool.and_eq_true_iff] at h
  obtain ⟨hb, hc⟩ := of_decide_eq_true h.1
  refine ⟨hb, hc, ?_⟩
  intro t ht
  have hh := List.all_eq_true.mp h.2 t ht
  rw [Bool.and_eq_true_iff] at hh
  obtain ⟨ha, hb, hc⟩ := of_decide_eq_true hh.1
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hh.2
  rw [Bool.and_eq_true_iff] at hr
  have he := congrArg vertices (of_decide_eq_true hr.2)
  rw [normalize_vertices, normalize_vertices] at he
  exact ⟨ha, hb, hc, r, of_decide_eq_true hr.1, he⟩

def reflect (rev : Bool) (i : Fin 8) : Fin 8 :=
  if rev then ⟨(8-i.val)%8, Nat.mod_lt _ (by decide)⟩ else i

def zeroIndex (rev : Bool) : Fin 8 := if rev then 7 else 1

def complete (t : Fin 6 → Fin 3) (rev : Bool) (i : Fin 8) : ℕ :=
  let j := reflect rev i
  if h : j.val = 0 then 1 else if h : j.val = 1 then 0
  else (t ⟨j.val-2, by have hj := j.isLt; omega⟩).val+1

def capMeet (f : Fan) : Bool := (List.finRange 8).all (fun i =>
  if f i = 3 then (List.range 4).any (fun k =>
    decide (original («prefix» f i+k) = 0 ∨ original («prefix» f i+k) = 2)) else true)

theorem capMeet_sound_input (f : Fan)
    (h : ∀ i, f i = 3 → ∃ k : Fin 4,
      original («prefix» f i+k.val) = 0 ∨ original («prefix» f i+k.val) = 2) :
    capMeet f = true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases hi : f i = 3
  · rw [ite_eq_left hi]
    obtain ⟨k, hk⟩ := h i hi
    exact List.any_eq_true.mpr ⟨k.val, List.mem_range.mpr k.isLt,
      by simpa only [decide_eq_true_eq] using hk⟩
  · rw [ite_eq_right hi]

def lookup (f : Fan) : Bool := Certificates.Catalog.AreaCertificate.SharedCapEnd.sources.any
  (fun s => matchCheck f false s || matchCheck f true s)

theorem finite_gate : ∀ t : Fin 6 → Fin 3, ∀ rev : Bool,
    (∑ i, complete t rev i) = 13 → capMeet (complete t rev) = true →
      lookup (complete t rev) = true := by
  native_decide

theorem classification (f : Fan) (rev : Bool) (h₀ : f 0 = 1)
    (hz : f (zeroIndex rev) = 0)
    (hb : ∀ i, i ≠ zeroIndex rev → 1 ≤ f i ∧ f i ≤ 3)
    (hs : (∑ i, f i) = 13) (hm : capMeet f = true) :
    ∃ reflection : Bool, ∃ s ∈ Certificates.Catalog.AreaCertificate.SharedCapEnd.sources,
      Matching f reflection s := by
  have hr : ∀ i : Fin 6, reflect rev ⟨i.val+2, by omega⟩ ≠ zeroIndex rev := by
    have h : ∀ (b : Bool) (i : Fin 6), reflect b ⟨i.val+2, Nat.add_lt_add_right i.isLt 2⟩ ≠ zeroIndex b := by
      decide +kernel
    exact h rev
  let t : Fin 6 → Fin 3 := fun i =>
    ⟨f (reflect rev ⟨i.val+2, by omega⟩)-1, by have h := hb _ (hr i); omega⟩
  have he : complete t rev = f := by
    funext i
    have h₂ := hb _ (hr 0)
    have h₃ := hb _ (hr 1)
    have h₄ := hb _ (hr 2)
    have h₅ := hb _ (hr 3)
    have h₆ := hb _ (hr 4)
    have h₇ := hb _ (hr 5)
    cases rev <;> fin_cases i <;>
      simp only [complete, reflect, zeroIndex, t, Bool.false_eq_true,
        ite_false, ite_true, Fin.val_mk] at * <;> norm_num at * <;> omega
  have hg := finite_gate t rev
  rw [he] at hg
  obtain ⟨s, hsource, hm⟩ := List.any_eq_true.mp (hg hs hm)
  rcases Bool.or_eq_true_iff.mp hm with hm | hm
  · exact ⟨false, s, hsource, matchCheck_sound hm⟩
  · exact ⟨true, s, hsource, matchCheck_sound hm⟩

end DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel
