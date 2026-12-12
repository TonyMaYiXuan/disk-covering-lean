module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A light check of the retained B15 seven-wheel source rows.

The only finite parameter space is the original seven fan lengths. Their
sum fixes the seventh entry, so the completeness gate has six base-five
digits. Its 14 dihedral actions are explicit. It does not enumerate planar
graphs, positions, stresses, matrices, or new certificates.

Every accepted row is checked face by face against the full physical wheel
formula. No claim that a source has a matching fan word is used as a
substitute for checking its actual original-label face triples.
-/
namespace DiskCovering.N23.Lower.Candidate.WheelCatalogue
open scoped BigOperators
open DiskCovering.N23.Lower.Residual

abbrev Fan := Fin 7 → ℕ

def «prefix» (f : Fan) (i : Fin 7) : ℕ := ∑ j : Fin 7, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0 = 0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 6) :
    «prefix» f i.succ = «prefix» f i.castSucc+f i.castSucc := by
  fin_cases i <;> simp [«prefix»,Fin.sum_univ_succ] <;> omega

inductive Role
  | fan : Fin 7 → ℕ → Role
  | rim : Fin 7 → Role
  | wheel : Fin 7 → Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) : Role → Prop
  | .fan i k => k < f i
  | .rim _ => True
  | .wheel _ => True

instance (f : Fan) (r : Role) : Decidable (r.Valid f) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role :=
  (List.finRange 7).flatMap fun i =>
    (List.range (f i)).map (Role.fan i) ++ [.rim i,.wheel i]

theorem role_valid_of_mem {f : Fan} {r : Role} (h : r ∈ roles f) : r.Valid f := by
  obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact List.mem_range.mp hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> trivial

def Role.face (f : Fan) : Role → Face
  | .fan i k => (15+i.val,(«prefix» f i+k)%15,(«prefix» f i+k+1)%15)
  | .rim i => (15+i.val,15+(i.val+1)%7,(«prefix» f i+f i)%15)
  | .wheel i => (22,15+i.val,15+(i.val+1)%7)

def vertices (t : Face) : Finset ℕ := {t.1,t.2.1,t.2.2}

theorem normalize_vertices (t : Face) : vertices (normalizeFace t) = vertices t := by
  rcases t with ⟨a,b,c⟩
  ext v
  simp only [vertices,normalizeFace,Finset.mem_insert,Finset.mem_singleton,min_def,max_def]
  split_ifs <;> omega

structure Symmetry where
  shift : Fin 7
  reversed : Bool
  deriving DecidableEq, Repr

def Symmetry.rim (a : Symmetry) (i : Fin 7) : Fin 7 :=
  if a.reversed then ⟨(a.shift.val+7-i.val)%7,Nat.mod_lt _ (by decide)⟩
  else ⟨(a.shift.val+i.val)%7,Nat.mod_lt _ (by decide)⟩

def Symmetry.word (a : Symmetry) (f : Fan) : List ℕ := List.ofFn (fun i => f (a.rim i))

def Symmetry.boundaryShift (a : Symmetry) (f : Fan) : Fin 15 :=
  ⟨(«prefix» f a.shift + if a.reversed then f a.shift else 0)%15,
    Nat.mod_lt _ (by decide)⟩

def outerMap (b : Fin 15) (reversed : Bool) (j : ℕ) : ℕ :=
  if reversed then (b.val+15-j)%15 else (b.val+j)%15

def Symmetry.label (a : Symmetry) (f : Fan) (v : ℕ) : ℕ :=
  if h : v<15 then outerMap (a.boundaryShift f) a.reversed v
  else if h : v<22 then 15+(a.rim ⟨v-15,by omega⟩).val
  else 22

def Symmetry.face (a : Symmetry) (f : Fan) (t : Face) : Face :=
  (a.label f t.1,a.label f t.2.1,a.label f t.2.2)

def symmetries : List Symmetry :=
  (List.finRange 7).flatMap (fun i => [⟨i,false⟩,⟨i,true⟩])

def wordCode (f : List ℕ) : ℕ := f.foldl (fun q i => 5*q+i) 0

def selectSymmetry (f : Fan) : Symmetry :=
  symmetries.foldl (fun a b => if wordCode (b.word f)<wordCode (a.word f) then b else a)
    ⟨0,false⟩

def matchCheck (f : Fan) (a : Symmetry) (s : Source) : Bool :=
  decide ((s.section = 3 ∨ s.section = 4) ∧ s.boundary = 15 ∧
    (s.centers = 22 ∨ s.centers = 23) ∧ s.fans = a.word f) &&
  s.faces.all (fun t => decide (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers) &&
    (roles f).any (fun r => decide (normalizeFace (a.face f t) = normalizeFace (r.face f))))

structure Matching (f : Fan) (a : Symmetry) (s : Source) : Prop where
  boundary : s.boundary = 15
  centers : s.centers = 22 ∨ s.centers = 23
  face : ∀ t ∈ s.faces,
    t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧
      ∃ r : Role, r.Valid f ∧ vertices (a.face f t) = vertices (r.face f)

theorem matchCheck_sound {f : Fan} {a : Symmetry} {s : Source}
    (h : matchCheck f a s = true) : Matching f a s := by
  rw [matchCheck,Bool.and_eq_true_iff] at h
  obtain ⟨_,hb,hc,_⟩ := of_decide_eq_true h.1
  refine ⟨hb,hc,?_⟩
  intro t ht
  have hf := List.all_eq_true.mp h.2 t ht
  rw [Bool.and_eq_true_iff] at hf
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hf.1
  obtain ⟨r,hr,hmatch⟩ := List.any_eq_true.mp hf.2
  have he := congrArg vertices (of_decide_eq_true hmatch)
  rw [normalize_vertices,normalize_vertices] at he
  exact ⟨ha,hb,hc,r,role_valid_of_mem hr,he⟩

def zeroCount (f : Fan) : ℕ := ((Finset.univ : Finset (Fin 7)).filter (fun i => f i=0)).card
def fourCount (f : Fan) : ℕ := ((Finset.univ : Finset (Fin 7)).filter (fun i => f i=4)).card

def Admissible (f : Fan) : Prop :=
  (∑ i, f i)=15 ∧ (∀ i, f i≤4) ∧ fourCount f≤1 ∧ zeroCount f≤2 ∧
    ∀ i, f i=0 → f (finRotate 7 i)≠0
instance (f : Fan) : Decidable (Admissible f) := by unfold Admissible; infer_instance

def candidate (f : Fan) : Bool := decide (∀ i,2≤f i)
def matched (f : Fan) : Bool :=
  Residual.Directory.sources.any (matchCheck f (selectSymmetry f))

/-- The sum fixes the seventh fan, retaining six bounded integer choices. -/
def complete (a : Fin 6 → Fin 5) (i : Fin 7) : ℕ :=
  if h : i.val<6 then (a ⟨i.val,h⟩).val else 15-∑ j, (a j).val

theorem complete_of_admissible (f : Fan) (h : Admissible f) :
    ∃ a : Fin 6 → Fin 5, complete a = f := by
  let a : Fin 6 → Fin 5 := fun i => ⟨f i.castSucc,by have hi := h.2.1 i.castSucc; omega⟩
  refine ⟨a,?_⟩
  funext i
  have hs := h.1
  fin_cases i <;> simp [complete,a,Fin.sum_univ_succ] at hs ⊢; omega

def completenessCheck : Bool := decide (∀ a : Fin 6 → Fin 5,
  Admissible (complete a) → (candidate (complete a) || matched (complete a)) = true)

theorem completeness_checked : completenessCheck = true := by native_decide

theorem classification (f : Fan) (hf : Admissible f) :
    (∀ i,2≤f i) ∨ ∃ s ∈ Residual.Directory.sources, Matching f (selectSymmetry f) s := by
  obtain ⟨a,ha⟩ := complete_of_admissible f hf
  have checked := completeness_checked
  unfold completenessCheck at checked
  have complete_checked : ∀ a, Admissible (complete a) →
      (candidate (complete a) || matched (complete a)) = true :=
    of_decide_eq_true checked
  have h := complete_checked a
  rw [ha] at h
  have hc := h hf
  rw [Bool.or_eq_true_iff] at hc
  rcases hc with hc | hc
  · exact Or.inl (of_decide_eq_true hc)
  · rw [matched] at hc
    obtain ⟨s,hs,hmatch⟩ := List.any_eq_true.mp hc
    exact Or.inr ⟨s,hs,matchCheck_sound hmatch⟩

theorem bad_source_rejected : matchCheck (fun _ => 2) ⟨0,false⟩
    ⟨3,0,15,22,[2,2,2,2,2,2,2],0,[(0,0,0)]⟩ = false := by native_decide

end DiskCovering.N23.Lower.Candidate.WheelCatalogue
