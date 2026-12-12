module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A light check of the retained B14 cap-free annulus source rows.

The only finite parameter space is the original seven fan lengths. Their
sum fixes the seventh entry, so the completeness gate has six base-three
digits. Its 14 dihedral actions are explicit. It does not enumerate planar
graphs, positions, stresses, matrices, or new certificates.

Every accepted row is checked face by face against the physical annulus
formula. No claim that a source has a matching fan word is used as a
substitute for checking its actual original-label face triples.
-/
namespace DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
open scoped BigOperators


abbrev Fan := Fin 7 → ℕ

def «prefix» (f : Fan) (i : Fin 7) : ℕ := ∑ j : Fin 7, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0 = 0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 6) :
    «prefix» f i.succ = «prefix» f i.castSucc+f i.castSucc := by
  fin_cases i <;> simp [«prefix»,Fin.sum_univ_succ] <;> omega

inductive Role
  | fan : Fin 7 → ℕ → Role
  | rim : Fin 7 → Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) : Role → Prop
  | .fan i k => k < f i
  | .rim _ => True

instance (f : Fan) (r : Role) : Decidable (r.Valid f) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role :=
  (List.finRange 7).flatMap fun i =>
    (List.range (f i)).map (Role.fan i) ++ [.rim i]

theorem role_valid_of_mem {f : Fan} {r : Role} (h : r ∈ roles f) : r.Valid f := by
  obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact List.mem_range.mp hk
  · have he : r = Role.rim i := List.mem_singleton.mp hr
    rw [he]
    trivial

def Role.face (f : Fan) : Role → Face
  | .fan i k => (14+i.val,(«prefix» f i+k)%14,(«prefix» f i+k+1)%14)
  | .rim i => (14+i.val,14+(i.val+1)%7,(«prefix» f i+f i)%14)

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

def Symmetry.boundaryShift (a : Symmetry) (f : Fan) : Fin 14 :=
  ⟨(«prefix» f a.shift + if a.reversed then f a.shift else 0)%14,
    Nat.mod_lt _ (by decide)⟩

def outerMap (b : Fin 14) (reversed : Bool) (j : ℕ) : ℕ :=
  if reversed then (b.val+14-j)%14 else (b.val+j)%14

def Symmetry.label (a : Symmetry) (f : Fan) (v : ℕ) : ℕ :=
  if h : v<14 then outerMap (a.boundaryShift f) a.reversed v
  else if h : v<21 then 14+(a.rim ⟨v-14,by omega⟩).val
  else 21

def Symmetry.face (a : Symmetry) (f : Fan) (t : Face) : Face :=
  (a.label f t.1,a.label f t.2.1,a.label f t.2.2)

def symmetries : List Symmetry :=
  (List.finRange 7).flatMap (fun i => [⟨i,false⟩,⟨i,true⟩])

def wordCode (f : List ℕ) : ℕ := f.foldl (fun q i => 5*q+i) 0

def selectSymmetry (f : Fan) : Symmetry :=
  symmetries.foldl (fun a b => if wordCode (b.word f)<wordCode (a.word f) then b else a)
    ⟨0,false⟩

def matchCheck (f : Fan) (a : Symmetry) (s : Source) : Bool :=
  decide (s.section = 0 ∧ s.boundary = 14 ∧
    s.centers = 21 ∧ s.fans = a.word f) &&
  s.faces.all (fun t => decide (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers) &&
    (roles f).any (fun r => decide (normalizeFace (a.face f t) = normalizeFace (r.face f))))

structure Matching (f : Fan) (a : Symmetry) (s : Source) : Prop where
  boundary : s.boundary = 14
  centers : s.centers = 21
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

def Admissible (f : Fan) : Prop :=
  (∑ i, f i)=14 ∧ (∀ i, 1≤f i ∧ f i≤3)
instance (f : Fan) : Decidable (Admissible f) := by unfold Admissible; infer_instance

def uniform (f : Fan) : Bool := decide (∀ i,f i=2)

/-- The original unsafe DBM words are kept as unresolved alternatives.
They are not included in the certified directory and are never used as
an exclusion theorem. This list records the audit result, not a gate. -/
def unclosedWords : List (List ℕ) := [[1, 1, 1, 2, 3, 3, 3], [1, 1, 1, 3, 2, 3, 3], [1, 1, 2, 1, 3, 3, 3], [1, 1, 2, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3, 2], [1, 1, 2, 3, 1, 3, 3], [1, 1, 2, 3, 3, 1, 3], [1, 1, 3, 1, 2, 3, 3], [1, 1, 3, 2, 1, 3, 3], [1, 2, 1, 2, 2, 3, 3], [1, 2, 1, 2, 3, 3, 2], [1, 2, 1, 3, 1, 3, 3], [1, 2, 2, 1, 2, 3, 3], [1, 2, 2, 2, 1, 3, 3]]

def unresolved (f : Fan) : Bool := decide ((selectSymmetry f).word f∈unclosedWords)
def matched (f : Fan) : Bool :=
  DiskCovering.N23.Lower.Residual.Directory.sources.any (matchCheck f (selectSymmetry f))

/-- Six choices in {1,2,3}; the seventh is determined by the sum. -/
def complete (a : Fin 6 → Fin 3) (i : Fin 7) : ℕ :=
  if h : i.val<6 then (a ⟨i.val,h⟩).val+1 else 14-∑ j, ((a j).val+1)

theorem complete_of_admissible (f : Fan) (h : Admissible f) :
    ∃ a : Fin 6 → Fin 3, complete a = f := by
  let a : Fin 6 → Fin 3 := fun i => ⟨f i.castSucc-1,by have hi := h.2 i.castSucc; omega⟩
  refine ⟨a,?_⟩
  funext i
  have hs := h.1
  have hb := h.2
  fin_cases i <;> simp [complete,a,Fin.sum_univ_succ] at hs ⊢ <;>
    have h0:=hb 0 <;> have h1:=hb 1 <;> have h2:=hb 2 <;>
    have h3:=hb 3 <;> have h4:=hb 4 <;> have h5:=hb 5 <;>
    have h6:=hb 6 <;> omega

def completenessCheck : Bool := decide (∀ a : Fin 6 → Fin 3,
  Admissible (complete a) →
    uniform (complete a) || unresolved (complete a) || matched (complete a) = true)

theorem completeness_checked : completenessCheck = true := by native_decide

theorem classification (f : Fan) (hf : Admissible f) :
    (∀ i,f i=2) ∨ (selectSymmetry f).word f∈unclosedWords ∨
      ∃ s∈DiskCovering.N23.Lower.Residual.Directory.sources, Matching f (selectSymmetry f) s := by
  obtain ⟨a,ha⟩ := complete_of_admissible f hf
  have checked := completeness_checked
  unfold completenessCheck at checked
  have complete_checked : ∀ a, Admissible (complete a) →
      (uniform (complete a) || unresolved (complete a) || matched (complete a)) = true :=
    of_decide_eq_true checked
  have h := complete_checked a
  rw [ha] at h
  have hc := h hf
  simp only [Bool.or_eq_true_iff] at hc
  rcases hc with (hc | hc) | hc
  · exact Or.inl (of_decide_eq_true hc)
  · exact Or.inr (Or.inl (of_decide_eq_true hc))
  · obtain ⟨s,hs,hmatch⟩ := List.any_eq_true.mp hc
    exact Or.inr (Or.inr ⟨s,hs,matchCheck_sound hmatch⟩)

def advance (first : Fin 14) (j : ℕ) : Fin 14 :=
  ⟨(first.val+j)%14,Nat.mod_lt _ (by decide)⟩

theorem bad_source_rejected : matchCheck (fun _ => 2) ⟨0,false⟩
    ⟨0,0,14,21,[2,2,2,2,2,2,2],0,[(0,0,0)]⟩ = false := by native_decide

end DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
