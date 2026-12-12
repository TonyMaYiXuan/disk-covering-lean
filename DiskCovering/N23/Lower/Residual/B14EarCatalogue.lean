module

public import DiskCovering.N23.Lower.Residual.Directory.Data
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Residual.Directory.Data
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! The original single-outer-ear annulus, with its actual distinguished
fan and base offset already fixed. Only reflection remains: the cap is
{0,1,2}, its middle owner is retained, and reflection is j ↦ 2-j on
all fourteen original owners. No geometric or graph search occurs. -/
namespace DiskCovering.N23.Lower.Residual.B14EarCatalogue

open scoped BigOperators


abbrev Fan := Fin 7 → ℕ

def «prefix» (f : Fan) (i : Fin 7) : ℕ := ∑ j : Fin 7, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0=0 := by simp [«prefix»]
theorem prefix_step (f : Fan) (i : Fin 6) :
    «prefix» f i.succ=«prefix» f i.castSucc+f i.castSucc := by
  fin_cases i <;> simp [«prefix»,Fin.sum_univ_succ] <;> omega

def outerIndex (off j : ℕ) : ℕ :=
  let k:=(j+13-off)%13
  if k=0 then 0 else k+1

inductive Role
  | cap
  | fan : Fin 7 → ℕ → Role
  | rim : Fin 7 → Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) : Role → Prop
  | .cap => True
  | .fan i k => k<f i
  | .rim _ => True

instance (f : Fan) (r : Role) : Decidable (r.Valid f) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role := .cap ::
  (List.finRange 7).flatMap (fun i =>
    (List.range (f i)).map (Role.fan i) ++ [.rim i])

theorem role_valid_of_mem {f : Fan} {r : Role} (h : r∈roles f) : r.Valid f := by
  rcases List.mem_cons.mp h with rfl | h
  · trivial
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hi
      exact List.mem_range.mp hk
    · have he:=List.mem_singleton.mp hi
      subst r
      trivial

def Role.face (f : Fan) (off : ℕ) : Role → Face
  | .cap => (0,1,2)
  | .fan i k => (14+i.val,outerIndex off («prefix» f i+k),outerIndex off («prefix» f i+k+1))
  | .rim i => (14+i.val,14+(i.val+1)%7,outerIndex off («prefix» f i+f i))

def vertices (t : Face) : Finset ℕ := {t.1,t.2.1,t.2.2}

theorem normalize_vertices (t : Face) : vertices (normalizeFace t)=vertices t := by
  rcases t with ⟨a,b,c⟩
  ext v
  simp only [vertices,normalizeFace,Finset.mem_insert,Finset.mem_singleton,min_def,max_def]
  split_ifs <;> omega

def rim (rev : Bool) (i : Fin 7) : Fin 7 :=
  if rev then ⟨(7-i.val)%7,Nat.mod_lt _ (by decide)⟩ else i

def word (f : Fan) (rev : Bool) : List ℕ := List.ofFn (fun i=>f (rim rev i))
def reflectedOffset (f : Fan) (off : ℕ) (rev : Bool) : ℕ :=
  if rev then f 0-1-off else off

def label (rev : Bool) (v : ℕ) : ℕ :=
  if rev then
    if v<14 then (16-v)%14 else 14+(7-(v-14))%7
  else v

def mappedFace (rev : Bool) (t : Face) : Face :=
  (label rev t.1,label rev t.2.1,label rev t.2.2)

def matchCheck (f : Fan) (off : ℕ) (rev : Bool) (s : Source) : Bool :=
  decide (s.section=2 ∧ s.boundary=14 ∧ s.centers=21 ∧
    s.fans=word f rev ∧ s.offset=reflectedOffset f off rev) &&
  s.faces.all (fun t=>decide (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers) &&
    (roles f).any (fun r=>decide
      (normalizeFace (mappedFace rev t)=normalizeFace (r.face f off))))

structure Matching (f : Fan) (off : ℕ) (rev : Bool) (s : Source) : Prop where
  boundary : s.boundary=14
  centers : s.centers=21
  face : ∀ t∈s.faces,t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧
    ∃ r : Role, r.Valid f ∧ vertices (mappedFace rev t)=vertices (r.face f off)

theorem matchCheck_sound {f : Fan} {off : ℕ} {rev : Bool} {s : Source}
    (h : matchCheck f off rev s=true) : Matching f off rev s := by
  rw [matchCheck,Bool.and_eq_true_iff] at h
  obtain ⟨_,hb,hc,_,_⟩:=of_decide_eq_true h.1
  refine ⟨hb,hc,?_⟩
  intro t ht
  have ht':=List.all_eq_true.mp h.2 t ht
  rw [Bool.and_eq_true_iff] at ht'
  obtain ⟨ha,hb,hc⟩:=of_decide_eq_true ht'.1
  obtain ⟨r,hr,he⟩:=List.any_eq_true.mp ht'.2
  have hv:=congrArg vertices (of_decide_eq_true he)
  rw [normalize_vertices,normalize_vertices] at hv
  exact ⟨ha,hb,hc,r,role_valid_of_mem hr,hv⟩

def Admissible (f : Fan) (off : ℕ) : Prop :=
  (∑ i,f i)=13 ∧ (∀ i,1≤f i ∧ f i≤3) ∧ f 0≤2 ∧ off<f 0

instance (f : Fan) (off : ℕ) : Decidable (Admissible f off) := by
  unfold Admissible
  infer_instance

/-- Nine original short-arc failures remain. The tenth original failure,
row 82, is already covered by an unchanged accepted area certificate. -/
def unclosedWords : List (List ℕ × ℕ) := [
  ([2,1,2,1,2,2,3],0),([2,1,2,2,1,2,3],0),([2,1,2,2,2,1,3],0),
  ([2,2,1,1,2,2,3],0),([2,2,1,2,1,2,3],0),([2,2,1,2,2,1,3],0),
  ([2,2,2,1,1,2,3],0),([2,2,2,1,2,1,3],0),([2,2,2,2,1,1,3],0)]

def unresolved (f : Fan) (off : ℕ) : Bool :=
  [false,true].any (fun rev=>decide ((word f rev,reflectedOffset f off rev)∈unclosedWords))

def matched (f : Fan) (off : ℕ) : Bool :=
  DiskCovering.N23.Lower.Residual.Directory.sources.any (fun s=>[false,true].any (fun rev=>matchCheck f off rev s))

/-- Two choices for the base fan, five ternary choices, and the sum
determines the last fan. The offset has at most two choices. -/
def complete (base : Fin 2) (tail : Fin 5 → Fin 3) (i : Fin 7) : ℕ :=
  if i=0 then base.val+1 else
  if h : i.val<6 then (tail ⟨i.val-1,by have hi:=i.isLt;omega⟩).val+1
  else 13-(base.val+1+∑ j,((tail j).val+1))

theorem complete_of_admissible (f : Fan) (off : ℕ) (h : Admissible f off) :
    ∃ b : Fin 2,∃ a : Fin 5 → Fin 3,complete b a=f := by
  let b : Fin 2:=⟨f 0-1,by have hh:=h.2.1 0;have hb:=h.2.2.1;omega⟩
  let a : Fin 5 → Fin 3:=fun i=>⟨f ⟨i.val+1,by omega⟩-1,
    by have hh:=h.2.1 ⟨i.val+1,by omega⟩;omega⟩
  refine ⟨b,a,?_⟩
  funext i
  have hs:=h.1
  have hb:=h.2.1
  fin_cases i <;> simp [complete,a,b,Fin.sum_univ_succ] at hs ⊢ <;>
    have h0:=hb 0 <;> have h1:=hb 1 <;> have h2:=hb 2 <;>
    have h3:=hb 3 <;> have h4:=hb 4 <;> have h5:=hb 5 <;>
    have h6:=hb 6 <;> omega

def completenessCheck : Bool := decide (∀ b : Fin 2,∀ a : Fin 5 → Fin 3,∀ off : Fin 2,
  Admissible (complete b a) off.val →
    unresolved (complete b a) off.val || matched (complete b a) off.val=true)

theorem completeness_checked : completenessCheck=true := by native_decide

theorem classification (f : Fan) (off : ℕ) (hf : Admissible f off) :
    (∃ rev : Bool,(word f rev,reflectedOffset f off rev)∈unclosedWords) ∨
      ∃ s∈DiskCovering.N23.Lower.Residual.Directory.sources,∃ rev : Bool,Matching f off rev s := by
  obtain ⟨b,a,ha⟩:=complete_of_admissible f off hf
  have ho : off<2 := by have hh:=hf.2.2;omega
  have h:=(of_decide_eq_true completeness_checked) b a ⟨off,ho⟩
  rw [ha] at h
  have hh:=h hf
  rw [Bool.or_eq_true_iff] at hh
  rcases hh with hu | hm
  · obtain ⟨rev,_,hr⟩:=List.any_eq_true.mp hu
    exact Or.inl ⟨rev,of_decide_eq_true hr⟩
  · obtain ⟨s,hs,hm⟩:=List.any_eq_true.mp hm
    obtain ⟨rev,_,hm⟩:=List.any_eq_true.mp hm
    exact Or.inr ⟨s,hs,rev,matchCheck_sound hm⟩

theorem malformed_source_rejected : matchCheck (fun _=>2) 0 false
    ⟨2,0,14,21,[2,2,2,2,2,2,2],0,[(0,0,0)]⟩=false := by native_decide

end DiskCovering.N23.Lower.Residual.B14EarCatalogue
