module

public import DiskCovering.N23.Lower.Certificates.Catalog.TwoUnitCaps
public import DiskCovering.N23.Lower.Certificates.AngularCatalog
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Certificates.Catalog.TwoUnitCaps
meta import DiskCovering.N23.Lower.Certificates.AngularCatalog
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Finite incidences for the thirteen-edge two-cap collar. Reflection
uses original owners i ↦ 4-i; its circle-anchor action is supplied later
by the physical frame, with the required one-step shift. -/
namespace DiskCovering.N23.Lower.Residual.R2.TwoCapModel
open scoped BigOperators
abbrev Fan := Fin 7 → ℕ
abbrev Face := ℕ×ℕ×ℕ

def «prefix» (f : Fan) (i : Fin 7) : ℕ := ∑ j : Fin 7, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0=0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 6) :
    «prefix» f i.succ=«prefix» f i.castSucc+f i.castSucc := by
  fin_cases i <;> simp [«prefix»,Fin.sum_univ_succ] <;> omega

def original (j : ℕ) : ℕ :=
  let a:=j%13
  if a=0 then 0 else if a=1 then 2 else a+2

inductive Role
  | fan : Fin 7 → ℕ → Role
  | rim : Fin 7 → Role
  | cap : Fin 2 → Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) : Role → Prop
  | .fan i k => k<f i
  | .rim _ => True
  | .cap _ => True

instance (f : Fan) (r : Role) : Decidable (r.Valid f) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role :=
  ((List.finRange 7).flatMap fun i => (List.range (f i)).map (Role.fan i) ++ [.rim i]) ++
    [.cap 0,.cap 1]

def Role.face (f : Fan) : Role → Face
  | .fan i k => (15+i.val,original («prefix» f i+k),original («prefix» f i+k+1))
  | .rim i => (15+i.val,15+(finRotate 7 i).val,original («prefix» f i+f i))
  | .cap j => (2*j.val,2*j.val+1,2*j.val+2)

def vertices (t : Face) : Finset ℕ := {t.1,t.2.1,t.2.2}

def normalize (t : Face) : Face :=
  let lo:=min t.1 (min t.2.1 t.2.2)
  let hi:=max t.1 (max t.2.1 t.2.2)
  (lo,t.1+t.2.1+t.2.2-lo-hi,hi)

theorem normalize_vertices (t : Face) : vertices (normalize t)=vertices t := by
  rcases t with ⟨a,b,c⟩
  ext v
  simp only [vertices,normalize,Finset.mem_insert,Finset.mem_singleton,min_def,max_def]
  split_ifs <;> omega

def label (rev : Bool) (v : ℕ) : ℕ :=
  if rev then if v<15 then (19-v)%15 else 15+(8-(v-15))%7 else v

theorem label_owner_lt (rev : Bool) (j : Fin 15) : label rev j.val<15 := by
  cases rev
  · exact j.isLt
  · change (if j.val<15 then (19-j.val)%15 else 15+(8-(j.val-15))%7)<15
    rw [ite_eq_left j.isLt]
    exact Nat.mod_lt _ (by decide)

def faceMap (rev : Bool) (t : Face) : Face := (label rev t.1,label rev t.2.1,label rev t.2.2)

def matchCheck (f : Fan) (rev : Bool) (s : Certificates.AreaCertificate.Source) : Bool :=
  decide (s.boundary=15 ∧ s.centers=22) && s.faces.all (fun t =>
    decide (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers) &&
    (roles f).any (fun r=>decide (r.Valid f) &&
      decide (normalize (faceMap rev t)=normalize (r.face f))))

structure Matching (f : Fan) (rev : Bool) (s : Certificates.AreaCertificate.Source) : Prop where
  boundary : s.boundary=15
  centers : s.centers=22
  face : ∀ t∈s.faces,t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧
    ∃ r : Role, r.Valid f ∧ vertices (faceMap rev t)=vertices (r.face f)

theorem matchCheck_sound {f : Fan} {rev : Bool} {s : Certificates.AreaCertificate.Source}
    (h : matchCheck f rev s=true) : Matching f rev s := by
  rw [matchCheck,Bool.and_eq_true_iff] at h
  obtain ⟨hb,hc⟩:=of_decide_eq_true h.1
  refine ⟨hb,hc,?_⟩
  intro t ht
  have hh:=List.all_eq_true.mp h.2 t ht
  rw [Bool.and_eq_true_iff] at hh
  obtain ⟨ha,hb,hc⟩:=of_decide_eq_true hh.1
  obtain ⟨r,_,hr⟩:=List.any_eq_true.mp hh.2
  rw [Bool.and_eq_true_iff] at hr
  have he:=congrArg vertices (of_decide_eq_true hr.2)
  rw [normalize_vertices,normalize_vertices] at he
  exact ⟨ha,hb,hc,r,of_decide_eq_true hr.1,he⟩

def sources : List Certificates.AreaCertificate.Source :=
  Certificates.Catalog.AreaCertificate.TwoUnitCaps.sources ++ Certificates.AreaCertificate.Angular.Catalog.sources

def complete (t : Fin 5 → Fin 3) (i : Fin 7) : ℕ :=
  if h : i.val<2 then 1 else (t ⟨i.val-2,by have h':=i.isLt;omega⟩).val+1

def lookup (f : Fan) : Bool := sources.any (fun s=>matchCheck f false s || matchCheck f true s)

theorem finite_gate : ∀ t : Fin 5 → Fin 3,let f:=complete t;
    (∑ i,f i)=13 → (∀ i : Fin 7, f i+f (finRotate 7 i)≤5) → lookup f=true := by
  native_decide

theorem classification (f : Fan) (h₀ : f 0=1) (h₁ : f 1=1)
    (hs : (∑ i,f i)=13) (hb : ∀ i,1≤f i ∧ f i≤3)
    (hadj : ∀ i,f i+f (finRotate 7 i)≤5) :
    ∃ rev : Bool,∃ s∈sources,Matching f rev s := by
  let t : Fin 5 → Fin 3:=fun i=>⟨f ⟨i.val+2,by have h:=i.isLt;omega⟩-1,
    by have h:=hb ⟨i.val+2,by have h:=i.isLt;omega⟩;omega⟩
  have he : complete t=f := by
    funext i
    fin_cases i <;> norm_num [complete,t,h₀,h₁]
    all_goals
      have h₂ := (hb 2).1
      have h₃ := (hb 3).1
      have h₄ := (hb 4).1
      have h₅ := (hb 5).1
      have h₆ := (hb 6).1
      omega
  have hl:=finite_gate t
  rw [he] at hl
  have hf:=hl hs hadj
  obtain ⟨s,hs,hm⟩:=List.any_eq_true.mp hf
  rcases Bool.or_eq_true_iff.mp hm with hm | hm
  · exact ⟨false,s,hs,matchCheck_sound hm⟩
  · exact ⟨true,s,hs,matchCheck_sound hm⟩

end DiskCovering.N23.Lower.Residual.R2.TwoCapModel
