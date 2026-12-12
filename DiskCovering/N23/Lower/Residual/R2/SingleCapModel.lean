module

public import DiskCovering.N23.Lower.Certificates.Catalog.SeparatedFans
public import DiskCovering.N23.Lower.Certificates.Catalog.OneLongFan
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Certificates.Catalog.SeparatedFans
meta import DiskCovering.N23.Lower.Certificates.Catalog.OneLongFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Finite incidences for the fourteen-edge single-cap collar. Reflection
uses original owners i ↦ 2-i; its circle-anchor action is supplied later
by the physical frame, with the required one-step shift. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapModel
open scoped BigOperators
abbrev Fan := Fin 7 → ℕ
abbrev RootMask := Fin 7 → Bool
abbrev Face := ℕ×ℕ×ℕ

def «prefix» (f : Fan) (i : Fin 7) : ℕ := ∑ j : Fin 7, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0=0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 6) :
    «prefix» f i.succ=«prefix» f i.castSucc+f i.castSucc := by
  fin_cases i <;> simp [«prefix»,Fin.sum_univ_succ] <;> omega

def original (j : ℕ) : ℕ :=
  let a:=j%14
  if a=0 then 0 else a+1

inductive Role
  | fan : Fin 7 → ℕ → Role
  | rim : Fin 7 → Role
  | cap : Role
  | root : Fin 7 → Role
  | ear : Fin 7 → Role
  | bridge : Fin 7 → Role
  deriving DecidableEq, Repr

def Role.Valid (f : Fan) (root : RootMask) : Role → Prop
  | .fan i k => k<f i
  | .rim _ => True
  | .cap => True
  | .root i => root i=true ∧ root (finRotate 7 i)=true
  | .ear i => root i=false ∧ root ((finRotate 7).symm i)=true ∧ root (finRotate 7 i)=true
  | .bridge i => root i=false ∧ root ((finRotate 7).symm i)=true ∧ root (finRotate 7 i)=true

instance (f : Fan) (root : RootMask) (r : Role) : Decidable (r.Valid f root) := by
  cases r <;> simp only [Role.Valid] <;> infer_instance

def roles (f : Fan) : List Role :=
  ((List.finRange 7).flatMap fun i => (List.range (f i)).map (Role.fan i) ++ [.rim i,.root i,.ear i,.bridge i]) ++ [.cap]

def Role.face (f : Fan) : Role → Face
  | .fan i k => (15+i.val,original («prefix» f i+k),original («prefix» f i+k+1))
  | .rim i => (15+i.val,15+(finRotate 7 i).val,original («prefix» f i+f i))
  | .cap => (0,1,2)
  | .root i => (22,15+i.val,15+(finRotate 7 i).val)
  | .ear i => (15+((finRotate 7).symm i).val,15+i.val,15+(finRotate 7 i).val)
  | .bridge i => (22,15+((finRotate 7).symm i).val,15+(finRotate 7 i).val)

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
  if rev then if v<15 then (17-v)%15 else if v<22 then 15+(7-(v-15))%7 else 22 else v

theorem label_owner_lt (rev : Bool) (j : Fin 15) : label rev j.val<15 := by
  cases rev
  · exact j.isLt
  · change (if j.val<15 then (17-j.val)%15 else if j.val<22 then 15+(7-(j.val-15))%7 else 22)<15
    rw [ite_eq_left j.isLt]
    exact Nat.mod_lt _ (by decide)

def faceMap (rev : Bool) (t : Face) : Face := (label rev t.1,label rev t.2.1,label rev t.2.2)

def matchCheck (f : Fan) (root : RootMask) (rev : Bool) (s : Certificates.AreaCertificate.Source) : Bool :=
  decide (s.boundary=15 ∧ (s.centers=22 ∨ s.centers=23)) && s.faces.all (fun t =>
    decide (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers) &&
    (roles f).any (fun r=>decide (r.Valid f root) &&
      decide (normalize (faceMap rev t)=normalize (r.face f))))

structure Matching (f : Fan) (root : RootMask) (rev : Bool) (s : Certificates.AreaCertificate.Source) : Prop where
  boundary : s.boundary=15
  centers : s.centers=22 ∨ s.centers=23
  face : ∀ t∈s.faces,t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧
    ∃ r : Role, r.Valid f root ∧ vertices (faceMap rev t)=vertices (r.face f)

theorem matchCheck_sound {f : Fan} {root : RootMask} {rev : Bool} {s : Certificates.AreaCertificate.Source}
    (h : matchCheck f root rev s=true) : Matching f root rev s := by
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
  Certificates.Catalog.AreaCertificate.SeparatedFans.sources ++ Certificates.Catalog.AreaCertificate.OneLongFan.sources

def centralMask (e : Fin 4) (i : Fin 7) : Bool :=
  if e=0 then true else if e=1 then decide (i≠0) else if e=2 then decide (i≠1) else decide (i≠6)

def complete (t : Fin 6 → Fin 3) (i : Fin 7) : ℕ :=
  if h : i.val=0 then 1 else (t ⟨i.val-1,by have h':=i.isLt;omega⟩).val+1

def lookup (f : Fan) (root : RootMask) : Bool :=
  sources.any (fun s=>matchCheck f root false s || matchCheck f root true s)

theorem finite_gate : ∀ t : Fin 6 → Fin 3,∀ e : Fin 4,let f:=complete t;
    (∑ i,f i)=14 → (∀ i : Fin 7,f i+f (finRotate 7 i)≤5) → lookup f (centralMask e)=true := by
  native_decide

theorem classification (f : Fan) (root : RootMask) (h₀ : f 0=1)
    (hs : (∑ i,f i)=14) (hb : ∀ i,1≤f i ∧ f i≤3)
    (hadj : ∀ i,f i+f (finRotate 7 i)≤5) (hc : ∃ e : Fin 4,root=centralMask e) :
    ∃ rev : Bool,∃ s∈sources,Matching f root rev s := by
  let t : Fin 6 → Fin 3:=fun i=>⟨f i.succ-1,by have h:=hb i.succ;omega⟩
  have he : complete t=f := by
    funext i
    by_cases hi : i.val = 0
    · have hie : i = 0 := Fin.ext hi
      subst i
      rw [complete, dite_eq_left (by decide : (0 : Fin 7).val = 0), h₀]
    · rw [complete, dite_eq_right hi]
      let k : Fin 6 := ⟨i.val - 1, by have h := i.isLt; omega⟩
      have hk : k.succ = i := by
        apply Fin.ext
        simp only [k, Fin.val_succ]
        omega
      change f k.succ - 1 + 1 = f i
      rw [hk]
      have h := (hb i).1
      omega
  obtain ⟨e,rfl⟩:=hc
  have hl:=finite_gate t e
  rw [he] at hl
  have hf:=hl hs hadj
  obtain ⟨s,hs,hm⟩:=List.any_eq_true.mp hf
  rcases Bool.or_eq_true_iff.mp hm with hm | hm
  · exact ⟨false,s,hs,matchCheck_sound hm⟩
  · exact ⟨true,s,hs,matchCheck_sound hm⟩

end DiskCovering.N23.Lower.Residual.R2.SingleCapModel
