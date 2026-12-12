module

public import DiskCovering.N29.Lower.B17.ProviderProfileGeometry
meta import DiskCovering.N29.Lower.B17.ProviderProfileGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
open scoped BigOperators

abbrev Key := Nat × Nat
def outerA (w : List Int) (j : Nat) : Key := ((fs w j).getD 0 0,(chord j).1)
def outerB (w : List Int) (j : Nat) : Key := ((fs w j).getD 0 0,(chord j).2)
structure Span where
  group : Fin 3
  firstFace : Nat
  lastFace : Nat
  firstShell : Nat
  lastShell : Nat
def span (w : List Int) (o : Fin 17) : Span :=
  let xs := (List.range 10).filter fun j => decide ((fs w (17+j)).getD 2 85=o.val)
  let a := 17+xs.head?.getD 0
  let b := 17+xs.getLast?.getD 0
  if xs.isEmpty then ⟨0,a,b,0,0⟩ else
    ⟨if xs.length=1 then 1 else 2,a,b,(fs w a).getD 0 0,(fs w b).getD 1 0⟩
def start (w : List Int) (o : Fin 17) : Key := ((span w o).firstShell,o.val)
def stop (w : List Int) (o : Fin 17) : Key := ((span w o).lastShell,o.val)
def layout (w : List Int) := decide (
  (∀ j∈1::ordinary, j<39 ∧ (chord j).1<17 ∧ (chord j).2<17 ∧
    (outerA w j).1∈fs w j ∧ (chord j).1∈fs w j ∧ (chord j).2∈fs w j) ∧
  (∀ o : Fin 17,let s := span w o
    (s.group=0 → s.firstShell=s.lastShell) ∧ (s.group≠0 →
      s.firstFace<39 ∧ s.lastFace<39 ∧ s.firstShell∈fs w s.firstFace ∧ o.val∈fs w s.firstFace ∧
      s.lastShell∈fs w s.lastFace ∧ o.val∈fs w s.lastFace ∧ (s.group=1 → s.firstFace=s.lastFace))) ∧
  (((1::ordinary).map (outerA w) ++ List.ofFn (start w)).Perm
    ((1::ordinary).map (outerB w) ++ List.ofFn (stop w))))
def shape (w : List Int) := layout w && decide (
  (∑ o : Fin 17,charges.get (span w o).group)=10*charges.get 0+5*charges.get 1+2*charges.get 2)

theorem source_labels : namedWords.length=36 ∧ namedWords.Nodup ∧ namedWords.all (fun i =>
  match words[i]? with | none => false | some w => Fan.B17Unit22.FanTight.remaining w i && (shape w && decide (codeAt i=1)))=true := by native_decide

noncomputable section
def phase (p : Nat→Point) (x : Key) := Geometry.Basic.SignedAngle.value (p x.1) (p x.2)
def net (w : List Int) (p : Nat→Point) (o : Fin 17) := phase p (start w o)-phase p (stop w o)

theorem total {w : List Int} {p : Nat→Point} (D : Ring w p) (H : layout w=true) :
    ∑ o : Fin 17,net w p o=2*Real.pi := by
  obtain ⟨row,_,perm⟩ := of_decide_eq_true H
  have oo (j : Nat) (jm : j∈1::ordinary) : phase p (outerB w j)-phase p (outerA w j)=angle p j := by
    obtain ⟨lt,a,b,me,mu,mv⟩ := row j jm
    obtain ⟨o,f⟩ := D.common ⟨j,lt⟩
    have left := (D.radial ⟨(chord j).1,a⟩).1
    have right := (D.radial ⟨(chord j).2,b⟩).1
    exact shell_add (u:=p (chord j).1) (v:=p (chord j).2)
      (by linarith only [left]) (by linarith only [right]) (f _ me) (f _ mu) (f _ mv)
  have sub (js : List Nat) (ok : ∀ j∈js,j∈1::ordinary) :
      (js.map (phase p ∘ outerB w)).sum-(js.map (phase p ∘ outerA w)).sum=(js.map (angle p)).sum := by
    induction js with
    | nil => simp
    | cons k ks ih =>
      have u := oo k (ok k (by simp))
      have v := ih (fun j m=>ok j (by simp [m]))
      simp only [Function.comp_apply,List.map_cons,List.sum_cons]
      linarith only [u,v]
  have telescope := (perm.map (phase p)).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map,List.map_ofFn,List.sum_ofFn,Function.comp_def] at telescope
  have v := sub (1::ordinary) (fun _ x=>x)
  rw [closed_angles D] at v
  unfold net;rw [Finset.sum_sub_distrib];simp only [Function.comp_def] at v
  linarith only [v,telescope]

theorem «local» {w : List Int} {p : Nat→Point} (D : Ring w p) (H : layout w=true) (o : Fin 17) :
    net w p o/2 + foot (length (p o.val))/5 ≤(charges.get (span w o).group:ℝ) := by
  let s := span w o
  change _≤(charges.get s.group:ℝ)
  have bounds := local_price (physical_radius D o)
  have hs := (of_decide_eq_true H).2.1 o
  have far : 3<length (p o.val) := by linarith only [(D.radial o).1]
  by_cases zero : s.group=0
  · have eq : s.firstShell=s.lastShell := hs.1 zero
    rw [zero];dsimp only [net,phase,start,stop]
    change (Geometry.Basic.SignedAngle.value (p s.firstShell) (p o.val)-Geometry.Basic.SignedAngle.value (p s.lastShell) (p o.val))/2+_≤_
    simpa only [eq,sub_self,zero_div,zero_add] using bounds.1
  obtain ⟨la,lb,ma,ua,mb,ub,single⟩ := hs.2 zero
  obtain ⟨X,fx⟩ := D.common ⟨s.firstFace,la⟩
  have pX := fx _ ma
  have oX := fx _ ua
  change (Geometry.Basic.SignedAngle.value (p s.firstShell) (p o.val)-Geometry.Basic.SignedAngle.value (p s.lastShell) (p o.val))/2+_≤_
  by_cases one : s.group=1
  · have last : s.lastShell∈fs w s.firstFace := by rw [single one]; exact mb
    have bX := fx s.lastShell last
    have f := single_cost far pX bX oX
    rw [one];linarith only [f,bounds.2.1]
  · have two : s.group=2 := by omega
    obtain ⟨Y,fy⟩ := D.common ⟨s.lastFace,lb⟩
    have f := multiple_cost far (midpoint_rod pX oX) (midpoint_rod (fy _ mb) (fy _ ub))
    rw [two];linarith only [f,bounds.2.2]

theorem excludes {w : List Int} {p : Nat→Point} (D : Ring w p) (H : shape w=true) : False := by
  obtain ⟨layout,counts⟩ := Bool.and_eq_true_iff.mp H
  have price := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => «local» D layout o)
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div,total D layout] at price
  have money : (∑ o : Fin 17,(charges.get (span w o).group:ℝ))=
    10*(charges.get 0:ℝ)+5*(charges.get 1:ℝ)+2*(charges.get 2:ℝ) := by exact_mod_cast (of_decide_eq_true counts)
  rw [money] at price
  have strict : 10*(charges.get 0:ℝ)+5*(charges.get 1:ℝ)+2*(charges.get 2:ℝ)<(6/5:ℝ)*(31415/10000) := by
    have h := (Rat.cast_lt (K:=ℝ)).2 checked_tariff.2
    push_cast at h
    exact h
  linarith only [price,strict,footprint_sum D,Real.pi_gt_d4]

end

def remaining (w : List Int) (i : Nat) := Fan.B17Unit22.FanTight.remaining w i && !decide (i∈namedWords)
theorem all_labels : (words.zipIdx.filter (fun p => remaining p.1 p.2)).length=1986 ∧
    (words.zipIdx.filter (fun p => remaining p.1 p.2 || Fan.B17Unit22.FanFine.isRadial p.1 p.2)).length=1990 ∧
    words.zipIdx.all (fun p=> !remaining p.1 p.2 || decide (codeAt p.2≠1))=true := by native_decide

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (rem : Fan.B17Unit22.FanTight.remaining T.word i=true) : remaining T.word i=true := by
  by_cases m : i∈namedWords
  · have v := List.all_eq_true.mp source_labels.2.2 i m
    simp only [hit,rem,Bool.true_and] at v
    have earlier := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rem).1).1).1
    have fan := Fan.B17Unit22.FanFine.outer_rows_of_original hit (show Fan.B17Unit22.FanFine.needsFan T.word i=true by simp [Fan.B17Unit22.FanFine.needsFan,earlier])
    exact (excludes (from_original T.word D.incidences.recurs L.covering cap T.arcs (Bool.and_eq_true_iff.mp fan).1 T.faces_mem) (Bool.and_eq_true_iff.mp v).1).elim
  · simp [remaining,rem,m]
end DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
