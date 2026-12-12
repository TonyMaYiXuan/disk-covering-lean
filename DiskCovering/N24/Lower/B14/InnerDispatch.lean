module

public import DiskCovering.N24.Lower.B14.InnerDispatchData
meta import DiskCovering.N24.Lower.B14.InnerDispatchData

@[expose] public section

namespace DiskCovering.N24.Lower.B14.InnerDispatch
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.CanonicalGuard DiskCovering.N24.Lower.B14.CentralWire DiskCovering.N24.Lower.B14.CentralTerminal

def route (i : Fin 39) := (routes[i.val]?).getD ⟨0,0,#[]⟩
def table (k : ℕ) := if k=8 then eightRows else nineRows
def keys (k : ℕ) := if k=8 then eightKeys else nineKeys
def base (r : Route) : DiskCovering.N24.Lower.B14.AnnularPacket.Ticket := ⟨r.size,r.digits,0,0⟩

def acceptedMoves := moves.toList.all (fun (k,m) => m.check k)

structure Prepared where
  size : ℕ
  ticket : DiskCovering.N24.Lower.B14.AnnularPacket.Ticket
  outer : List ℕ
def prepare (r : Route) : Prepared := ⟨r.size,base r,(base r).faces⟩

def check (p : Prepared) (core : List ℕ) (wire : ℕ) : Bool :=
  let a := wire/4
  let fs := p.outer++core
  match wire%4 with
  | 0 =>
    match moves[a/677]? with
    | none => false
    | some (k,m) =>
      let i : Fin 677 := ⟨a%677,Nat.mod_lt _ (by decide)⟩
      decide (k=p.size ∧ (DiskCovering.N24.Lower.B14.InnerTerminal.row i).word.length=k) && innerCheck m fs (DiskCovering.N24.Lower.B14.InnerTerminal.row i)
  | 1 =>
    if h : a<182 then
      let t := DiskCovering.N24.Lower.B14.CentralTerminal.atIndex ⟨a,h⟩
      decide (t.word.length=p.size) && t.faces.all fs.contains
    else false
  | 2 =>
    if h : a<6 then (DiskCovering.N24.Lower.B14.SupplementalPrices.row ⟨a,h⟩).faces.all fs.contains else false
  | _ => core.contains a && decide (6<DiskCovering.N24.Lower.B14.CentralFootprint.cost p.ticket a)

def checkRoute (i : Fin 39) :=
  let r := route i
  let h := prepare r
  decide (DiskCovering.N24.Lower.B14.GuardDispatch.residual[i.val]?=some (r.size,r.digits) ∧ r.routes.size=(table r.size).size) &&
  (List.range r.routes.size).all fun j =>
    check h ((table r.size)[j]?.getD []) (r.routes[j]?.getD 0)

theorem moves_valid : acceptedMoves=true := by native_decide

set_option maxRecDepth 8192 in
theorem rows_valid : (List.finRange 39).all checkRoute=true := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

theorem bound (i : Fin 39) :
    DiskCovering.N24.Lower.B14.GuardDispatch.residual[i.val]?=some ((route i).size,(route i).digits) ∧
      (route i).routes.size=(table (route i).size).size ∧
    ∀ j,(j<(route i).routes.size) → check (prepare (route i)) (((table (route i).size)[j]?).getD [])
      (((route i).routes[j]?).getD 0)=true := by
  obtain ⟨size,ok⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rows_valid i (List.mem_finRange _))
  obtain ⟨key,count⟩ := of_decide_eq_true size
  exact ⟨key,count,fun j hj => List.all_eq_true.mp ok j (List.mem_range.mpr hj)⟩

/-- Every code consumed by a price enters through the true chart or a true
central face. A geometry terminal uses the budget of that particular face. -/
theorem sound (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    {P : Placement D C} (L : Labels D C P.O P.S) (r : Route) (ch : Chart (base r) P)
    (core : List ℕ) (physical : ∀ f∈core,f∈source D C L) (wire : ℕ)
    (ok : check (prepare r) core wire=true) : False := by
  let fs := (base r).faces++core
  let a := wire/4
  have actual (f) (hf : f∈fs) : f∈source D C L := by
    rcases List.mem_append.mp hf with ho|hc
    · exact ch.no_ear_source rfl L hR hb ha f ho
    · exact physical f hc
  have sz : r.size=C.rim.size := ch.size_eq
  have hr := D.rho_lt.le.trans hR
  have small : wire%4<4 := Nat.mod_lt _ (by decide)
  rcases (show wire%4=0 ∨ wire%4=1 ∨ wire%4=2 ∨ wire%4=3 by omega) with kind|kind|kind|kind
  · cases mv : moves[a/677]? with
    | none => simp [check,kind,show wire/4=a from rfl,mv] at ok
    | some p =>
      obtain ⟨k,m⟩ := p
      let i : Fin 677 := ⟨a%677,Nat.mod_lt _ (by decide)⟩
      change (check (prepare r) core wire)=true at ok
      have H : (decide (k=r.size ∧ (DiskCovering.N24.Lower.B14.InnerTerminal.row i).word.length=k) &&
          innerCheck m fs (DiskCovering.N24.Lower.B14.InnerTerminal.row i)) = true := by
        simpa only [check,kind,prepare,show wire/4=a from rfl,mv,fs,i] using ok
      obtain ⟨h,checked⟩ := Bool.and_eq_true_iff.mp H
      obtain ⟨key,word⟩ := of_decide_eq_true h
      have vm : m.check k=true := List.all_eq_true.mp moves_valid (k,m)
        (by simpa using Array.mem_of_getElem? mv)
      exact DiskCovering.N24.Lower.B14.CentralWire.inner P L m ((key.trans sz) ▸ vm) i (word.trans (key.trans sz))
        hb hm ha hr fs actual checked
  · by_cases h : a<182
    · let i : Fin 182 := ⟨a,h⟩
      have H : (decide ((DiskCovering.N24.Lower.B14.CentralTerminal.atIndex i).word.length=r.size) &&
          (DiskCovering.N24.Lower.B14.CentralTerminal.atIndex i).faces.all fs.contains) = true := by
        simpa only [check,kind,prepare,show wire/4=a from rfl,dite_eq_left h,fs,i] using ok
      obtain ⟨hw,rows⟩ := Bool.and_eq_true_iff.mp H
      apply DiskCovering.N24.Lower.B14.CentralTerminalCover.excludes_at_index i P L ((of_decide_eq_true hw).trans sz) hb hm ha hr
      intro f hf
      exact actual f (by simpa using List.all_eq_true.mp rows f hf)
    · simp only [check,kind,show wire/4=a from rfl,dite_eq_right h,Bool.false_eq_true] at ok
  · by_cases h : a<6
    · let i : Fin 6 := ⟨a,h⟩
      have H : (DiskCovering.N24.Lower.B14.SupplementalPrices.row i).faces.all fs.contains=true := by
        simpa only [check,kind,prepare,show wire/4=a from rfl,dite_eq_left h,fs,i] using ok
      apply DiskCovering.N24.Lower.B14.SupplementalPrices.excludes P L i hr
      intro f hf
      exact actual f (by simpa using List.all_eq_true.mp H f hf)
    · simp only [check,kind,show wire/4=a from rfl,dite_eq_right h,Bool.false_eq_true] at ok
  · simp only [check, kind, prepare, Bool.and_eq_true_iff] at ok
    obtain ⟨onCore, large⟩ := ok
    exact (not_lt_of_ge (DiskCovering.N24.Lower.B14.CentralFootprint.cost_le hR hb ha L ch a (physical a (by simpa using onCore))))
      (of_decide_eq_true large)

theorem excludes (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (c : Cut C) (i : Fin 39) (noEar : marker (frame hb c)=0)
    (word : DiskCovering.N24.Lower.B14.GuardDispatch.residual[i.val]?=some (C.rim.size,address hb c))
    (j : Fin (table (route i).size).size) (L : Labels D C (frame hb c).O (frame hb c).S) :
    ¬∀ f∈(table (route i).size)[j.val],f∈source D C L := by
  let r := route i
  obtain ⟨id,count,checked⟩ := bound i
  have eq := Option.some.inj (id.symm.trans word)
  have size := congrArg Prod.fst eq
  have code := congrArg Prod.snd eq
  have ch : Chart (base r) (frame hb c) := chart_at hR hb ha c size code noEar.symm
  intro onValues
  have atJ := checked j.val (by rw [count]; exact j.isLt)
  have present := Array.getElem?_eq_getElem (xs:=table r.size) (i:=j.val) (by exact j.isLt)
  change check (prepare r) (((table r.size)[j.val]?).getD [])
    ((r.routes[j.val]?).getD 0) = true at atJ
  rw [present, Option.getD_some] at atJ
  exact sound hR hb hm ha L r ch _ onValues _ atJ

end
end DiskCovering.N24.Lower.B14.InnerDispatch
