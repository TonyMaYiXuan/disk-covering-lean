module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle03
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle03
public import DiskCovering.N27.Lower.B17.Area.Part01
meta import DiskCovering.N27.Lower.B17.Area.Part01

import DiskCovering.N27.Lower.B17.RingArea.Bundle01
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open Energy.Graph.IntegerGram Residual.PhaseClosure DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent

structure Source where
  priced : Priced
  keys : List Nat
  lines : List DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent.Line
  deepWeight : Nat
  anchorCost : Nat
  deriving DecidableEq, Repr

def centerForm (s : Source) : Form 160 :=
  scale (s.deepWeight : Int) (unitForm (site 53)) ++ scale (-(s.anchorCost : Int)) (unitForm (site 0))

def gram := Residual.Area.HermitianRows.join [Area.Signed17.Block003.certified,Area.Signed17.Block004.certified,Area.Signed17.Block005.certified]
def system := gram.val.toArray

def Geometry (s : Source) (rev : Bool) : Prop :=
  let m := mount rev s.keys
  let ys := (s.keys.map (transformed rev)).map arms
  s.priced.shape.word=word ∧ m.Binds s.priced.shape word [(0,0)] ys ∧
    m.atSite (site 53)=.deep ∧ (∃ i : Fin 17,m.atSite (site 0)=.anchor i) ∧
    (∀ l∈s.lines,l.Matches s.priced.shape m)

instance (s : Source) (rev : Bool) : Decidable (Geometry s rev) := by unfold Geometry; infer_instance

def accepts (s : Source) : Bool :=
  let p := s.priced
  match system[p.key-2000+9]? with
  | none => false
  | some (k,sys) =>
    decide (k=p.key ∧ p.CheapExtra sys (s.lines.flatMap (Tangent.Line.form p.shape) ++ centerForm s)
      ((s.lines.map (Tangent.Line.budget p.shape)).sum) ∧
      (s.deepWeight : ℚ)*(5*upperRadiusQ-1)^2≤s.anchorCost ∧
      Geometry s false ∧ Geometry s true)

private def checkGeometry (s : Source) (rev : Bool) : Bool :=
  let m := mount rev s.keys
  let ys := (s.keys.map (transformed rev)).map arms
  decide (s.priced.shape.word = word) &&
  m.checkBinding s.priced.shape word [(0, 0)] ys &&
  decide (m.atSite (site 53) = .deep ∧ ∃ i : Fin 17, m.atSite (site 0) = .anchor i) &&
  s.lines.all (fun l => decide (l.Matches s.priced.shape m))

private theorem checkGeometry_eq_true (s : Source) (rev : Bool) :
    checkGeometry s rev = true ↔ Geometry s rev := by
  simp [checkGeometry, Geometry, DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.checkBinding_eq_true, List.all_eq_true, and_assoc]

@[noinline, no_expose] def checkRowsOn (rows : Array (Nat × Residual.Area.Hermitian.System 80))
    (xs : List Source) : Bool :=
  xs.all fun s =>
    let p := s.priced
    match rows[p.key - 2000 + 9]? with
    | none => false
    | some (k, sys) =>
      decide (k = p.key ∧ p.CheapExtra sys (s.lines.flatMap (Tangent.Line.form p.shape) ++ centerForm s)
        ((s.lines.map (Tangent.Line.budget p.shape)).sum) ∧
        (s.deepWeight : ℚ) * (5 * upperRadiusQ - 1)^2 ≤ s.anchorCost) &&
      checkGeometry s false && checkGeometry s true

theorem checkRowsOn_eq (xs : List Source) : checkRowsOn system xs = xs.all accepts := by
  unfold checkRowsOn
  apply congrArg (fun test : Source → Bool => xs.all test)
  funext s
  cases h : system[s.priced.key - 2000 + 9]? with
  | none => simp [accepts, h]
  | some pair =>
    rcases pair with ⟨k, sys⟩
    apply Bool.eq_iff_iff.mpr
    simp [accepts, h, checkGeometry_eq_true, and_assoc]

private theorem account : Account word := by native_decide

def Covers (keys : List Nat) : Prop := ∀ {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C),
  C.ownerCycle.count=17 → C.blockDeep.card=1 → P.word=word → (∀ k∈keys, RealFace P k) → False

theorem actual (s : Source) (h : accepts s=true) (rev : Bool) : Covers (s.keys.map (transformed rev)) := by
  let p := s.priced
  cases hs : system[s.priced.key-2000+9]? with
  | none => simp [accepts,hs] at h
  | some e =>
    rcases e with ⟨k,sys⟩
    obtain ⟨_,alg,cap,front,back⟩ := (of_decide_eq_true (by simpa [accepts,hs,p] using h) :
      k=p.key ∧ p.CheapExtra sys (s.lines.flatMap (Tangent.Line.form p.shape) ++ centerForm s)
      ((s.lines.map (Tangent.Line.budget p.shape)).sum) ∧
      (s.deepWeight : ℚ)*(5*upperRadiusQ-1)^2≤s.anchorCost ∧ Geometry s false ∧ Geometry s true)
    have geo : Geometry s rev := by cases rev <;> assumption
    obtain ⟨pw,hm,deep,⟨a,anch⟩,lines⟩ := geo
    have mid : (k,sys)∈gram.val := by simpa [system] using Array.mem_of_getElem? hs
    intro R C P hc hd hw faces
    let m := mount rev s.keys
    let z := point P hc
    have ww : p.shape.word=P.word := pw.trans hw.symm
    have caps := deep_cap P hc hd
    have wcap := mul_le_mul_of_nonneg_left caps (Nat.cast_nonneg s.deepWeight : (0:ℝ)≤_)
    have cp : (s.deepWeight : ℝ)*(5*upperRadius-1)^2≤s.anchorCost := by
      unfold upperRadius
      exact_mod_cast cap
    have center : value (centerForm s) (Energy.Graph.Physical.coords (m.place z))≤0 := by
      rw [centerForm,value_append,value_scale,value_scale,single,single]
      have hdeep : m.atSite (site 53) = .deep := deep
      have hanch : m.atSite (site 0) = .anchor a := anch
      simp only [DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.place,mirror_norm,hdeep,hanch,Int.cast_neg,Int.cast_natCast,z,
        (original P hc).unit,mul_one]
      linarith only [wcap,cp]
    have fans (u) (hu : u∈[(0,0)]) : HasSpoke P u.1 u.2 := by
      obtain rfl := List.mem_singleton.mp hu
      apply unit_spoke P hc
      · rw [hw]; decide
      · rw [hw]; decide
    let allowed := s.keys.map (transformed rev)
    have phys := placed_over p.shape P.word m [(0,0)] (allowed.map arms) (by simpa only [hw] using hm)
      (original P hc) (fun u hu => fan_price P hc u (fans u hu))
      (fun g hg => by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
        exact face_price P hc a (faces a ha))
      (fun _ _ v => actual_sector_area P hc v)
    have hs' := total_pay P hc (by rw [hw]; decide) (by simpa only [hw] using account) p.shape ww m s.lines lines
    apply row_with_extra p sys (gram.property _ mid) _ _ alg (m.place z) C.coveringRadius
      C.radius_nonneg C.below_upper.le phys
    rw [value_append]
    linarith only [hs',center]

abbrev Bank := {rows : List (List Nat) // ∀ xs∈rows,Covers xs}

def checked (ls : List Source) (h : ls.all accepts=true) : Bank :=
  ⟨ls.flatMap (fun s => [s.keys.map (transformed false),s.keys.map (transformed true)]),by
    intro xs hx
    obtain ⟨s,hs,mem⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact actual s (List.all_eq_true.mp h s hs) false
    · exact actual s (List.all_eq_true.mp h s hs) true⟩

def collect (chunks : List Bank) : Bank :=
  ⟨chunks.flatMap Subtype.val,by
    intro x hx
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hx
    exact b.property x h⟩

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star
