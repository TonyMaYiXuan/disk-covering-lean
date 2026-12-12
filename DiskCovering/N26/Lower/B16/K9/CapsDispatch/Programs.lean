module

public import DiskCovering.N26.Lower.B16.K9.CapsDispatch.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.CapsDispatch.Residual.B16NineCapsDispatch
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Certificate.CompactStream DiskCovering.N26.Lower.Classification Classification.ActualCentral Ring.Residual.B16Ring Caps.Residual.B16Caps.Fans FanPrices.Residual.B16Caps.Fans
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

structure Hint where
  terminal : Terminal
  index : Nat

structure Plan where
  core : Nat
  hints : Array Hint

structure Group where
  word : List Nat
  plans : List Plan

def order (w : List Nat) : List Fan :=
  (refinements w).mergeSort (fun a b => decide (tipMask a≤tipMask b))

def Plan.atFan (w : List Nat) (p : Plan) (r : Fan) (i : Nat) : Bool :=
  (p.hints[if p.hints.size=1 then 0 else i]?).any fun k => check w p.core r k.terminal k.index

def Plan.paid (w : List Nat) (rs : List Fan) (p : Plan) : Bool :=
  (p.hints.size==1 || p.hints.size==rs.length) &&
    (rs.zipIdx.all fun (r,i) => p.atFan w r i)

def Plan.paidFast (w : List Nat) (rs : List Fan) (p : Plan) : Bool :=
  if p.hints.size == 1 then
    match p.hints[0]? with
    | none => rs.isEmpty
    | some k =>
        if k.terminal.fanIndependent then
          rs.isEmpty || check w p.core [] k.terminal k.index
        else
          rs.all fun r => check w p.core r k.terminal k.index
  else if p.hints.size == rs.length then
    rs.zipIdx.all fun (r, i) => (p.hints[i]?).any fun k => check w p.core r k.terminal k.index
  else false

@[csimp] theorem Plan.paid_eq_paidFast : Plan.paid = Plan.paidFast := by
  funext w rs p
  by_cases h1 : p.hints.size = 1
  · have h1b : (p.hints.size == 1) = true := beq_iff_eq.mpr h1
    rw [Plan.paid, Plan.paidFast, h1b]
    simp only [Bool.true_or, Bool.true_and, ↓reduceIte, Plan.atFan, h1]
    cases hk : p.hints[0]? with
    | none =>
        cases rs with
        | nil => rfl
        | cons r rs' => simp
    | some k =>
        simp only [Option.any_some]
        by_cases hind : k.terminal.fanIndependent = true
        · simp only [hind, ↓reduceIte]
          cases rs with
          | nil => rfl
          | cons r rs' =>
              simp only [List.isEmpty_cons, Bool.false_or]
              apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true]
              constructor
              · intro hall
                have h0 := hall (r, 0) (by simp)
                rwa [check_fanIndependent (r₂ := []) hind] at h0
              · intro hchk x hx
                rwa [check_fanIndependent (r₂ := []) hind]
        · have hindf : k.terminal.fanIndependent = false := Bool.eq_false_iff.mpr hind
          simp only [hindf, Bool.false_eq_true, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor
          · intro hall r hr
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
            exact hall (rs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
          · intro hall x hx
            exact hall x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
  · have h1f : (p.hints.size == 1) = false := beq_false_of_ne h1
    simp only [Plan.paid, Plan.paidFast, h1f, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : p.hints.size = rs.length
    · have hlenb : (p.hints.size == rs.length) = true := beq_iff_eq.mpr hlen
      simp only [hlenb, Bool.true_and, ↓reduceIte, Plan.atFan, h1]
    · have hlenf : (p.hints.size == rs.length) = false := beq_false_of_ne hlen
      simp only [hlenf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

def Group.paid (g : Group) := let rs := order g.word; g.plans.all (Plan.paid g.word rs)

def tags : Array Terminal := #[.degree,.negative,.signed,.area,.path,.window,.trial,.fanPrice,.star,
  .greedy,.twoEars,.priced,.linked,.endSigned]

def readHint : Reader Hint := fun s => do
  let (n,s) ← readNat s
  let t ← tags[n%16]?
  return (⟨t,n/16⟩,s)

def readPlan : Reader Plan := fun s => do
  let (c,s) ← readNat s
  let (hs,s) ← readList readHint s
  return (⟨c,hs.toArray⟩,s)

def readGroup : Reader Group := fun s => do
  let (w,s) ← readList readNat s
  let (ps,s) ← readList readPlan s
  return (⟨w,ps⟩,s)

def groups (data : Payload) := (parse data (readList readGroup)).getD []
def checked (data : Payload) := (parse data (readList readGroup)).any (·.all Group.paid)

theorem valid {data : Payload} (ok : checked data=true) {g : Group} (mem : g∈groups data) : g.paid=true := by
  cases h : parse data (readList readGroup) with
  | none => simp [checked,h] at ok
  | some gs =>
    exact List.all_eq_true.mp (by simpa [checked,h] using ok) g (by simpa [groups,h] using mem)

theorem excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper)
    (g : Group) (ok : g.paid=true) (eq : g.word=word D A hb cut)
    (p : Plan) (inc : p∈g.plans) (matchCore : p.core=centralCode D A hb cut) : False := by
  let r := fan D hb A full cut
  have fanMem : r∈order g.word := by
    rw [eq,order,List.mem_mergeSort]
    exact in_domain D hb cap hm A full cut
  obtain ⟨i,hi,listed⟩ := List.mem_iff_getElem.mp fanMem
  have z : (r,i)∈(order g.word).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp only [List.getElem?_eq_getElem hi,listed]
  have plan := List.all_eq_true.mp ok p inc
  have atR := List.all_eq_true.mp (Bool.and_eq_true_iff.mp plan).2 _ z
  change p.atFan g.word r i=true at atR
  cases h : p.hints[if p.hints.size=1 then 0 else i]? with
  | none => simp [Plan.atFan,h] at atR
  | some k =>
    have hit : check g.word p.core r k.terminal k.index=true := by simpa [Plan.atFan,h] using atR
    rw [eq,matchCore] at hit
    exact check_absent D A hm hb cut s9 ten full single cap _ _ hit

end DiskCovering.N26.Lower.B16.K9.CapsDispatch.Residual.B16NineCapsDispatch
