module

public import DiskCovering.N29.Lower.B17.Valence.RefitBalance

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Refit
open DiskCovering.N29.Lower.B17.B17Unit22 (faces words)
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid DiskCovering.N29.Lower.Classification Fan.B17Unit22.FanCentral DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanWords

structure Policy where
  nodes : Array Int
  faces : Array Nat
  edges : Array Weights
  deriving Inhabited
def Policy.price (t : Policy) (j : Nat) := if 17≤j ∧ j<29 then t.nodes[j-17]?.getD 0 else 0
def Policy.which (t : Policy) (p : Payment) := t.faces[p.id-17]?.getD 0
def Policy.coefs (t : Policy) (s : Payment) := t.edges[s.id-17]?.getD default
def packet (rows : Array (Terms × Int)) (k : Nat) := rows[k]?.getD default
def priceFace (rows : Array (Terms × Int)) (t : Policy) (p : Payment) :=
  let z:=packet rows (t.which p)
  z.1.cap z.2
def calibrated (rows : Array (Terms × Int)) (t : Policy) (p : Payment) := decide (
  t.which p<rows.size ∧ (packet rows (t.which p)).1=adjustedTerms (t.coefs p) t.price p)
def net (t : Policy) (w : List Int) := ((currentStars w).map (fun s=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.qr t.price s.center)).sum-(18668+12132)/100000
def ceilingAt (rows : Array (Terms × Int)) (t : Policy) (w : List Int) : ℚ :=
  ((currentRows w).map (priceFace rows t)).sum+2*DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.piUp (net t w)
def compatible (rows : Array (Terms × Int)) (t : Policy) (w : List Int) :=
  (currentRows w).all (calibrated rows t) && decide ((∀ x∈gammaFor (currentRows w),t.price x.1=0) ∧
    (let es:=(currentRows w).flatMap fun s=>incidence s (t.coefs s);es.Perm (es.map reversed)))

attribute [local irreducible] words currentRows currentStars gammaFor Fan.B17Unit22.FanScalar.checksAt in
set_option maxHeartbeats 450000 in
theorem upper (rows : Array (Terms × Int)) (verified : rows.toList.all (fun (t,v)=>t.bound v)=true)
    {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (past : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true)
    (t : Policy) (inner : insideCheck T.word=true) (matchers : compatible rows t T.word=true) :
    adjusted (rate t.price) T.word (scaled d T.label)≤(ceilingAt rows t T.word:ℝ) := by
  let p:=scaled d T.label
  obtain ⟨shape,zero⟩:=Bool.and_eq_true_iff.mp matchers
  obtain ⟨free,balanced⟩:=of_decide_eq_true zero
  have bound:=sound (rate t.price) T L cap inner (DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.original T L cap hit past)
  have vanish : owners (rate t.price) T.word p=0 := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.vanished_at t.price _ _ free
  have sum:=DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample.sum_face_le (currentRows T.word) (fun s=>centerCost (rate t.price) p s+charge p s (t.coefs s)) (priceFace rows t) (by
    intro s m
    obtain ⟨h,id⟩:=of_decide_eq_true (List.all_eq_true.mp shape s m)
    let z:=packet rows (t.which s)
    have mem : z∈rows.toList := by simp [z,packet,h]
    have ok : z.1.bound z.2=true := List.all_eq_true.mp verified z mem
    have same : z.1=adjustedTerms (t.coefs s) t.price s := id
    rw [same] at ok
    have chart:=s.actual_chart L D.incidences.recurs cap T.faces_mem ((of_decide_eq_true (Bool.and_eq_true_iff.mp inner).1).1 s m)
    change _≤(z.1.cap z.2:ℝ)
    rw [same]
    exact physical (t.coefs s) t.price p s z.2 (current_checks T.word m) chart ok)
  have combine (ls : List Payment) :
      (ls.map (fun s=>centerCost (rate t.price) p s+charge p s (t.coefs s))).sum=
      (ls.map (centerCost (rate t.price) p)).sum+(ls.map (fun s=>charge p s (t.coefs s))).sum := by
    induction ls with
    | nil=>simp
    | cons s ls ih=>simp only [List.map_cons,List.sum_cons,ih];ring
  rw [combine,cancellation p (currentRows T.word) t.coefs balanced,add_zero] at sum
  rw [DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.ceiling,vanish,add_zero,starTotal,DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.total_at] at bound
  have balance : (net t T.word:ℝ)=
      (((currentStars T.word).map (fun z=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.qr t.price z.center)).sum:ℚ)-
        (18668+12132)/100000 := by
    simp only [net,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  have turn := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.turn_up (net t T.word)
  rw [balance] at turn
  simp only [ceilingAt,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  dsimp only [p] at sum
  linarith only [sum,bound,turn]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Refit
