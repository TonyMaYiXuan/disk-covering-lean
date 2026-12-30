module

public import DiskCovering.N29.Lower.B17.AngleInterpolation

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate
open Valence.B17Unit22.ValenceBudget (actual_segment rate segment shell)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval
structure Curves where
  ordinary : List Quote
  jump : List Quote
def Curves.rows (c : Curves) (j : Nat) := if j=1 then c.jump else c.ordinary
def defaultQuote : Quote := ⟨0,matrix 31 #[] 0⟩
def pick (test : Quote→Bool) (x : Quote) : List Quote→Quote
  | []=>x
  | z::zs=>pick test (if test z then z else x) zs
def choose (test : Quote→Bool) : List Quote→Quote
  | []=>defaultQuote
  | x::xs=>pick test x xs
def left (qs : List Quote) (d : ℚ) := choose (fun t=>decide (t.delta≤d)) qs
def right (qs : List Quote) (d : ℚ) := choose (fun t=>decide (d≤t.delta)) qs.reverse
instance (d : ℚ) (u v : Quote) : Decidable (covers d u v) := inferInstanceAs (Decidable (u.delta=v.delta ∨ u.delta≤d ∧ d≤v.delta))
def picked (qs : List Quote) (d : ℚ) := decide (covers d (left qs d) (right qs d))
def edge (qs : List Quote) (d : ℚ) : Matrix 31 := Vector.ofFn fun a=>Vector.ofFn fun b=>mix d (left qs d) (right qs d) a b

structure Physical (c : Curves) (w : List Int) (p : Nat→Point) : Prop where
  used : ∀ j∈1::ordinary,∀ t∈c.rows j,∀ a b : Fin 32,
    Fan.B17Unit22.FanDual.band (length (p (chord j).1)) a → Fan.B17Unit22.FanDual.band (length (p (chord j).2)) b →
    (value t.cost a b:ℝ)≤(unit:ℝ)*(net w p j+(t.delta:ℝ)*shellAngle w p j)

private theorem chosen_mem (test : Quote→Bool) (qs : List Quote) (h : qs≠[]) : choose test qs∈qs := by
  have step (rest : List Quote) (a : Quote) : pick test a rest=a ∨ pick test a rest∈rest := by
    induction rest generalizing a with
    | nil=>exact Or.inl rfl
    | cons b bs ih=>
      by_cases ok : test b=true
      · simpa only [pick,ok,ite_true,List.mem_cons] using (show pick test b bs=a ∨ pick test b bs=b ∨ pick test b bs∈bs from Or.inr (ih b))
      · rw [pick,ite_eq_right ok]
        exact (ih a).imp_right (List.mem_cons_of_mem b)
  cases qs with
  | nil=>simp at h
  | cons q tail=>simpa only [choose,List.mem_cons] using step tail q
private theorem active (qs : List Quote) (h : qs≠[]) (d : ℚ) : left qs d∈qs ∧ right qs d∈qs := by
  refine ⟨chosen_mem _ qs h,?_⟩
  change choose (fun t => decide (d≤t.delta)) qs.reverse ∈ qs
  exact List.mem_reverse.mp (chosen_mem _ qs.reverse (by simpa using h))

def pricePack (d : ℚ) : Pack := ⟨d,#[],#[]⟩
def fare (c : Curves) (d : ℚ) (s : Step) : Matrix 31 := Vector.ofFn fun a=>Vector.ofFn fun b=>
  max (Fan.B17Unit22.FanCoarse.estimateFor (fun j=>edge (c.rows j) d) s a b) (value (pricePack d).port a b)
theorem identical (c : Curves) (d : ℚ) {s t : Step}
    (same : (slots s).map (fun j=>decide (j=1))=(slots t).map (fun j=>decide (j=1))) :
    fare c d s=fare c d t := by
  let f (j : Nat):=edge (c.rows j) d
  let norm (b : Bool):=edge (if b then c.jump else c.ordinary) d
  have seq (ls : List Nat) : ls.map f=(ls.map (fun j=>decide (j=1))).map norm := by
    rw [List.map_map];apply List.map_congr_left;intro j _
    by_cases e : j=1 <;> simp [f,norm,Curves.rows,e]
  have cost (v : Step) (a b : Fin 32) : Fan.B17Unit22.FanCoarse.estimateFor f v a b=match (slots v).map f with
      | []=>0 | h::hs=>value (accumulate h hs) a b := by
    cases z : slots v with | nil=>simp [Fan.B17Unit22.FanCoarse.estimateFor,z] | cons i js=>simp [Fan.B17Unit22.FanCoarse.estimateFor,z]
  unfold fare
  refine congrArg (Vector.ofFn (n:=32)) ?_
  funext a
  refine congrArg (Vector.ofFn (n:=32)) ?_
  funext b
  change max (Fan.B17Unit22.FanCoarse.estimateFor f s a b) _=max (Fan.B17Unit22.FanCoarse.estimateFor f t a b) _
  rw [cost,cost,seq,seq,same]
def eligible (c : Curves) (d : ℚ) (w : List Int) (s : Step) := (portTrace w s && Fan.B17Unit22.FanCoarse.pathOK s) && decide (
  0≤(pricePack d).k ∧ ∀ j∈slots s,c.rows j≠[] ∧ picked (c.rows j) d=true)

attribute [local irreducible] Valence.B17Unit22.ValenceBudget.FanRate.Pack.port fare edge Fan.B17Unit22.FanCoarse.estimateFor in
set_option maxHeartbeats 500000 in
theorem on_segment (c : Curves) (μ : Nat→Int)
    {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (law : Physical c T.word (scaled d T.label)) (good : outerRows T.word=true) {s : Step}
    (h : eligible c (Valence.B17Unit22.ValenceBudget.Blend.qr μ (17+s.shell)) T.word s=true) (a b : Fin 32)
    (leftBin : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.first).val)) a)
    (rightBin : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.last).val)) b) :
    (value (fare c (Valence.B17Unit22.ValenceBudget.Blend.qr μ (17+s.shell)) s) a b:ℝ)≤(unit:ℝ)*segment (rate μ) T.word (scaled d T.label) s := by
  let q:=Valence.B17Unit22.ValenceBudget.Blend.qr μ (17+s.shell)
  let p:=scaled d T.label
  obtain ⟨valid,params⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨trace,connected⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨k0,profiles⟩:=of_decide_eq_true params
  have act := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp trace).1).1
  rw [actual_segment (rate μ) p act]
  have same : (eta:ℝ)-rate μ (17+s.shell)=((pricePack q).k:ℝ) := by dsimp [q,rate,Valence.B17Unit22.ValenceBudget.Blend.qr,Valence.B17Unit22.ValenceBudget.FanRate.Pack.k,pricePack];push_cast;rfl
  rw [same]
  have rows:=Fan.B17Unit22.FanCoarse.weighted_word_path_for (netFor ((pricePack q).k:ℝ) T.word p)
    (Bool.and_eq_true_iff.mp good).1 L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem s connected (fun j=>edge (c.rows j) q) (by
      intro j jm x y hx hy
      have mem:=(of_decide_eq_true connected).2.2.2.2 j jm
      obtain ⟨non,pass⟩:=profiles j jm
      obtain ⟨lo,hi⟩:=active (c.rows j) non q
      have price:=AngleRate.valid (AngleRate.left (c.rows j) q) (AngleRate.right (c.rows j) q) q x y
        (Geometry.Basic.VectorAngle.angle_mem_Icc _ _ : shellAngle T.word p j∈Set.Icc (0:ℝ) Real.pi) (of_decide_eq_true pass)
        (law.used j mem.1 _ lo x y hx hy) (law.used j mem.1 _ hi x y hx hy)
      simp only [edge,value,Exact.Certificate.FiniteTable.vector_get_ofFn]
      have bill : netFor ((pricePack q).k:ℝ) T.word p j =
          net T.word p j + (q:ℝ)*shellAngle T.word p j := by
        simp only [netFor,net,Valence.B17Unit22.ValenceBudget.FanRate.Pack.k,pricePack,Rat.cast_sub]
        ring
      change _ ≤ (unit:ℝ)*netFor ((pricePack q).k:ℝ) T.word p j
      rw [bill]
      exact price) a b leftBin rightBin
  have port:=two_ends good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem s trace (pricePack q) k0
    (all_ports _) a b leftBin rightBin
  have price : value (fare c q s) a b =
      max (Fan.B17Unit22.FanCoarse.estimateFor (fun j => edge (c.rows j) q) s a b) (value (pricePack q).port a b) := by
    simp only [fare,value,Exact.Certificate.FiniteTable.vector_get_ofFn]
  change (value (fare c q s) a b:ℝ) ≤ _
  rw [price,Int.cast_max]
  exact max_le rows port
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate
