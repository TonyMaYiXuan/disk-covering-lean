module

public import DiskCovering.N30.Lower.B17.Ordered.Arcs.Catalog
public import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.N30.Lower.B17.Ordered.Arcs.Catalog
meta import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered.Arcs
open Geometry.Basic (sqDist_eq)

open scoped BigOperators
open DiskCovering.Energy Energy.Graph
open Geometry.Wheel.PolarChordDistance

def RatedRods (key : Nat) (z : Site→Point) : Prop :=
  ∀ e ∈ (DiskCovering.N30.Lower.B17.HighDegree.sourceEdges key).getD [], sqDist (z (lab e.1)) (z (lab e.2)) ≤ (radius : ℝ)^2

def UnitLifts (z : Site→Point) (x : Anchor→ℝ) : Prop :=
  ∀ i, z (lab i.val)=polarPoint 1 (2*Real.pi*x i)

theorem chord_value (z : Site→Point) (x : Anchor→ℝ) (hq : UnitLifts z x) (i : Fin 136) :
    sqDist (z (lab (src i).val)) (z (lab (dst i).val)) =
       2*(1-Real.cos (2*Real.pi*(x (dst i)-x (src i)+wrap i))) := by
  rw [hq,hq,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint]
  by_cases h : dst i<src i
  · rw [wrap,ite_eq_left h,Int.cast_one,show 2*Real.pi*(x (dst i)-x (src i)+1) =
      (2*Real.pi*x (dst i)-2*Real.pi*x (src i))+2*Real.pi by ring,Real.cos_add_two_pi]
    ring
  · rw [wrap,ite_eq_right h,Int.cast_zero,add_zero,mul_sub]
    ring

def storedKey (k : Fin 41) : Nat := (priceBanks[k.val]?.getD (0,[])).1

theorem realized (k : Fin 41) (z : Site→Point) (x : Anchor→ℝ)
    (hrod : RatedRods (storedKey k) z) (hq : UnitLifts z x) : arcEnergy k x≤(radius : ℝ)^2 := by
  let r := DiskCovering.N30.Lower.B17.Ordered.entry k
  have he := DiskCovering.N30.Lower.B17.Ordered.entry_prices k
  have hkey : storedKey k=r.key := by simp [storedKey,he,r]
  have hprices : weights k=r.response := by simp [weights,he,r]
  rw [hkey] at hrod
  have hrods (e : Edge) (hm : e∈r.rods) : sqDist (z e.a) (z e.b)≤(radius : ℝ)^2 := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact hrod _ (List.of_mem_zip ht).1
  have hb := DiskCovering.N30.Lower.B17.Ordered.response k z hrods
  have hs : charge r.chords z = (scale : ℝ)*arcEnergy k x := by
    unfold charge DiskCovering.N30.Lower.B17.Ordered.Row.chords arcEnergy
    rw [Finset.mul_sum,Fin.sum_univ_def]
    simp only [List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [show lab (i.val%17) = lab (src i).val by rfl,
      show lab ((i.val%17+i.val/17+1)%17) = lab (dst i).val by rfl,chord_value z x hq i]
    simp [Energy.Graph.RoundedSchurAngles.energy,price,hprices,scale]; ring
  rw [hs] at hb
  exact (mul_le_mul_iff_right₀ (show 0<(scale : ℝ) by norm_num [scale])).mp hb

def metadataAt (i : Fin 68) : Fin 41 × List Limit := metadata[i.val]?.getD (0,[])

def Tree.checkAt (key : Nat) (ctx : List Limit) : Tree → Bool
  | .leaf i => decide (storedKey (metadataAt i).1=key ∧ (metadataAt i).2=ctx)
  | .branch a cut l r =>
      l.checkAt key (ctx++[half a cut false]) && r.checkAt key (ctx++[half a cut true])

theorem Tree.exit (t : Tree) (key : Nat) (ctx : List Limit) (h : t.checkAt key ctx=true)
    (z : Site→Point) (x : Anchor→ℝ) (hrod : RatedRods key z)
    (hq : UnitLifts z x) (hc : Allows ctx x) : False := by
  induction t generalizing ctx with
  | leaf i =>
    obtain ⟨hk,hm⟩ := of_decide_eq_true h
    let r := Arcs.entry i
    have hmeta : r.meta=metadataAt i := by simp [r,DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.meta,metadataAt,entry_id]
    have hcost : Allows r.context x := by simpa only [DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.context,hmeta,hm] using hc
    have hr : RatedRods (storedKey r.bank) z := by simpa only [DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.bank,hmeta,hk] using hrod
    exact (not_lt_of_ge (realized r.bank z x hr hq)) (leaf_lower r (entry_checked i) x hcost)
  | branch a cut l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have ext (u : Limit) (hu : u.Holds x) : Allows (ctx++[u]) x := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hc e he
      · have eq : e=u := List.mem_singleton.mp he
        simpa only [eq] using hu
    by_cases hh : (half a cut false).Holds x
    · exact il _ hl (ext _ hh)
    · apply ir _ hr (ext _ ?_)
      unfold Limit.Holds Limit.cost half at hh ⊢
      simp only [Bool.false_eq_true,ite_false,ite_true] at hh ⊢
      push_cast at hh ⊢
      norm_num [turn] at hh ⊢
      linarith

def pathKey : Nat := (10*200+3)*10^10+194662440
def triangleKey : Nat := (10*200+2)*10^10+194682440

theorem checked_path : pathTree.checkAt pathKey pathLimits=true := by native_decide
theorem checked_triangle : triangleTree.checkAt triangleKey triangleLimits=true := by native_decide

theorem path_exit (z : Site→Point) (x : Anchor→ℝ) (hrod : RatedRods pathKey z)
    (hq : UnitLifts z x) (hc : Allows pathLimits x) : False :=
  pathTree.exit pathKey pathLimits checked_path z x hrod hq hc

theorem triangle_exit (z : Site→Point) (x : Anchor→ℝ) (hrod : RatedRods triangleKey z)
    (hq : UnitLifts z x) (hc : Allows triangleLimits x) : False :=
  triangleTree.exit triangleKey triangleLimits checked_triangle z x hrod hq hc

end DiskCovering.N30.Lower.B17.Ordered.Arcs
