module

public import DiskCovering.N29.Lower.B16.K11.CoreChart
meta import DiskCovering.N29.Lower.B16.K11.CoreChart

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.Cut
open Geometry.Basic (cross vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)

open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes boundary rim cancel integral polygon cancel_sum boundary_value)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular (Node inn)
open scoped BigOperators
open Fin.NatCast

def vertex {m : Nat} (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (back : Bool) (i : Fin m) : Fin 13 := shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back j (i.val:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S))

def seen (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (u v : Fin 13) : Prop := ∃ f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face,u∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f ∧ v∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f
instance (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (u v : Fin 13) : Decidable (seen s u v) := by unfold seen;infer_instance

def edge (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (back four : Bool) : Prop :=
  seen s (shellSite j) (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back j (if four then 4 else 3)))

def cells (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (back four : Bool) : Nat :=
  mask s (if back then j-(if four then 4 else 3) else j) four

def clipped (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (back : Bool) (bits : Nat) : List (Edge 13) :=
  (List.ofFn (fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => if bits.testBit f.val then boundary (triangle s back f) else [])).flatten

def valid (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (back : Bool) (m : Nat) [NeZero m] (bits : Nat) : Prop :=
  (m-2 ≤ (Finset.univ.filter (fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => bits.testBit f.val)).card) ∧
  (∀ i : Fin m,seen s (vertex j back i) (vertex j back (i+1))) ∧
  cancel (clipped s back bits ++ rim (vertex (m:=m) j back) true) []=[]

instance (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (b : Bool) (m : Nat) [NeZero m] (bits : Nat) : Decidable (valid s j b m bits) := by
  unfold valid;infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem all_cuts : ∀ s j b,
    (edge s j b false → valid s j b 4 (cells s j b false)) ∧
    (edge s j b true → valid s j b 5 (cells s j b true)) := by
  unfold edge
  native_decide

noncomputable section
open scoped Classical

def pathArea {m : Nat} [NeZero m] (x : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Point) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) := polygon (fun i : Fin m => x (j+(i.val:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S)))

def areaOf (x : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Point) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (four : Bool) :=
  if four then pathArea (m:=5) x j else pathArea (m:=4) x j

private theorem clipped_sum (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (bits : Nat) (x : Fin 13→Point) :
    integral x (clipped s b bits)=∑ f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face,if bits.testBit f.val then area x (triangle s b f) else 0 := by
  let H := fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => if bits.testBit f.val then boundary (triangle s b f) else []
  have flat (ls : List (List (Edge 13))) : integral x ls.flatten=(ls.map (integral x)).sum := by
    induction ls with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatten_cons,List.map_cons,List.sum_cons,←ih]
      simp [integral]
  have e (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : integral x (H f)=if bits.testBit f.val then area x (triangle s b f) else 0 := by
    by_cases live : bits.testBit f.val=true
    · simp [H,live,area,integral,boundary,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.edgeValue,Geometry.Rod.orient,cross,vsub]; ring
    · simp [H,live,integral]
  rw [clipped,flat,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_congr rfl (fun f _ => e f)

theorem quadrilateral (x : Fin 4→Point) : polygon x≤(∑ i,sqDist (x i) (x (i+1)))/4 := by
  have sides := DiskCovering.N29.Lower.Classification.FourLink.signed_polygon (x 0) (x 1) (x 2) (x 3) (0,0)
  norm_num [polygon,Fin.sum_univ_four,Geometry.Rod.orient,cross,vsub,Fin.add_def] at sides ⊢
  linarith only [sides]

structure Bill (x : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Point) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (four : Bool) (r : ℝ) : Prop where
  rod : sqDist (x j) (x (j+(if four then 4 else 3))) ≤ 4*r^2
  positive : 0 ≤ areaOf x j four
  outside : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x-areaOf x j four ≤ ((if four then 10 else 11):ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  upper : four=false → areaOf x j four ≤ 4*r^2

private theorem reading {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {r : ℝ} {x : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Point} (C : Chart x s r) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (m : Nat)
    [NeZero m] (_last : 0<m) (bits : Nat) (good : valid s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j) C.back m bits) :
    let loop := fun i : Fin m => x (j+(i.val:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S))
    (0≤polygon loop) ∧
    (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x-polygon loop ≤ (13-((m-2:Nat):ℝ))*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) ∧
    (∀ i,sqDist (loop i) (loop (i+1)) ≤ 4*r^2) := by
  let y := C.point
  let p := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j
  let F := Finset.univ.filter (fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => bits.testBit f.val)
  let fee := fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => area y (triangle s C.back f)
  let loop := fun i : Fin m => x (j+(i.val:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S))
  have data := good
  change m-2 ≤ F.card ∧ (∀ i : Fin m,seen s (vertex p C.back i) (vertex p C.back (i+1))) ∧ _ at data
  have move (i : Fin m) : loop i=y (vertex p C.back i) := by
    rw [show loop i=x (j+(i.val:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S)) from rfl,C.shell]
    dsimp [p,vertex,y]
    cases C.back <;> simp [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin] <;> abel_nf
  have integralEq := cancel_sum y (clipped s C.back bits++rim (vertex (m:=m) p C.back) true) []
  rw [data.2.2] at integralEq
  have add (l k : List (Edge 13)) : integral y (l++k)=integral y l+integral y k := by simp [integral]
  have cycle : loop=y∘vertex p C.back := funext move
  simp only [add,show integral y []=0 from rfl,add_zero,clipped_sum,boundary_value,ite_true,←cycle,←Finset.sum_filter] at integralEq
  have eq : (∑ f∈F,fee f)=polygon loop := by linarith only [integralEq]
  have rimId : x=fun k => (y∘shellSite) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start k) := funext C.shell
  have total : (∑ f,fee f)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x := by
    rw [rimId,spin];exact sourceSum _ _ _
  refine ⟨eq ▸ Finset.sum_nonneg (fun f _ => C.positive f),?_,?_⟩
  · have sub : F⊆(Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) := Finset.subset_univ _
    have costs := Finset.sum_le_sum (s:=Finset.univ \ F) (fun f _ => C.upper f)
    have cash := Finset.sum_sdiff (f:=fee) sub
    rw [eq,total] at cash
    have count : (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ F).card:ℝ)+(F.card:ℝ)=13 := by
      exact_mod_cast (show ((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ F).card+F.card=13 from (Finset.card_sdiff_add_card_eq_card sub).trans (by simp))
    have h : (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ F).card:ℝ)≤13-((m-2:Nat):ℝ) := by
      linarith only [count,(by exact_mod_cast data.1 : ((m-2:Nat):ℝ)≤F.card)]
    have lim := mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] : (0:ℝ)≤DiskCovering.N29.Lower.Classification.OriginalArea.faceCap) (sq_nonneg r))
    simp only [Finset.sum_const,nsmul_eq_mul] at costs
    change (∑ f∈Finset.univ \ F,fee f) ≤ _ at costs
    linarith only [cash,costs,lim]
  · intro t
    obtain ⟨f,f1,f2⟩ := data.2.1 t
    change sqDist (loop t) (loop (t+1)) ≤ _
    rw [move,move]
    exact C.leg f _ _ f1 f2

theorem observed {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {r : ℝ} {x : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S→Point} (C : Chart x s r) (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S) (four : Bool)
    (hit : edge s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j) C.back four) : Bill x j four r := by
  let p := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j
  cases four with
  | false =>
    have H := reading C j 4 (by decide) _ ((all_cuts s p C.back).1 hit)
    have side := H.2.2 3
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun i _ => H.2.2 i)
    have quad := quadrilateral (fun i : Fin 4 => x (j+(i.val:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.S)))
    refine ⟨?_,H.1,?_,?_⟩
    · rw [sqDist_swap]
      simpa [Fin.add_def] using side
    · have price := H.2.1
      norm_num [areaOf,pathArea] at price ⊢
      exact price
    · intro _
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at sum
      change polygon _ ≤ _
      linarith only [quad,sum]
  | true =>
    have H := reading C j 5 (by decide) _ ((all_cuts s p C.back).2 hit)
    have side := H.2.2 4
    refine ⟨?_,H.1,?_,by simp⟩
    · rw [sqDist_swap]
      simpa [Fin.add_def] using side
    · have price := H.2.1
      norm_num [areaOf,pathArea] at price ⊢
      exact price

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.Cut
