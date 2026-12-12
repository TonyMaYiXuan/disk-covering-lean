module

public import DiskCovering.N30.Lower.B16.Leaf.Catalog
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf.Price
open Geometry.Rod (orient)
open Geometry.Basic (cross length sqNorm vsub)
open Individual.Hermitian Energy.Graph.IntegerGram
open scoped BigOperators Classical
noncomputable section

abbrev valuation (z : Site→Point) (s : QForm) := value s (Energy.Graph.Physical.coords z)

theorem diagonal (z : Site→Point) (a : Site) : valuation z (diag a)=8*sqNorm (z a) := by
  unfold valuation
  rw [diag,atom_value]
  simp [Individual.Hermitian.Atom.energy]

theorem distance (z : Site→Point) (a b : Site) (t : ℤ) :
    valuation z (formRod (leg a b) t)=(t:ℝ)*sqDist (z a) (z b) := by
  unfold valuation
  rw [formRod,incidence_value]
  simp [leg,Individual.Hermitian.Incidence.cost,linear,sqDist,sub_eq_add_neg]

theorem side_value (z : Site→Point) (a b : Site) : valuation z (side a b)=4*cross (z a) (z b) := by
  unfold valuation
  rw [side,atom_value]
  by_cases h : a=b
  · subst b
    simp [Individual.Hermitian.Atom.energy,cross,mul_comm]
  · simp only [Individual.Hermitian.Atom.energy, ite_eq_right h]
    push_cast
    ring

theorem triangle_value (z : Site→Point) (a b c : ℕ) :
    valuation z (triangle (a,b,c))=4*orient (z (node a)) (z (node b)) (z (node c)) := by
  simp only [triangle,value_append,side_value]
  dsimp [orient,cross,vsub]
  ring

theorem sum_value {α : Type} (v : List α) (f : α→QForm) (z : Site→Point) :
    valuation z (v.flatMap f)=(v.map (fun i=>valuation z (f i))).sum := by
  induction v with
  | nil=>simp [value]
  | cons a v ih=>simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,ih]

def cost (e : Coupon) (f : ℕ) (r : ℝ) := 8*((e.bias:ℝ)+r^2*(e.tariff f:ℝ))

def Paid (r : Row) (z : Site→Point) (radius : ℝ) : Prop:=
  ∀ e∈r.coupons,if e.code=0 ∨ e.code=3 then valuation z (e.form r.faces)=cost e r.faces.length radius
    else valuation z (e.form r.faces)≤cost e r.faces.length radius

private theorem aggregate (es : List Coupon) (faces : List Tri) (z : Site→Point) (r : ℝ)
    (h : ∀e∈es,(e.price:ℝ)*valuation z (e.form faces)≤(e.price:ℝ)*cost e faces.length r) :
    valuation z (es.flatMap (fun e=>scale e.price (e.form faces)))≤
      8*((bias es:ℝ)+r^2*(tariff es faces.length:ℝ)) := by
  induction es with
  | nil=>simp [value,bias,tariff]
  | cons a es ih=>
    have q:=h a List.mem_cons_self
    have v:=ih (fun e he=>h e (List.mem_cons_of_mem _ he))
    unfold valuation at q v ⊢
    rw [List.flatMap_cons,value_append,value_scale]
    simp only [bias,tariff,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
    change _≤8*((a.price:ℝ)*(a.bias:ℝ)+(bias es:ℝ)+
      r^2*((a.price:ℝ)*(a.tariff faces.length:ℝ)+(tariff es faces.length:ℝ)))
    dsimp only [cost] at q
    linarith only [q,v]

theorem excludes (row : Row) (hc : checkRow row=true) (z : Site→Point) (r : ℝ)
    (r0 : 0≤r) (rU : r≤(unitCap:ℝ)) (hp : Paid row z r)
    (hf : 8*(floorCap:ℝ)≤valuation z objective) : False := by
  obtain ⟨legality,gram⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨_,sg,strict⟩:=of_decide_eq_true legality
  have payable (e : Coupon) (mem : e∈row.coupons) :
      (e.price:ℝ)*valuation z (e.form row.faces)≤(e.price:ℝ)*cost e row.faces.length r:=by
    have q:=hp e mem
    by_cases bilateral : e.code=0 ∨ e.code=3
    · rw [ite_eq_left bilateral] at q;rw [q]
    · rw [ite_eq_right bilateral] at q
      have ok:=of_decide_eq_true (List.all_eq_true.mp sg e mem)
      have nn : 0≤e.price:=by
        rcases ok.2 with h|h|h
        · exact (bilateral (Or.inl h)).elim
        · exact (bilateral (Or.inr h)).elim
        · exact h
      exact mul_le_mul_of_nonneg_left q (by exact_mod_cast nn)
  have sum:=aggregate row.coupons row.faces z r payable
  have H:=DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm_sound 1 _ gram (Energy.Graph.Physical.coords z)
  rw [Row.form,value_append,value_scale,Int.cast_neg] at H
  have er : r^2≤(unitCap:ℝ)^2:=pow_le_pow_left₀ r0 rU 2
  let t:=(tariff row.coupons row.faces.length:ℝ)
  have pay : r^2*t≤(unitCap:ℝ)^2*max 0 t:=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right er (le_max_left _ _))
  have ep : 0<(den:ℝ):=by norm_num [den]
  have limit:=mul_le_mul_of_nonneg_left hf ep.le
  have b : (bias row.coupons:ℝ)+(unitCap:ℝ)^2*max 0 t<(den:ℝ)*(floorCap:ℝ):=by
    dsimp [t]
    exact_mod_cast strict
  dsimp only [t] at pay
  linarith only [b,sum,pay,H,limit]

end
end DiskCovering.N30.Lower.B16.Leaf.Price
