module

public import DiskCovering.N30.Lower.B17.BareCollar.Catalog
public import DiskCovering.N30.Lower.B17.BareCollar.FaceArea
meta import DiskCovering.N30.Lower.B17.BareCollar.Catalog
meta import DiskCovering.N30.Lower.B17.BareCollar.FaceArea

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar
open Geometry.Basic (length)

open B15.Annulus (Site site)

def faces (i : Nat) := (shape i).faces (collar i)
def vertexCount (i : Nat) := (shape i).vertexCount (collar i)
def cost (i : Nat) : Option Nat := (budgets[i]?).getD none
def debit (i : Nat) : ℚ :=
  match cost i with
  | none => 0
  | some w => max 0 ((faces i).length*areaLower-(w : ℚ)/(den : ℚ))

theorem shape_topology : ∀ i : Fin 214,vertexCount i.val+(faces i.val).length≤73 ∧
    ∀ f∈faces i.val, f.a.val<vertexCount i.val ∧ f.b.val<vertexCount i.val ∧ f.c.val<vertexCount i.val := by
  native_decide

theorem catalog_covers : ∀ i : Fin 214, (cost i.val).isSome=true →
    ∃ j : Fin 206,ids[j.val]?=some i.val := by native_decide

noncomputable section

def Covered (fs : List Face) (z : Site→Point) (R : ℝ) := ∀ f∈fs, ∃ q : Point,
  sqDist q (z f.a)≤R^2 ∧ sqDist q (z f.b)≤R^2 ∧ sqDist q (z f.c)≤R^2

theorem uniform_sum (fs : List Face) (z : Site→Point) (R : ℝ) (h : Covered fs z R) :
    (fs.map fun f => f.area z).sum ≤ fs.length*maximumArea*R^2 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨q,ha,hb,hc⟩ := h f List.mem_cons_self
    have hf := triangle_bound _ _ _ q R ha hb hc
    have hs := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    change f.area z ≤ _ at hf
    nlinarith only [hf,hs]

private theorem actual_price (j : Fin 206) (i : Fin 214) (hid : (entry j).id=i.val)
    (z : Site→Point) (R : ℝ) (h : Covered (faces i.val) z R) :
    ((faces i.val).map fun f => f.area z).sum ≤ ((entry j).weights.sum : ℝ)/(den : ℝ)*R^2 := by
  classical
  let fs := faces i.val
  let n := vertexCount i.val
  let q (f : Face) : Point := if hf : f∈fs then Classical.choose (h f hf) else (0,0)
  let lift (t : Site) : Point := if t.val<n then z t else q (fs.getD (t.val-n) default)
  obtain ⟨hlen,hh⟩ := shape_topology i
  change n+fs.length≤73 at hlen
  have rod (f : Face) (hf : f∈fs) :
      sqDist (q f) (z f.a)≤R^2 ∧ sqDist (q f) (z f.b)≤R^2 ∧ sqDist (q f) (z f.c)≤R^2 := by
    simpa only [q,dite_eq_left hf] using Classical.choose_spec (h f hf)
  have ha := entry_sound j lift R
  have hlegs : ∀ e∈(entry j).legs,sqDist (lift e.1) (lift e.2)≤R^2 := by
    intro e he
    unfold Row.legs Row.faces at he
    rw [hid] at he
    obtain ⟨⟨f,k⟩,hk,hr⟩ := List.mem_flatMap.mp he
    change (f,k)∈fs.zipIdx at hk
    have hf := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hk)
    have hk' := List.mem_zipIdx' hk
    have hv := hh f hf
    have hw:=rod f hf
    have hidx : (site (n+k)).val=n+k := Nat.mod_eq_of_lt (by omega)
    have H : lift (site (n+k))=q f := by
      have hkn : ¬ n+k<n := by omega
      simp only [lift,hidx,ite_eq_right hkn,Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD,
        List.mk_mem_zipIdx_iff_getElem?.mp hk,Option.getD_some]
    change e∈[(site (n+k),f.a),(site (n+k),f.b),(site (n+k),f.c)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    have la : lift f.a=z f.a := ite_eq_left hv.1
    have lb : lift f.b=z f.b := ite_eq_left hv.2.1
    have lc : lift f.c=z f.c := ite_eq_left hv.2.2
    rcases hr with rfl|rfl|rfl
    · simpa only [H,la] using hw.1
    · simpa only [H,lb] using hw.2.1
    · simpa only [H,lc] using hw.2.2
  specialize ha hlegs
  change (((faces (entry j).id).map fun f => f.area lift).sum) ≤ _ at ha
  rw [hid] at ha
  have eq : (faces i.val).map (fun f => f.area lift) = (faces i.val).map (fun f => f.area z) := by
    apply List.map_congr_left
    intro f hf
    have hv := hh f hf
    have la : lift f.a = z f.a := ite_eq_left hv.1
    have lb : lift f.b = z f.b := ite_eq_left hv.2.1
    have lc : lift f.c = z f.c := ite_eq_left hv.2.2
    simp only [Face.area, la, lb, lc]
  rwa [eq] at ha

/-- The rational debit on each of the 214 bare/collared selections is paid by the
same faces, each with its actual common disk witness. Vertices may coincide. -/
theorem face_deficit (i : Fin 214) (z : Site→Point) (R : ℝ) (h : Covered (faces i.val) z R) :
    ((faces i.val).map fun f => f.area z).sum ≤
      (((faces i.val).length : ℝ)*maximumArea-(debit i.val : ℝ))*R^2 := by
  have hbase := uniform_sum (faces i.val) z R h
  cases hw : cost i.val with
  | none => simpa [debit,hw] using hbase
  | some w =>
    obtain ⟨j,hj⟩ := catalog_covers i (by simp [hw])
    have hid := Option.some.inj ((entry_lookup j).symm.trans hj)
    have hb:=actual_price j i hid z R h
    have hrow:=of_decide_eq_true (Bool.and_eq_true_iff.mp (table.property (j.cast table_size.symm))).1
    have lookup : budgets[(entry j).id]? = some (some (entry j).weights.sum) := hrow.2.2
    have hs : cost i.val = some (entry j).weights.sum := by
      simp only [cost, ← hid, lookup, Option.getD_some]
    have hs' := Option.some.inj (hs.symm.trans hw)
    rw [hs'] at hb
    by_cases hn : ((faces i.val).length : ℚ)*areaLower-(w : ℚ)/(den : ℚ)≤0
    · simpa [debit,hw,max_eq_left hn] using hbase
    · have he := not_le.mp hn
      simp only [debit, hw, max_eq_right he.le]
      push_cast
      have he' := mul_le_mul_of_nonneg_left areaLower_le (by positivity : 0≤((faces i.val).length : ℝ))
      have hd := mul_le_mul_of_nonneg_right he' (sq_nonneg R)
      nlinarith only [hb,hd]

end
end DiskCovering.N30.Lower.B17.BareCollar
