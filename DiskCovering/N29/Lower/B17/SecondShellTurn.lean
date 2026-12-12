module

public import DiskCovering.N29.Lower.B17.SecondFrontier
public import DiskCovering.Geometry.Basic.CyclicCarrierWinding
meta import DiskCovering.N29.Lower.B17.SecondFrontier
meta import DiskCovering.Geometry.Basic.CyclicCarrierWinding

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
open Geometry.Basic (dot length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile Geometry.Basic.SignedAngle
open scoped BigOperators
def lowKey (w : List Int) (i : Fin 10) : Key := (17+i.val,(fs w (17+i.val)).getD 2 85)
def highKey (w : List Int) (i : Fin 10) : Key := (17+(i.val+1)%10,(lowKey w i).2)
def states (w : List Int) : Bool :=
  letI : Decidable (∀ z∈([17,18,19]:List Nat), z∈fs w 27) := List.decidableBAll (fun z => z∈fs w 27) _
  letI : Decidable (∀ z∈([20,21,22]:List Nat), z∈fs w 31) := List.decidableBAll (fun z => z∈fs w 31) _
  decide (
  DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.layout w=true ∧
  (∀ i : Fin 10, (lowKey w i).2<17 ∧ (lowKey w i).1∈fs w (17+i.val) ∧ (lowKey w i).2∈fs w (17+i.val) ∧
    (highKey w i).1∈fs w (17+i.val)) ∧
  (List.ofFn (lowKey w) ++ List.ofFn (stop w)).Perm (List.ofFn (highKey w) ++ List.ofFn (start w)) ∧
  (∀ z∈[17,18,19],z∈fs w 27) ∧ (∀ z∈[20,21,22],z∈fs w 31))
theorem original_states : selected.all (fun i=>match words[i]? with | some w=>states w | none=>false)=true := by native_decide
theorem adjacent (a b : Bool) : ∀ j : Fin (walk a b).length,
    ((walk a b).get j).right=((walk a b).get (finRotate _ j)).left := by cases a <;> cases b <;> native_decide
theorem shell_labels (a b : Bool) : ∀ j : Fin (walk a b).length, 17≤((walk a b).get j).left ∧ ((walk a b).get j).left<27 := by
  cases a <;> cases b <;> native_decide

noncomputable section
theorem shell_far {w : List Int} {p : Nat→Point} (D : Ring w p) (route : states w=true) {v : Nat}
    (lo : 17≤v) (hi : v<27) : 1<length (p v) := by
  let i : Fin 10 := ⟨v-17,by omega⟩
  obtain ⟨owner,sh,ow,_⟩ := (of_decide_eq_true route).2.1 i
  have h := Fan.B17Unit22.FanProduct.shell_min D i ⟨_,owner⟩ ⟨sh,ow⟩
  have e : 17+i.val=v := by dsimp [i];omega
  rw [e] at h;linarith only [h]

theorem full_turn {w : List Int} {p : Nat→Point} (D : Ring w p) (route : states w=true) :
    (∑ i : Fin 10,value (p (17+i.val)) (p (17+(i.val+1)%10)))=2*Real.pi := by
  obtain ⟨lay,row,perm,_,_⟩ := of_decide_eq_true route
  have each (i : Fin 10) : phase p (lowKey w i)-phase p (highKey w i)=value (p (17+i.val)) (p (17+(i.val+1)%10)) := by
    obtain ⟨idx,aa,ow,bb⟩ := row i
    obtain ⟨o,f⟩ := D.common ⟨17+i.val,by omega⟩
    let u := (lowKey w i).2
    have half (j : Nat) (m : j∈fs w (17+i.val)) (h : 1<length (p j)) : 0<dot o (p j) :=
      dot_pos_of_common_disk (r:=1) (by norm_num) h (by rw [show sqDist o (p j)=sqDist (p j) o by dsimp [sqDist];ring];simpa using f _ m)
    have positive (k : Fin 10) : 1<length (p (17+k.val)) := shell_far D route (by omega) (by omega)
    have z := value_add_of_halfPlane (half _ aa (positive i))
      (half _ bb (positive ⟨(i.val+1)%10,Nat.mod_lt _ (by decide)⟩))
      (half u ow (by linarith only [(D.radial ⟨u,idx⟩).1]))
    change value (p (17+i.val)) (p u)-value (p (17+(i.val+1)%10)) (p u)=_
    change value (p (17+i.val)) (p (17+(i.val+1)%10))+value (p (17+(i.val+1)%10)) (p u)=
      value (p (17+i.val)) (p u) at z
    linarith only [z]
  have tally := (perm.map (phase p)).sum_eq
  simp only [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_def] at tally
  have full := total D lay
  unfold net at full;rw [Finset.sum_sub_distrib] at full
  simp_rw [←each,Finset.sum_sub_distrib]
  linarith only [full,tally]

theorem shell_walk {w : List Int} {p : Nat→Point} (D : Ring w p) (route : states w=true) (a b : Bool) :
    (∑ j : Fin (walk a b).length,value (p ((walk a b).get j).left) (p ((walk a b).get j).right))=2*Real.pi := by
  obtain ⟨_,_,_,one,two⟩ := of_decide_eq_true route
  have shortcut (h k j : Nat) (f : Fin 39) (near : ∀ x∈[h,k,j],x∈fs w f.val)
      (rng : ∀ x∈[h,k,j],17≤x ∧ x<27) : value (p h) (p k)+value (p k) (p j)=value (p h) (p j) := by
    obtain ⟨o,ho⟩ := D.common f
    have within (z : Nat) (v : z∈[h,k,j]) : 0<dot o (p z) := by
      apply dot_pos_of_common_disk (r:=1) (by norm_num) (shell_far D route (rng _ v).1 (rng _ v).2)
      rw [show sqDist o (p z)=sqDist (p z) o by dsimp [sqDist];ring];simpa using ho _ (near _ v)
    exact value_add_of_halfPlane (within _ (by simp)) (within _ (by simp)) (within _ (by simp))
  have x := shortcut 17 18 19 27 one (by decide)
  have y := shortcut 20 21 22 31 two (by decide)
  have W := full_turn D route
  norm_num [Fin.sum_univ_succ] at W
  let contribution (s : Step) := value (p s.left) (p s.right)
  change (∑ j : Fin (walk a b).length, contribution ((walk a b).get j))=_
  rw [←List.sum_ofFn]
  simp only [List.get_eq_getElem,List.ofFn_getElem_eq_map]
  cases a <;> cases b <;> simp [walk,contribution] <;> linarith only [W,x,y]

end
end DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
