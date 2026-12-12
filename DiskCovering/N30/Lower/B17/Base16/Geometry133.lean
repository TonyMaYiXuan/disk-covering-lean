module

public import DiskCovering.N30.Lower.B17.Base16.Geometry132
meta import DiskCovering.N30.Lower.B17.Base16.Geometry132
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def representative (k : ℕ) (p : Shape) := if key p≤key (flip k p) then p else flip k p
def chosenMode (k : ℕ) (p : Shape) :=priceMode k (representative k p)

def marked (k : ℕ) (p : Shape) : Bool:=
  let q:=representative k p
  decide (shape (key q)=q ∧ ∃ i : Fin 31,words[i.val]?=some [k,key q]) &&
    (decide (q=p) || moveOK k p)

set_option maxRecDepth 100000 in
theorem marked_all : (shapes 4).all (marked 4)=true ∧ (shapes 5).all (marked 5)=true:=by native_decide

theorem forbidden {k : ℕ} (size : k=4 ∨ k=5) (p : Shape) (hp : p∈shapes k) (z : Site→Point)
    (r : ℝ) (r0 : 0≤r) (rU : r≤(unitCap:ℝ)) (unit : sqNorm (z (reversedNode k p (pin 0)))=sqNorm (z (pin 0)))
    (fund : 8*(floorCap:ℝ)≤valuation z objective) (paid : ∀ b∈prices k p (chosenMode k p),Fits z r b) : False:=by
  have all:=size.elim (fun e=>e.symm ▸ marked_all.1) (fun e=>e.symm ▸ marked_all.2)
  obtain ⟨lookup,move⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p hp)
  let q:=representative k p
  obtain ⟨decode,i,hi⟩:=of_decide_eq_true lookup
  have tags:=Option.some.inj ((entry_word i).symm.trans hi)
  have kk : (entry i).shape=k:=List.cons.inj tags |>.1
  have kp : (entry i).shift=key q:=(List.cons.inj (List.cons.inj tags).2).1
  have yes:=entry_checked i
  unfold checkRow at yes
  rw [kk,kp,decode] at yes
  rcases Bool.or_eq_true_iff.mp move with eq|move
  · have same : q=p:=of_decide_eq_true eq
    apply DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rejectFor _ z r r0 rU _ yes _ fund
    change ∀b∈prices k q (priceMode k q),Fits z r b
    change ∀b∈prices k p (priceMode k q),Fits z r b at paid
    rw [same] at paid ⊢
    exact paid
  · by_cases same : key p≤key (flip k p)
    · have eq : q=p:=ite_eq_left same
      apply DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rejectFor _ z r r0 rU _ yes _ fund
      change ∀b∈prices k q (priceMode k q),Fits z r b
      change ∀b∈prices k p (priceMode k q),Fits z r b at paid
      rw [eq] at paid ⊢
      exact paid
    · have eq : q=flip k p:=ite_eq_right same
      have p' : ∀b∈prices k p (priceMode k (flip k p)),Fits z r b:=by
        simpa only [chosenMode,representative,ite_eq_right same] using paid
      obtain ⟨objective,fees⟩:=transport k p move z r unit fund p'
      dsimp only [q] at eq
      rw [eq] at yes
      exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rejectFor _ _ r r0 rU _ yes fees objective

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Double.Source
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

def number (s : Strip) (v : ℕ) :=
  if v<32 then v-16 else 16+(if v=32 then marker s else if v=35 then marker s-1
    else if v=36 then marker s+1 else v-40)

def mask (s : Strip) (t : Tri) : Finset ℕ:=(corners t).toFinset.image (number s)
def uniqueFaces (s : Strip) : Bool:=
  decide ((selected s).map (mask s)).Nodup &&
  (selected s).all (fun t=>(corners t).all fun u=>decide (number s u<16+s.word.length)) &&
  (List.range s.word.length).all (fun j=>decide (number s (shell s j)=16+j))

private theorem checked_keys : (List.finRange 73).all (fun i=>uniqueFaces (key i))=true:=by native_decide

theorem masks_distinct (i : Fin 73) : ((selected (key i)).map (mask (key i))).Nodup:=by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked_keys i (List.mem_finRange i))).1).1

theorem inside_mask (i : Fin 73) (t : Tri) (hit : t∈selected (key i)) {v : ℕ} (hv : v∈mask (key i) t) :
    v<16+(key i).word.length:=by
  have checks:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked_keys i (List.mem_finRange i))).1).2
  have read:=List.all_eq_true.mp checks t hit
  obtain ⟨u,mem,rfl⟩:=Finset.mem_image.mp hv
  exact of_decide_eq_true (List.all_eq_true.mp read u (List.mem_toFinset.mp mem))

def known (s : Strip) (v : ℕ) : Bool:=decide (16≤v ∧ v<32) ||
  (List.range s.word.length).any (fun j=>decide (v=shell s j))

private theorem all_known : (List.finRange 73).all (fun i=>(selected (key i)).all
    (fun t=>(corners t).all (known (key i))))=true:=by native_decide

theorem known_site (i : Fin 73) {t : Tri} (ht : t∈selected (key i)) {v : ℕ} (hv : v∈corners t) :
    (16≤v ∧ v<32) ∨ ∃j : ℕ,j<(key i).word.length ∧ v=shell (key i) j:=by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_known i (List.mem_finRange i)) t ht) v hv
  rcases Bool.or_eq_true_iff.mp h with o|q
  · exact Or.inl (of_decide_eq_true o)
  · obtain ⟨j,hj,e⟩:=List.any_eq_true.mp q
    exact Or.inr ⟨j,List.mem_range.mp hj,of_decide_eq_true e⟩

theorem shell_number (i : Fin 73) {j : ℕ} (h : j<(key i).word.length) : number (key i) (shell (key i) j)=16+j:=by
  have checks:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_keys i (List.mem_finRange i))).2
  exact of_decide_eq_true (List.all_eq_true.mp checks j (List.mem_range.mpr h))

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} {m : ℕ}
variable (R : Ring D a x m) (rev : Bool) (hb : D.B=16) {s : Strip} (U : Window R rev s)

def siteName (v : ℕ) : Fin D.m:=if v<16 then D.boundary.owner (ownerIndex (a:=a) rev hb (v:Fin 16))
  else R.shell (shellNumber R rev U (v-16))

theorem owner_injective : Function.Injective (ownerIndex (a:=a) rev hb):=by
  intro u v same
  have cast:=(finCongr hb.symm).injective same
  cases rev
  · change Fin.cast hb a+u=Fin.cast hb a+v at cast
    exact add_left_cancel cast
  · change Fin.cast hb a+3-u=Fin.cast hb a+3-v at cast
    linear_combination -cast

theorem shell_index_injective {i j : ℕ} (hi : i<s.word.length) (hj : j<s.word.length)
    (same : shellNumber R rev U i=shellNumber R rev U j) : i=j:=by
  have lengths : s.word.length=U.core.length:=(of_decide_eq_true (Bool.and_eq_true_iff.mp U.map_index).1).1
  have total : R.K=U.pre.length+U.core.length+U.post.length:=by simpa [runWord,Nat.add_assoc] using congrArg List.length U.split
  have eq:=congrArg Fin.val ((order R rev).injective same)
  change (U.pre.length+i)%R.K=(U.pre.length+j)%R.K at eq
  simpa only [Nat.mod_eq_of_lt (by omega : U.pre.length+i<R.K),
    Nat.mod_eq_of_lt (by omega : U.pre.length+j<R.K),Nat.add_left_cancel_iff] using eq

theorem names_injective {i j : ℕ} (hi : i<16+s.word.length) (hj : j<16+s.word.length)
    (same : siteName R rev hb U i=siteName R rev hb U j) : i=j:=by
  by_cases li : i<16 <;> by_cases lj : j<16
  · simp only [siteName,ite_eq_left li,ite_eq_left lj] at same
    have eq:=congrArg Fin.val (owner_injective (a:=a) rev hb (D.boundary.owner_injective same))
    simpa only [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt li,Nat.mod_eq_of_lt lj] using eq
  · simp only [siteName,ite_eq_left li,ite_eq_right lj] at same
    exact (shell_ne R _ _ same.symm).elim
  · simp only [siteName,ite_eq_right li,ite_eq_left lj] at same
    exact (shell_ne R _ _ same).elim
  · simp only [siteName,ite_eq_right li,ite_eq_right lj] at same
    have eq:=shell_index_injective R rev U (by omega) (by omega) (R.shell.injective same)
    omega

theorem physical_masks {i : Fin 73} (U : Window R rev (key i)) (t q : Tri)
    (ht : t∈selected (key i)) (hq : q∈selected (key i))
    (eq : (mask (key i) t).image (siteName R rev hb U)=(mask (key i) q).image (siteName R rev hb U)) :
    mask (key i) t=mask (key i) q:=by
  have directed {t q : Tri} (tmem : t∈selected (key i)) (qmem : q∈selected (key i))
      (covers : (mask (key i) t).image (siteName R rev hb U)⊆(mask (key i) q).image (siteName R rev hb U)) :
      mask (key i) t⊆mask (key i) q:=by
    intro u hu
    obtain ⟨v,hv,match'⟩:=Finset.mem_image.mp (covers (Finset.mem_image_of_mem _ hu))
    exact names_injective R rev hb U (inside_mask i q qmem hv) (inside_mask i t tmem hu) match' ▸ hv
  exact Finset.Subset.antisymm (directed ht hq eq.le) (directed hq ht eq.ge)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
