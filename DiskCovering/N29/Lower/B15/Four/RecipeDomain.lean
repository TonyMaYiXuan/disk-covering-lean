module

public import DiskCovering.N29.Lower.B15.ThreeEarAddresses
public import DiskCovering.N29.Lower.B15.Four.IndexSeal

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
open DiskCovering.N29.Lower.Classification (FaceSet)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour

def counts : ℕ→ℕ→List (List ℕ)
  | 0,w=>if w=0 then [[]] else []
  | m+1,w=>(List.range (w+1)).flatMap fun a=>(counts m (w-a)).map (a::·)

theorem counts_mem (xs : List ℕ) : xs∈counts xs.length xs.sum:=by
  induction xs with
  | nil=>simp [counts]
  | cons a xs ih=>
    simp only [List.length_cons,List.sum_cons,counts,List.mem_flatMap,List.mem_map]
    exact ⟨a,List.mem_range.mpr (by omega),xs,by simpa using ih,rfl⟩

def candidate (k : Fin 4) (p : Corner k) (xs : List ℕ) (B : Finset ℕ) : Recipe:=
  ⟨k,p,fun i=>if h : i.val<xs.length then xs[i.val] else 0,B⟩

theorem recovered_recipe (R : Recipe) : candidate R.k R.offset (List.ofFn R.counts) R.ears=R := by
  cases R with
  | mk k a c e=>
    have eq : (fun i : Corner k=>if h : i.val<(List.ofFn c).length then (List.ofFn c)[i.val] else 0)=c:=by
      funext i
      simp [i.isLt]
    simp only [candidate,eq]

def shellRows (G : FaceSet 14):=G.filter (fun f=>f⊆Finset.univ.image shellId)
def degree (G : FaceSet 14) (j : Fin 4):=(G.filter (fun f=>deepId j∈f)).card

def Required (G : FaceSet 14):Prop:=
  G.card=16 ∧ (∀ j : Fin 4,4≤degree G j) ∧ (shellRows G).card≤2

instance (G : FaceSet 14) : Decidable (Required G):=by unfold Required;infer_instance

def admissible (G : FaceSet 14):=decide (Required G)

def rowOK (G : FaceSet 14):Bool:=(!admissible G) || (lookup G).isSome

def group (k : Fin 4) (p : Corner k) (w : ℕ):Bool:=
  (counts (sourceWalk.get k).length w).all (fun xs=>
    let S:=(Finset.range w).powersetCard (10-w)
    @decide (∀ B∈S,rowOK (candidate k p xs B).faces=true) (Finset.decidableDforallFinset (s:=S)))

theorem group_sound (R : Recipe) (valid : R.Valid) (needed : Required R.faces)
    (checked : group R.k R.offset R.width=true) : ∃ H : Hit,lookup R.faces=some H:=by
  let xs:=List.ofFn R.counts
  have member : xs∈counts (sourceWalk.get R.k).length R.width:=by
    simpa only [xs,List.length_ofFn,List.sum_ofFn,Tour.Recipe.width] using counts_mem xs
  have all:=of_decide_eq_true (List.all_eq_true.mp checked xs member)
  have bm : R.ears∈(Finset.range R.width).powersetCard (10-R.width):=by
    apply Finset.mem_powersetCard.mpr
    exact ⟨fun t tm=>Finset.mem_range.mpr (valid.2.2.2 t tm),by have:=valid.2.2.1;omega⟩
  have checkedRow:=all R.ears bm
  have eq:=recovered_recipe R
  change rowOK (candidate R.k R.offset (List.ofFn R.counts) R.ears).faces=true at checkedRow
  rw [eq] at checkedRow
  cases h : lookup R.faces with
  | none=>simp [rowOK,admissible,needed,h] at checkedRow
  | some i=>exact ⟨i,rfl⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
