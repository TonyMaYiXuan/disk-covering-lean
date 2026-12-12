module

public import DiskCovering.N25.Lower.Exact.LinearCertificate



@[expose] public section

/-!
Sequential semantic certification of sparse linear programs.  A primitive
row may depend on derived facts with index strictly below its declared
first-use stage.  Every combination checks that all primitive rows it uses
have already reached that stage.  Strong induction proves the derived
facts, then every primitive, before the original closing certificate is
consumed.  Thus a later fact can never justify an earlier primitive.
-/

namespace DiskCovering.N25.Lower.Exact.LinearCertificate

def stageRows (p : Program) (stage : Nat) : Array Row :=
  Array.ofFn (fun i : Fin (p.primitive.size+stage) =>
    if h:i.val<p.primitive.size then p.primitive[i.val]
    else (p.derived.getD (i.val-p.primitive.size) default).row)

def checkStage (p : Program) (firstUse : Array Nat)
    (j : Fin p.derived.size) : Bool :=
  checkCombination p.box (stageRows p j.val) p.derived[j] &&
    decide (∀ t : Fin p.derived[j].terms.size,
      p.derived[j].terms[t].1<p.primitive.size →
        firstUse.getD p.derived[j].terms[t].1 0≤j.val)

def checkStages (p : Program) (firstUse : Array Nat) : Bool :=
  decide (firstUse.size=p.primitive.size ∧
    ∀ i : Fin p.primitive.size,firstUse.getD i.val 0≤p.derived.size) &&
      (List.finRange p.derived.size).all (checkStage p firstUse)

theorem checkStages_stage {p : Program} {firstUse : Array Nat}
    (h:checkStages p firstUse=true) (j : Fin p.derived.size) :
    checkStage p firstUse j=true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (by simp)

theorem getRow_stage_primitive (p : Program) (stage i : Nat)
    (hi:i<p.primitive.size) :
    getRow (stageRows p stage) i=p.primitive[i] := by
  simp [getRow,stageRows,hi,show i<p.primitive.size+stage by omega]

theorem getRow_stage_derived (p : Program) (stage i : Nat)
    (hi:i<stage) (hp:i<p.derived.size) :
    getRow (stageRows p stage) (p.primitive.size+i)=p.derived[i].row := by
  simp [getRow,stageRows,hp,
    show p.primitive.size+i<p.primitive.size+stage by omega]

noncomputable section

/-- The semantic contract for one primitive uses only its strictly earlier
derived facts.  Its finite row binding may reject any unavailable fact. -/
def StageSemantics (p : Program) (firstUse : Array Nat)
    (x : Fin p.box.lower.size→ℝ) : Prop :=
  ∀ i : Fin p.primitive.size,
    (∀ j : Fin p.derived.size,j.val<firstUse.getD i.val 0 →
      p.derived[j].row.Holds x) → p.primitive[i].Holds x

theorem staged_derived_sound (p : Program) (firstUse : Array Nat)
    (h:checkStages p firstUse=true) (x : Fin p.box.lower.size→ℝ)
    (hx:p.box.Contains x) (hsemantic:StageSemantics p firstUse x) :
    ∀ j : Fin p.derived.size,p.derived[j].row.Holds x := by
  have all : ∀ k : Nat,∀ hk:k<p.derived.size,p.derived[k].row.Holds x := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let j : Fin p.derived.size:=⟨k,hk⟩
      have hs:=Bool.and_eq_true_iff.mp (checkStages_stage h j)
      have htime:=of_decide_eq_true hs.2
      have hfinite:=of_decide_eq_true hs.1
      apply combination_sound_selected p.box (stageRows p k) p.derived[j] hs.1 x hx
      intro t
      let n:=p.derived[j].terms[t].1
      change (getRow (stageRows p k) n).Holds x
      have hn : n<(stageRows p k).size:=(hfinite.2.1 t).1
      have hn' : n<p.primitive.size+k:=by simpa [stageRows] using hn
      by_cases hprim:n<p.primitive.size
      · rw [getRow_stage_primitive p k n hprim]
        apply hsemantic ⟨n,hprim⟩
        intro q hq
        dsimp at hq
        have ht : firstUse.getD n 0≤k :=
          htime t hprim
        exact ih q.val (by omega) q.isLt
      · have hd:n-p.primitive.size<k:=by omega
        have hidx:n=p.primitive.size+(n-p.primitive.size):=by omega
        have hd' : n-p.primitive.size<p.derived.size:=by omega
        rw [hidx,getRow_stage_derived p k (n-p.primitive.size) hd hd']
        exact ih (n-p.primitive.size) hd hd'
  intro j
  exact all j.val j.isLt

theorem staged_primitive_sound (p : Program) (firstUse : Array Nat)
    (h:checkStages p firstUse=true) (x : Fin p.box.lower.size→ℝ)
    (hx:p.box.Contains x) (hsemantic:StageSemantics p firstUse x) :
    ∀ r∈p.primitive.toList,r.Holds x := by
  have hd:=staged_derived_sound p firstUse h x hx hsemantic
  intro r hr
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hr
  let j : Fin p.primitive.size:=⟨i.val,by simp⟩
  have hj:p.primitive[j]=r:=by simpa [j] using hi
  rw [←hj]
  exact hsemantic j (fun k _=>hd k)

theorem staged_program_excludes (p : Program) (firstUse : Array Nat)
    (h:checkStages p firstUse=true) (hc:checkProgram p=true)
    (x : Fin p.box.lower.size→ℝ) (hx:p.box.Contains x)
    (hsemantic:StageSemantics p firstUse x) : False :=
  program_excludes p hc x hx (staged_primitive_sound p firstUse h x hx hsemantic)


end
end DiskCovering.N25.Lower.Exact.LinearCertificate
