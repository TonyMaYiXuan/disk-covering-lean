module

public import DiskCovering.N29.Lower.B16.K11.PortInput
public import DiskCovering.N29.Lower.Residual.Twelve.HermitianForm
public import DiskCovering.N29.Lower.B16.K11.CoreSource
public import DiskCovering.N29.Lower.Residual.EnergyOrdering
meta import DiskCovering.N29.Lower.B16.K11.PortInput
meta import DiskCovering.N29.Lower.Residual.Twelve.HermitianForm
meta import DiskCovering.N29.Lower.B16.K11.CoreSource
meta import DiskCovering.N29.Lower.Residual.EnergyOrdering

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
open Geometry.Basic (cross dot vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators
noncomputable section
abbrev V:=Fin 26
def co (x : Fin 13) : V:=Fin.castAdd 13 x
def shellNode (x : Shell) : V:=co (Fin.castAdd 2 x)
def witnessId (x : Fin 13) : V:=⟨13+x.val,by omega⟩
def mass (s : Shape) (p : Port) :=∑ e : Rod,fee s p e
def bonds (s : Shape) (p : Port) : Terms 26 :=all fun e : Rod=>
  weight (fee s p e) (atom (.sq (co (labelAt s e)) (witnessId (faceId e))))
def shellTerms (p : Port) : Terms 26 :=all fun i : Shell=>all fun j : Shell=>
  weight (rr p i j) (atom (.scalar (shellNode i) (shellNode j)))++weight (-(ii p i j:ℚ)) (atom (.determinant (shellNode i) (shellNode j)))
def form (s : Shape) (p : Port) : Terms 26:=weight (den p) (bonds s p)++
  weight (-(mass s p:ℚ)) (shellTerms p)++atom (.scalar (shellNode 0) (shellNode 0))
def rodAddress : Face × Fin 3 ≃ Rod := finProdFinEquiv

def compactBonds (s : Shape) (p : Port) : Terms 13 :=
  all fun f : Face =>
    starTerms (fun i => labelAt s (rodAddress (f,i))) (fun i => fee s p (rodAddress (f,i)))

def compactShell (p : Port) : Terms 13 := all fun i : Shell => all fun j : Shell =>
  weight (rr p i j) (atom (.scalar (Fin.castAdd 2 i) (Fin.castAdd 2 j))) ++
    weight (-(ii p i j:ℚ)) (atom (.determinant (Fin.castAdd 2 i) (Fin.castAdd 2 j)))

def compactForm (s : Shape) (p : Port) : Terms 13 :=
  weight (den p) (compactBonds s p) ++ weight (-(mass s p:ℚ)) (compactShell p) ++
    atom (.scalar (Fin.castAdd 2 (0:Shell)) (Fin.castAdd 2 (0:Shell)))

def checked (s : Shape) (p : Port) :=
  checkReindexed (Equiv.addRight (2 : Fin 13)) (compactForm s p)

private theorem face_rodAddress (f : Face) (i : Fin 3) : faceId (rodAddress (f,i)) = f := by
  apply Fin.ext
  change (i.val+3*f.val)/3 = f.val
  omega

private theorem compactBonds_le (s : Shape) (p : Port) (z : V → Point) :
    value (z ∘ co) (compactBonds s p) ≤ value z (bonds s p) := by
  simp only [compactBonds, bonds, value_all, value_weight, value_one, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value, Rat.cast_natCast]
  have lower (f : Face) : value (z ∘ co)
      (starTerms (fun i => labelAt s (rodAddress (f,i))) (fun i => fee s p (rodAddress (f,i)))) ≤
      ∑ i : Fin 3, (fee s p (rodAddress (f,i)):ℝ) *
        sqDist (z (co (labelAt s (rodAddress (f,i))))) (z (witnessId f)) := by
    apply starTerms_le
    have positive := prices s p (rodAddress (f,0))
    positivity
  apply (Finset.sum_le_sum (fun f _ => lower f)).trans_eq
  simpa only [Fintype.sum_prod_type, face_rodAddress] using
    Equiv.sum_comp rodAddress (fun e => (fee s p e:ℝ) *
      sqDist (z (co (labelAt s e))) (z (witnessId (faceId e))))

private theorem checked_nonnegative (s : Shape) (p : Port) (z : V → Point)
    (ok : checked s p = true) : 0 ≤ value z (form s p) := by
  have pass := checkReindexed_sound (L := compactForm s p) ok (z ∘ co)
  have same : value (z ∘ co) (compactShell p) = value z (shellTerms p) := by
    simp only [compactShell, shellTerms, value_all, value_append, value_weight, value_one,
      Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value, Function.comp_apply, shellNode]
  have lower := mul_le_mul_of_nonneg_left (compactBonds_le s p z)
    (show 0 ≤ (den p:ℝ) by positivity)
  simp only [compactForm, form, value_append, value_weight, value_one, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
    same, Function.comp_apply, shellNode, Rat.cast_natCast, Rat.cast_neg] at pass ⊢
  linarith only [pass, lower]

theorem positive (s : Shape) (p : Port) : 0<mass s p := by
  exact Finset.sum_pos (fun _ _=>prices _ _ _) Finset.univ_nonempty
theorem sums : ∀ k : Port,(∀ i,∑ j,rr k i j=0) ∧ (∀ j,∑ i,rr k i j=0) ∧
    (∀ i,∑ j,ii k i j=0) ∧ (∀ j,∑ i,ii k i j=0) :=by native_decide
def raw (k : Port) (z : Shell→Point) : ℝ :=
  ∑ i, ∑ j, ((rr k i j : ℝ) * dot (z i) (z j) - (ii k i j : ℝ) * cross (z i) (z j))

theorem shift (k : Port) (z : Shell→Point) (p : Point) : raw k (fun i=>vsub (z i) p)=raw k z := by
  obtain ⟨lr,rc,li,ic⟩:=sums k
  have R:=cancel (k:=fun i j=>(rr k i j:ℝ)) (fun i=>by exact_mod_cast lr i) (fun j=>by exact_mod_cast rc j)
    (fun i=> -dot (z i) p) (fun j=> -dot p (z j)) (dot p p)
  have I:=cancel (k:=fun i j=>(ii k i j:ℝ)) (fun i=>by exact_mod_cast li i) (fun j=>by exact_mod_cast ic j)
    (fun i=> -cross (z i) p) (fun j=> -cross p (z j)) (0:ℝ)
  have «local» (i j : Shell) :
      (rr k i j:ℝ)*dot (vsub (z i) p) (vsub (z j) p)-(ii k i j:ℝ)*cross (vsub (z i) p) (vsub (z j) p)=
      ((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))+
      (rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)-
      (ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0) := by dsimp [dot,cross,vsub];ring
  calc
    _=(raw k z+(∑ i,∑ j,(rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)))-
       (∑ i,∑ j,(ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0)) := by
          simp only [raw,«local»,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _=_ := by rw [R,I];ring

theorem grounded (s : Shape) (k : Port) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt s e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    let z' := fun i=>vsub (z i) (z (shellNode 0))
    z' (shellNode 0)=(0,0) ∧ value z' (bonds s k)≤(mass s k:ℝ)*r^2 ∧
    value z' (shellTerms k)=raw k (fun i=>z (shellNode i)) := by
  let p:=z (shellNode 0)
  let z' := fun i=>vsub (z i) p
  have pin : z' (shellNode 0)=(0,0) := by ext <;> simp [z',p,vsub]
  have lengths (i j : V) : sqDist (z' i) (z' j)=sqDist (z i) (z j) := by dsimp [z',vsub,sqDist];ring
  have star : value z' (bonds s k)≤(mass s k:ℝ)*r^2 := by
    simp only [bonds,value_all,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_natCast,lengths]
    simp only [mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (legs e) (Nat.cast_nonneg _))
  have term : value z' (shellTerms k)=raw k (fun i=>z (shellNode i)) := by
    simp only [shellTerms,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,
      neg_mul,←sub_eq_add_neg]
    exact shift k (fun i=>z (shellNode i)) p
  exact ⟨pin,star,term⟩

theorem upper (s : Shape) (k : Port) (ok : checked s k=true) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt s e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    raw k (fun i=>z (shellNode i))≤(den k:ℝ)*r^2 := by
  let z':=fun i=>vsub (z i) (z (shellNode 0))
  obtain ⟨pin,star,term⟩:=grounded s k z legs
  change z' (shellNode 0) = (0,0) at pin
  change value z' (bonds s k) ≤ (mass s k : ℝ) * r^2 at star
  change value z' (shellTerms k) = raw k (fun i => z (shellNode i)) at term
  have non:=checked_nonnegative s k z' ok
  simp only [form,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,pin,term,Rat.cast_neg,Rat.cast_natCast] at non
  have zero : dot (0,0) (0,0)=0 := by norm_num [dot]
  rw [zero,add_zero] at non
  have den_pos : 0<(den k:ℝ) := by exact_mod_cast read_ok.2 k
  have cash:=mul_le_mul_of_nonneg_left star den_pos.le
  have weight_pos : 0<(mass s k:ℝ) := by exact_mod_cast positive s k
  apply le_of_mul_le_mul_left (a := (mass s k : ℝ)) _ weight_pos
  nlinarith only [non,cash]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (cross dot)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment (spin)
open scoped BigOperators Classical
noncomputable section

theorem symmetry : ∀ (k : Port) (b : Bool) (s i j : Shell),
    rr k (spin b s i) (spin b s j)=rr k i j ∧
    ii k (spin b s i) (spin b s j)=(if b then -ii k i j else ii k i j) := by native_decide

theorem reindex (k : Port) (b : Bool) (s : Shell) (x : Shell→Point) :
    raw k (x∘spin b s)=raw k (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b∘x) :=by
  let m:=spin b s
  let y:=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b∘x
  have inject : Function.Injective m:=by
    intro i j h
    exact (by decide : ∀ (f : Bool) (t i j : Shell),spin f t i=spin f t j→i=j) b s i j h
  let E:=Equiv.ofBijective m ⟨inject,Finite.surjective_of_injective inject⟩
  let term:=fun i j=>(rr k i j:ℝ)*dot (y i) (y j)-(ii k i j:ℝ)*cross (y i) (y j)
  have row (i j : Shell) : (rr k i j:ℝ)*dot (x (m i)) (x (m j))-(ii k i j:ℝ)*cross (x (m i)) (x (m j))=term (E i) (E j):=by
    change _=(rr k (m i) (m j):ℝ)*dot (y (m i)) (y (m j))-(ii k (m i) (m j):ℝ)*cross (y (m i)) (y (m j))
    obtain ⟨a,c⟩:=symmetry k b s i j
    rw [a,c];cases b <;> simp [y,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross,dot]; ring
  unfold raw
  change (∑ i,∑ j,((rr k i j:ℝ)*dot (x (m i)) (x (m j))-(ii k i j:ℝ)*cross (x (m i)) (x (m j))))=∑ i,∑ j,term i j
  simp_rw [row]
  calc
    _ = ∑ i,∑ j,term (E i) j := Finset.sum_congr rfl (fun i _ => E.sum_comp (term (E i)))
    _ = _ := E.sum_comp (fun i => ∑ j,term i j)

variable {n k : ℕ} [NeZero k] {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d m r} {Q : Finset (Fin n)} {v : Fin k→Fin n} {h : k=11}
omit [NeZero k] in
theorem at_source (B : Attached D Q v h) (u : Port) (pass : checked B.index u=true) (mirror : Bool) :
    raw u (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror ∘ fun j=>d (B.label (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.shellSite j)))≤(den u:ℝ)*r^2 :=by
  have trueFace (f : Face) : faceAt B.index f∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.template B.index.val:=member B.index f
  choose w inside forAll using fun f=>B.witnesses _ (trueFace f)
  let y (j : Fin 13):=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror (d (B.label j))
  let z (a : V):=if hl:a.val<13 then y ⟨a.val,hl⟩ else Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror (w ⟨a.val-13,by omega⟩)
  have core (j : Fin 13) : z (co j)=y j:=by simp [z,co,j.isLt]
  have witness (f : Face) : z (witnessId f)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror (w f):=by simp [z,witnessId]
  have legs (j : Rod) : sqDist (z (co (labelAt B.index j))) (z (witnessId (faceId j)))≤r^2:=by
    rw [core,witness];dsimp only [y];rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    exact (forAll (faceId j)).1 _ ((corners B.index (faceId j)).2 j rfl)
  simpa only [shellNode,core,y,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.shellSite,Function.comp_def] using upper B.index u pass z legs

def Physical (v : Fin k→Fin n) (h : k=11) (d : Fin n→Point) (r : ℝ) : Prop:=
  ∀ u : Port,∀ (back : Bool) (s : Shell),raw u (fun j=>d (v ((finCongr h).symm (spin back s j))))≤(den u:ℝ)*r^2

omit [NeZero k] in
theorem original (B : Attached D Q v h) (paid : ∀ p : Port,checked B.index p=true) : Physical v h d r :=by
  intro u b s
  obtain ⟨t,start,order⟩:=(by native_decide : ∀ (b c : Bool) (s v : Shell),∃ (f : Bool) (z : Shell),
    ∀ j : Shell,spin b s (spin c v j)=spin f z j) B.backwards b B.start s
  let x := fun j=>d (B.label (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.shellSite j))
  have root : (fun j=>d (v ((finCongr h).symm (spin b s j))))=x∘spin t start:=by
    funext j;rw [B.shell,order];rfl
  rw [root,reindex]
  exact at_source B u (paid u) t
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
