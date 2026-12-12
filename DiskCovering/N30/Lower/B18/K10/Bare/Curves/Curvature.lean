module

public import DiskCovering.Energy.Analytic.CosineCurvature

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature
open DiskCovering.Energy

noncomputable section
def controls (a b m : ℝ) := ∀x∈Set.Icc (min a b) (max a b),m≤Real.cos x
def cover (a d : ℝ) : List ℝ→Prop
  | []=>True
  | m::ms=>controls a (a+d) m ∧ cover (a+d) d ms

def moment : List ℝ→ℝ
  | []=>0
  | m::ms=>(2*(ms.length:ℝ)+1)*m+moment ms

theorem step {a d m : ℝ} (ok : controls a (a+d) m) :
    1-Real.cos a+Real.sin a*d+m/2*d^2≤1-Real.cos (a+d) ∧
    Real.sin a*d+m*d^2≤Real.sin (a+d)*d:=by
  have f:=Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature
    (min_le_left a (a+d)) (le_max_left a (a+d)) (min_le_right a (a+d)) (le_max_right a (a+d)) ok
  have g:=Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature
    (min_le_right a (a+d)) (le_max_right a (a+d)) (min_le_left a (a+d)) (le_max_left a (a+d)) ok
  constructor <;> nlinarith only [f,g]

theorem chain (a d : ℝ) (ms : List ℝ) (ok : cover a d ms) :
    1-Real.cos a+(ms.length:ℝ)*Real.sin a*d+moment ms/2*d^2≤
      1-Real.cos (a+(ms.length:ℝ)*d):=by
  induction ms generalizing a with
  | nil=>simp [moment]
  | cons m ms ih=>
    obtain ⟨head,tail⟩:=ok
    obtain ⟨fa,sa⟩:=step head
    have grad:=mul_le_mul_of_nonneg_left sa (show 0≤(ms.length:ℝ) by positivity)
    have endpt:a+d+(ms.length:ℝ)*d=a+((ms.length:ℝ)+1)*d:=by ring
    have h:=ih (a+d) tail
    rw [endpt] at h
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,moment]
    linarith only [h,fa,grad]

def tube (a lo hi : ℚ) (n j : Nat) :=
  let z:ℚ:=(j+1)/(n:ℚ)
  (min a (a+(lo-a)*z),max a (a+(hi-a)*z))

def verifies (a lo hi : ℚ) (ms : List ℚ) :=
  ms.zipIdx.all fun (m,j)=>Energy.Analytic.CosineCurvature.check (tube a lo hi ms.length j).1
    (tube a lo hi ms.length j).2 m

private theorem endpoint {a x lo hi : ℝ} {v u : ℝ} (l : lo≤x) (h : x≤hi)
    (vv : 0≤v) (vu : v≤u) :
    min a (a+(lo-a)*u)≤a+(x-a)*v ∧ a+(x-a)*v≤max a (a+(hi-a)*u):=by
  constructor
  · by_cases small:x≤a
    · apply (min_le_right _ _).trans
      nlinarith only [mul_le_mul_of_nonneg_right l (vv.trans vu),mul_le_mul_of_nonpos_left vu (sub_nonpos.mpr small)]
    · exact (min_le_left _ _).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) vv])
  · by_cases large:a≤x
    · apply le_trans _ (le_max_right _ _)
      nlinarith only [mul_le_mul_of_nonneg_right h (vv.trans vu),mul_le_mul_of_nonneg_left vu (sub_nonneg.mpr large)]
    · apply le_trans _ (le_max_left _ _)
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge large)) vv]

theorem checked_cover (a lo hi : ℚ) (ms : List ℚ) (nonempty : ms.length≠0) (ok : verifies a lo hi ms=true)
    (x : ℝ) (l : (lo:ℝ)≤x) (h : x≤(hi:ℝ)) :
    cover (2*Real.pi*a) (2*Real.pi*(x-a)/(ms.length:ℝ)) (ms.map (fun u=>(u:ℝ))) :=by
  let n:=ms.length
  let d:=2*Real.pi*(x-a)/(n:ℝ)
  have pos:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero nonempty
  have localBound (j : Nat) (small:j<n) :
      controls (2*Real.pi*a+(j:ℝ)*d) (2*Real.pi*a+(j:ℝ)*d+d) ((ms[j]'small:ℚ):ℝ):=by
    have inList:((ms[j]'small),j)∈ms.zipIdx:=by
      exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem small)
    have hk:=List.all_eq_true.mp ok _ inList
    let t:=tube a lo hi n j
    have one (b : ℝ) (v : 0≤b) (u : b≤((j:ℝ)+1)/(n:ℝ)) :
        (t.1:ℝ)≤a+(x-a)*b ∧ a+(x-a)*b≤(t.2:ℝ):=by
      have bound := endpoint (a := (a : ℝ)) l h v u
      dsimp only [t, tube]
      push_cast
      norm_num at bound ⊢
      exact bound
    have h₁:=one ((j:ℝ)/(n:ℝ)) (by positivity) (div_le_div_of_nonneg_right (by linarith) pos.le)
    have h₂:=one (((j:ℝ)+1)/(n:ℝ)) (by positivity) le_rfl
    have hp:0≤2*Real.pi:=by positivity
    have c₁ : 2*Real.pi*a+(j:ℝ)*d=2*Real.pi*(a+(x-a)*((j:ℝ)/(n:ℝ))):=by dsimp [d];ring
    have c₂ : 2*Real.pi*a+(j:ℝ)*d+d=2*Real.pi*(a+(x-a)*(((j:ℝ)+1)/(n:ℝ))):=by dsimp [d];ring
    intro z hz
    rw [c₂, c₁] at hz
    exact Energy.Analytic.CosineCurvature.radian_check_sound t.1 t.2 _ hk
      ⟨(le_min (mul_le_mul_of_nonneg_left h₁.1 hp) (mul_le_mul_of_nonneg_left h₂.1 hp)).trans hz.1,
        hz.2.trans (max_le (mul_le_mul_of_nonneg_left h₁.2 hp) (mul_le_mul_of_nonneg_left h₂.2 hp))⟩
  have build (rest : List ℚ) (j : Nat)
      (known : ∀i : Fin rest.length,controls (2*Real.pi*a+((j+i.val:Nat):ℝ)*d)
        (2*Real.pi*a+((j+i.val:Nat):ℝ)*d+d) ((rest[i.val]:ℚ):ℝ)) :
      cover (2*Real.pi*a+(j:ℝ)*d) d (rest.map (fun u=>(u:ℝ))):=by
    induction rest generalizing j with
    | nil=>trivial
    | cons k ks ih=>
      have first:=known ⟨0,by simp⟩
      have other : ∀i : Fin ks.length,controls (2*Real.pi*a+(((j+1)+i.val:Nat):ℝ)*d)
          (2*Real.pi*a+(((j+1)+i.val:Nat):ℝ)*d+d) ((ks[i.val]:ℚ):ℝ):=by
        intro i
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using known i.succ
      have eq:2*Real.pi*a+(j:ℝ)*d+d=2*Real.pi*a+((j+1:Nat):ℝ)*d:=by push_cast;ring
      exact ⟨by simpa using first,by rw [eq];exact ih (j+1) other⟩
  simpa [d,n] using build ms 0 (fun i=>by simpa using localBound i.val i.isLt)

theorem pair (a x : ℝ) (ms : List ℝ) (w : ℝ) (hw : 0≤w)
    (positive : 0<(ms.length:ℝ))
    (checks : cover (2*Real.pi*a) (2*Real.pi*(x-a)/(ms.length:ℝ)) ms) :
    2*w*(1-Real.cos (2*Real.pi*a))+
      w*(4*Real.pi*Real.sin (2*Real.pi*a))*(x-a)+
      w*moment ms/(ms.length:ℝ)^2*(2*Real.pi*(x-a))^2≤2*w*(1-Real.cos (2*Real.pi*x)):=by
  have h:=chain (2*Real.pi*a) (2*Real.pi*(x-a)/(ms.length:ℝ)) ms checks
  have last:2*Real.pi*a+(ms.length:ℝ)*(2*Real.pi*(x-a)/(ms.length:ℝ))=2*Real.pi*x:=by
    field_simp [ne_of_gt positive]
    ring
  rw [last] at h
  calc
    _ = 2*w*(1-Real.cos (2*Real.pi*a)+(ms.length:ℝ)*Real.sin (2*Real.pi*a)*
      (2*Real.pi*(x-a)/(ms.length:ℝ))+moment ms/2*(2*Real.pi*(x-a)/(ms.length:ℝ))^2):=by
      field_simp [ne_of_gt positive]
      ring
    _ ≤ _ :=mul_le_mul_of_nonneg_left h (by positivity)

/-- Trade a nonnegative part of the curvature against the secant of the
square on the actual interval. The remaining signed squares are combined
over all pairs before the matrix test. -/
theorem compensate {x a l h w beta curv q dlo dhi c energy : ℝ}
    (span : l≤x ∧ x≤h) (gap : -1≤x-a) (weight : 0≤w) (nonnegative : 0≤beta)
    (floorQ : q≤w*curv+beta) (upperCos : Real.cos (2*Real.pi*a)≤c)
    (deriv : dlo≤4*Real.pi*Real.sin (2*Real.pi*a) ∧ 4*Real.pi*Real.sin (2*Real.pi*a)≤dhi)
    (paid : 2*w*(1-Real.cos (2*Real.pi*a))+
      w*(4*Real.pi*Real.sin (2*Real.pi*a))*(x-a)+w*curv*(2*Real.pi*(x-a))^2≤energy) :
    w*(2-2*c-(dhi-dlo)) + beta*(1936/49)*(l-a)*(h-a)+
      (w*dlo-beta*(1936/49)*(l+h-2*a))*(x-a)+q*(2*Real.pi*(x-a))^2≤energy:=by
  let D:=4*Real.pi*Real.sin (2*Real.pi*a)
  have derr:(dlo*(x-a)-(dhi-dlo))≤D*(x-a):=by
    have z:=mul_nonneg (show 0≤D-dlo from sub_nonneg.mpr deriv.1) (show 0≤x-a+1 by linarith)
    dsimp [D] at z ⊢
    linarith only [z,deriv.2]
  have linear:=mul_le_mul_of_nonneg_left derr weight
  have cosPaid:=mul_le_mul_of_nonneg_left upperCos (show 0≤2*w by positivity)
  have qBound:=mul_le_mul_of_nonneg_right floorQ (sq_nonneg (2*Real.pi*(x-a)))
  have piUpper:Real.pi<22/7:=by linarith only [Real.pi_lt_d6]
  have square:(2*Real.pi)^2≤1936/49:=by
    nlinarith only [mul_nonneg (show 0≤22/7-Real.pi by linarith)
      (show 0≤22/7+Real.pi by linarith only [Real.pi_pos])]
  have piSq:=mul_le_mul_of_nonneg_right square (sq_nonneg (x-a))
  have secant:=mul_nonneg (sub_nonneg.mpr span.1) (sub_nonneg.mpr span.2)
  have error:(2*Real.pi*(x-a))^2≤(1936/49)*((l+h-2*a)*(x-a)-(l-a)*(h-a)):=by
    nlinarith only [piSq,secant]
  have nonnegPaid:=mul_le_mul_of_nonneg_left error nonnegative
  dsimp [D] at linear
  linarith only [linear,cosPaid,qBound,nonnegPaid,paid]

end
end DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature
