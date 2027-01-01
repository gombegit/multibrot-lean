/- Every finite literal word of the actual center inverse branches,
with exact physical internal and external action. -/
module
public import GeneralMultibrot.UnboundedActualSiblingDigitSystem
public import GeneralMultibrot.UnboundedActualSiblingWordLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingWords
open UnboundedActualSiblingDigitSystem UnboundedActualSiblingWordLimit
open CenterPhaseDynamics ActualDynamicalRayOrder ActualDynamicalRaySectors ActualRayStripPullback
set_option maxHeartbeats 3000000

def internalCode {d:ℕ}:List (Fin d)→ℕ
  | []=>0
  | j::w=>j.val*d^w.length+internalCode w

def externalCode {d:ℕ} (n:ℕ) (a:Fin d→ℤ):List (Fin d)→ℤ
  | []=>0
  | j::w=>a j*(d:ℤ)^(n*w.length)+externalCode n a w

def inverseWord {d:ℕ} (g:Fin d→ℂ→ℂ):List (Fin d)→ℂ→ℂ
  | []=>id
  | j::w=>g j ∘ inverseWord g w

theorem internalCode_lt {d:ℕ} (hd:2≤d) (w:List (Fin d)):
    internalCode w<d^w.length := by
  induction w with
  | nil=>simp [internalCode]
  | cons j w ih=>
    simp only [internalCode,List.length_cons,pow_succ]
    calc j.val*d^w.length+internalCode w < (j.val+1)*d^w.length := by rw [Nat.add_mul,one_mul];omega
         _≤d^w.length*d:=by
           rw [show d^w.length*d=d*d^w.length by ring]
           exact Nat.mul_le_mul_right _ j.isLt

structure WordAction {d n:ℕ} {hd:2≤d} {c:ℂ} {G:MarkedPhaseFamily d n c} {A B:ℝ}
    (D:Digits d n hd c G A B) (w:List (Fin d)) : Prop where
  holo:DifferentiableOn ℂ (inverseWord D.g w) D.Ω
  maps:MapsTo (inverseWord D.g w) D.Ω D.Ω
  ret:∀ z∈D.Ω,(criticalIter d c)^[n*w.length] (inverseWord D.g w z)=z
  inner:∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
    inverseWord D.g w (G.H 1 (((r^(d^w.length):ℝ):ℂ)*phaseAngle t))=
      G.H 1 ((r:ℂ)*phaseAngle ((internalCode w+t)/(d:ℝ)^w.length))
  outer:∀ s>0,∀ θ∈Ioo A B,
    inverseWord D.g w (physicalStrip hd c (s,θ))=
      physicalStrip hd c (s/(d:ℝ)^(n*w.length),
        (externalCode n D.a w+θ)/(d:ℝ)^(n*w.length))
  ext_maps:∀ θ∈Ioo A B,(externalCode n D.a w+θ)/(d:ℝ)^(n*w.length)∈Ioo A B

theorem actual_word_action {d n:ℕ} {hd:2≤d} {c:ℂ} {G:MarkedPhaseFamily d n c} {A B:ℝ}
    (D:Digits d n hd c G A B) (w:List (Fin d)) : WordAction D w := by
  have hd0:(0:ℝ)<d:=by exact_mod_cast (show 0<d by omega)
  induction w with
  | nil=>
    refine ⟨differentiableOn_id,mapsTo_id _,?_,?_,?_,?_⟩ <;> simp [inverseWord,internalCode,externalCode]
  | cons j w ih=>
    refine ⟨(D.holo j).comp ih.holo ih.maps,(D.maps j).comp ih.maps,?_,?_,?_,?_⟩
    · intro z hz
      rw [List.length_cons,Nat.mul_succ,iterate_add_apply]
      change (criticalIter d c)^[n*w.length] ((criticalIter d c)^[n] (D.g j (inverseWord D.g w z)))=z
      rw [D.ret j _ (ih.maps hz),ih.ret z hz]
    · intro r hr t ht
      have hu:(internalCode w+t)/(d:ℝ)^w.length∈Ioo (0:ℝ) 1:=by
        have hJ:(internalCode w:ℝ)+1≤(d:ℝ)^w.length:=by exact_mod_cast internalCode_lt hd w
        refine ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht.1) (pow_pos hd0 _),(div_lt_one (pow_pos hd0 _)).2 (by linarith [ht.2])⟩
      have hr':r^d∈Ioc (0:ℝ) 1:=⟨pow_pos hr.1 _,pow_le_one₀ hr.1.le hr.2⟩
      simp only [inverseWord,Function.comp_apply,List.length_cons,internalCode]
      rw [pow_succ,mul_comm (d^w.length),pow_mul,ih.inner _ hr' _ ht,D.internal j r hr _ hu]
      congr 2
      push_cast
      rw [pow_succ]
      field_simp
      ring
    · intro s hs θ hθ
      simp only [inverseWord,Function.comp_apply,List.length_cons,Nat.mul_succ,externalCode]
      rw [ih.outer _ hs _ hθ,D.external j _ (div_pos hs (pow_pos hd0 _)) _ (ih.ext_maps θ hθ)]
      congr 1
      apply Prod.ext
      · rw [pow_add]
        field_simp
      · push_cast
        rw [pow_add]
        field_simp
        ring
    · intro θ hθ
      simp only [externalCode,List.length_cons,Nat.mul_succ]
      have he : ((D.a j:ℝ)*(d:ℝ)^(n*w.length)+externalCode n D.a w+θ)/(d:ℝ)^(n*w.length+n)=
          (D.a j+(externalCode n D.a w+θ)/(d:ℝ)^(n*w.length))/(d:ℝ)^n:=by
        rw [pow_add]
        field_simp
        ring
      push_cast
      rw [he]
      exact D.ext_maps j _ (ih.ext_maps θ hθ)

/-- Every literal finite-word exterior angle lying in the parent
characteristic strip lands at its actual internal boundary mark. -/
theorem actual_word_landing {d n:ℕ} {hd:2≤d} {c:ℂ} {G:MarkedPhaseFamily d n c} {A B:ℝ}
    (hn:2≤n) (hc:IsCenter d c n)
    (D:Digits d n hd c G A B) (w:List (Fin d)) (hw:0<w.length)
    (hExt:(externalCode n D.a w:ℝ)/((d:ℝ)^(n*w.length)-1)∈Ioo A B):
    Tendsto (fun t=>physicalStrip hd c (t,(externalCode n D.a w:ℝ)/((d:ℝ)^(n*w.length)-1)))
      (𝓝[>]0) (𝓝 (G.H 1 (phaseAngle ((internalCode w:ℝ)/((d:ℝ)^w.length-1))))) := by
  have hW:=actual_word_action D w
  have hD:2≤d^w.length:=by
    have he:d≤d^w.length:=by
      conv_lhs=>rw [←pow_one d]
      exact Nat.pow_le_pow_right (by omega) hw
    omega
  have hIn:=hW.inner
  have he:((d^w.length:ℕ):ℝ)=(d:ℝ)^w.length:=Nat.cast_pow _ _
  have hh:=actual_word_fixed_angle_landing hd hn (N:=n*w.length) (Nat.mul_pos (by omega) hw)
    (b:=d^w.length) hD hc G D.openΩ D.preconn D.inner D.outer
    hW.holo hW.maps hW.ret (internalCode w) (internalCode_lt hd w)
    (by simpa only [he] using hIn) (externalCode n D.a w) hW.outer hExt
  simpa only [he] using hh

end GeneralMultibrot.UnboundedActualSiblingWords
