/- Exact orientation of physical characteristic endpoint digits.
Two genuine mixed words approach the two endpoint directions; the
checked physical internal/external arc order determines their sign. -/
module
public import GeneralMultibrot.UnboundedActualSiblingWords
public import GeneralMultibrot.UnboundedActualSiblingDigitResidue
public import GeneralMultibrot.UnboundedActualPhaseRayOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingDigitOrientation
open UnboundedActualSiblingWords UnboundedActualSiblingDigitSystem
open UnboundedActualSiblingDigitResidue UnboundedActualPhaseRayOrder
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics FatouComponentCover
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualRayStripPullback
open ActualRayReturnOrder ActualOrbitPortraitUnlink
set_option maxHeartbeats 3000000

/-- Zero is the actual lower characteristic code, and d-1 the upper
code, by actual two-letter periodic rays and physical orientation. -/
theorem actual_endpoint_digit_orientation {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B) (hB1:B<A+1)
    (hc:IsCenter d c n) (D:Digits d n hd c G A B)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hNo:∀ θ∈Ioo A B,¬Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (G.H 1 1))) :
    (D.a ⟨0,by omega⟩:ℝ)/((d:ℝ)^n-1)=A ∧
    (D.a ⟨d-1,by omega⟩:ℝ)/((d:ℝ)^n-1)=B := by
  let i:Fin d:=⟨0,by omega⟩
  let j:Fin d:=⟨d-1,by omega⟩
  let a:ℝ:=(D.a i:ℝ)/((d:ℝ)^n-1)
  let b:ℝ:=(D.a j:ℝ)/((d:ℝ)^n-1)
  let P:ℝ:=(d:ℝ)^n
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hP:1<P:=one_lt_pow₀ hdR (by omega)
  have hDiff:a≠b:=by
    intro he
    have hI:=Digits.code_injective hn hAB hc D
    have hh:(D.a i:ℝ)=D.a j:=by dsimp [a,b] at he; field_simp [show (d:ℝ)^n-1≠0 by dsimp [P] at hP;linarith] at he;exact he
    have he':i=j:=hI (by exact_mod_cast hh)
    have h:=congrArg Fin.val he'
    dsimp [i,j] at h
    omega
  have ha:=D.endpoint hn hAB hc hNo i (Or.inl rfl)
  have hb:=D.endpoint hn hAB hc hNo j (Or.inr rfl)
  have hEnds:(a=A∧b=B)∨(a=B∧b=A):=by
    rcases ha with he|he <;> rcases hb with hb'|hb'
    · exact False.elim (hDiff (he.trans hb'.symm))
    · exact Or.inl ⟨he,hb'⟩
    · exact Or.inr ⟨he,hb'⟩
    · exact False.elim (hDiff (he.trans hb'.symm))
  let w:List (Fin d):=[i,j]
  let w':List (Fin d):=[j,i]
  let θ:ℝ:=(externalCode n D.a w:ℝ)/((d:ℝ)^(n*w.length)-1)
  let θ':ℝ:=(externalCode n D.a w':ℝ)/((d:ℝ)^(n*w'.length)-1)
  have haEq:(D.a i:ℝ)=a*(P-1):=(div_eq_iff (by linarith : P-1≠0)).1 rfl
  have hbEq:(D.a j:ℝ)=b*(P-1):=(div_eq_iff (by linarith : P-1≠0)).1 rfl
  have hθ : θ=(P*a+b)/(P+1):=by
    dsimp [θ,w,P]
    simp only [externalCode,List.length_cons,List.length_nil,Nat.mul_zero,pow_zero,mul_one,add_zero,Nat.mul_one]
    push_cast
    have hPow:(d:ℝ)^(n*2)=P^2:=by rw [pow_mul]
    rw [hPow,haEq,hbEq,Nat.mul_one]
    change (a*(P-1)*P+b*(P-1))/(P^2-1)=(P*a+b)/(P+1)
    field_simp [show P^2-1≠0 by nlinarith,show P+1≠0 by linarith]
    ring
  have hθ' : θ'=(P*b+a)/(P+1):=by
    dsimp [θ',w',P]
    simp only [externalCode,List.length_cons,List.length_nil,Nat.mul_zero,pow_zero,mul_one,add_zero,Nat.mul_one]
    push_cast
    have hPow:(d:ℝ)^(n*2)=P^2:=by rw [pow_mul]
    rw [hPow,haEq,hbEq,Nat.mul_one]
    change (b*(P-1)*P+a*(P-1))/(P^2-1)=(P*b+a)/(P+1)
    field_simp [show P^2-1≠0 by nlinarith,show P+1≠0 by linarith]
    ring
  have hθI:θ∈Ioo A B:=by
    rw [hθ]
    rcases hEnds with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
      exact ⟨(lt_div_iff₀ (by linarith)).2 (by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.2 hAB)]),
        (div_lt_iff₀ (by linarith)).2 (by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.2 hAB)])⟩
  have hθI':θ'∈Ioo A B:=by
    rw [hθ']
    rcases hEnds with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
      exact ⟨(lt_div_iff₀ (by linarith)).2 (by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.2 hAB)]),
        (div_lt_iff₀ (by linarith)).2 (by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.2 hAB)])⟩
  let φ:ℝ:=(internalCode w:ℝ)/((d:ℝ)^w.length-1)
  let φ':ℝ:=(internalCode w':ℝ)/((d:ℝ)^w'.length-1)
  have hφ:φ=1/((d:ℝ)+1):=by
    dsimp [φ,w,i,j,internalCode]
    simp only [zero_mul,zero_add,pow_one,mul_one]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    field_simp [show (d:ℝ)^2-1≠0 by nlinarith]
    ring
  have hφ':φ'=(d:ℝ)/((d:ℝ)+1):=by
    dsimp [φ',w',i,j,internalCode]
    push_cast
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    field_simp [show (d:ℝ)^2-1≠0 by nlinarith]
    ring
  have hφ0:0<φ:=by rw [hφ];positivity
  have hφ1:φ<φ':=by rw [hφ,hφ'];exact (div_lt_div_iff_of_pos_right (by linarith)).2 hdR
  have hφ2:φ'<1:=by rw [hφ'];exact (div_lt_one (by linarith)).2 (by linarith)
  have hL:=actual_word_landing hn hc D w (by simp [w]) hθI
  have hL':=actual_word_landing hn hc D w' (by simp [w']) hθI'
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hUK:closure (fatouComponent d c ((criticalIter d c)^[1] 0))⊆filledJuliaSet d c:=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hθOrd:=actual_phase_ray_order hd hc.mem_multibrotSet C hUK hAB hB1
    (by simp only [landingAngles,Set.mem_ofPred_eq,←hC];simpa only [physicalStrip_eq_angle_ray] using hA)
    hφ0 hφ1 hφ2 hθI hθI'
    (by simp only [landingAngles,Set.mem_ofPred_eq,←hC];simpa only [physicalStrip_eq_angle_ray] using hL)
    (by simp only [landingAngles,Set.mem_ofPred_eq,←hC];simpa only [physicalStrip_eq_angle_ray] using hL')
  rw [hθ,hθ',div_lt_div_iff_of_pos_right (by linarith)] at hθOrd
  have hab:a<b:=by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 hP.le) (sub_nonneg.2 h)]
  rcases hEnds with h|h
  · exact h
  · exact False.elim (not_lt_of_ge (by rw [h.1,h.2];exact hAB.le) hab)

end GeneralMultibrot.UnboundedActualSiblingDigitOrientation
