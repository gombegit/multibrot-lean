/- Normalize the literal finite pseudo-return cover by its exact
physical signed degree. The two inverse strip maps have degree one
in absolute value. Smooth QR, genuine local QC germs, both ideal
end limits and the exact deck survive the conformal rescalings. -/
module
public import GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
public import GeneralMultibrot.ActualPrimitiveQRPointwiseRatio
public import GeneralMultibrot.ActualPrimitiveTopologicalStripEnds
public import GeneralMultibrot.CanonicalActualPeripheralUpperEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
open GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
open GeneralMultibrot.ActualPrimitiveRoundQCDescent
open GeneralMultibrot.ActualPrimitiveQRPointwiseRatio
open GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitiveTopologicalStripEnds
namespace GeneralMultibrot.ActualPrimitiveNormalizedQCCover
set_option maxHeartbeats 3500000

/-- Genuine local QC maps remain so on any nonzero complex linear
change of the two chart coordinates, with the same pointwise ratio. -/
theorem actual_linear_QC_sandwich {F:ℂ→ℂ}{a b z:ℂ}(ha:a≠0)(hb:b≠0)
    (hLoc:HasLocalQC F (a*z))
    (hD:DifferentiableAt ℝ F (a*z))(hDz:dz F (a*z)≠0):
    let G:=fun w:ℂ=>b*F (a*w)
    HasLocalQC G z∧DifferentiableAt ℝ G z∧dz G z≠0∧
      ‖dzbar G z/dz G z‖=‖dzbar F (a*z)/dz F (a*z)‖:=by
  let A:ℂ→ℂ:=fun w=>a*w
  let B:ℂ→ℂ:=fun w=>b*w
  have hA:Differentiable ℂ A:=by unfold A;fun_prop
  have hB:Differentiable ℂ B:=by unfold B;fun_prop
  have hAd:deriv A z=a:=by unfold A;simp
  have hBd:deriv B (F (A z))=b:=by unfold B;simp
  have hAloc:=actual_holomorphic_local_QC isOpen_univ hA.differentiableOn (mem_univ z) (hAd.symm▸ha)
  have hBloc:=actual_holomorphic_local_QC isOpen_univ hB.differentiableOn (mem_univ (F (A z))) (hBd.symm▸hb)
  exact ⟨actual_local_QC_comp (hD.continuousAt.comp hA.continuous.continuousAt)
    (actual_local_QC_comp hA.continuous.continuousAt hAloc hLoc) hBloc,
    actual_pointwise_conformal_ratio (hA z) (hB _) hD (hAd.symm▸ha) (hBd.symm▸hb) hDz⟩

/-- The original actual horizontal cover is normalized to a pair
of signed vertical strip equivalences. -/
theorem actual_normalized_QC_cover {k h K:ℝ}(hk:0<k)(hh:0<h)(hK:1≤K)
    {m:ℕ}(hm:0<m){e:ℤ}(he:e=(m:ℤ)∨e=-(m:ℤ))
    {T R:ℂ→ℂ}(hT:DifferentiableOn ℝ T (S k))(hR:DifferentiableOn ℝ R (S h))
    (Tm:MapsTo T (S k) (S h))(Rm:MapsTo R (S h) (S k))
    (hRT:∀z∈S k,R (T z)=z)(hTR:∀z∈S h,T (R z)=z)
    (Tp:∀z∈S k,T (z+1)=T z+e)
    (Tlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(R z).im<ε)
    (hTQR:∀z∈S k,QR K (fderiv ℝ T z))(hRQR:∀z∈S h,QR K (fderiv ℝ R z))
    (hTLoc:∀z∈S k,HasLocalQC T z)(hRLoc:∀z∈S h,HasLocalQC R z):
    let U:=fun z:ℂ=>-I*R ((m:ℂ)*(I*z))
    let V:=fun z:ℂ=>-I*T (I*z)/(m:ℂ)
    ∃σ:ℤ,(σ=1∨σ=-1)∧e=σ*(m:ℤ)∧
      QCStripMap (h/(m:ℝ)) k ((K-1)/(K+1)) U σ∧
      QCStripMap k (h/(m:ℝ)) ((K-1)/(K+1)) V σ∧
      (∀z∈verticalStrip (h/(m:ℝ)),V (U z)=z)∧
      (∀z∈verticalStrip k,U (V z)=z):=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have he0:e≠0:=by rcases he with he|he <;> simp[he,hm.ne']
  obtain ⟨σ,hσ,hE⟩:∃σ:ℤ,(σ=1∨σ=-1)∧e=σ*(m:ℤ):=by
    rcases he with he|he
    · exact ⟨1,Or.inl rfl,by simp[he]⟩
    · exact ⟨-1,Or.inr rfl,by simp[he]⟩
  have hσ2:σ*σ=1:=by rcases hσ with he|he<;>simp[he]
  let H:=h/(m:ℝ)
  let U:ℂ→ℂ:=fun z=>R ((m:ℂ)*z)
  let V:ℂ→ℂ:=fun z=>T z/(m:ℂ)
  have hH:0<H:=div_pos hh hmR
  have hScale:MapsTo (fun z:ℂ=>(m:ℂ)*z) (S H) (S h):=by
    intro z hz
    change 0<((m:ℂ)*z).im∧((m:ℂ)*z).im<h
    rw[show ((m:ℂ)*z).im=(m:ℝ)*z.im by simp[mul_im]]
    exact ⟨mul_pos hmR hz.1,by simpa[mul_comm] using (lt_div_iff₀ hmR).1 hz.2⟩
  have hUm:MapsTo U (S H) (S k):=Rm.comp hScale
  have hVm:MapsTo V (S k) (S H):=by
    intro z hz
    change 0<(V z).im∧(V z).im<H
    have heq:(V z).im=(T z).im/(m:ℝ):=by simp[V,Complex.div_ofReal_im]
    rw[heq]
    exact ⟨div_pos (Tm hz).1 hmR,div_lt_div_of_pos_right (Tm hz).2 hmR⟩
  have hUc:ContinuousOn U (S H):=hR.continuousOn.comp (by fun_prop) hScale
  have hVc:ContinuousOn V (S k):=hT.continuousOn.div_const _
  have hVU:∀z∈S H,V (U z)=z:=by
    intro z hz
    dsimp[U,V];rw[hTR _ (hScale hz),mul_div_cancel_left₀ _ hmC]
  have hUV:∀z∈S k,U (V z)=z:=by
    intro z hz
    dsimp[U,V];rw[mul_div_cancel₀ _ hmC,hRT _ hz]
  have hRp:=actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  have hRint:=actual_peripheral_reverse_int_deck hRp
  have hUp:∀z∈S H,U (z+1)=U z+σ:=by
    intro z hz
    have heσ:e*σ=(m:ℤ):=by rw[hE];ring_nf;linear_combination ((m:ℤ))*hσ2
    dsimp[U]
    have hmσ : (m:ℂ) = (σ:ℂ)*(e:ℂ) := by exact_mod_cast (heσ.symm.trans (mul_comm _ _))
    rw [mul_add, mul_one]
    simpa only [hmσ] using hRint ((m:ℂ)*z) (hScale hz) σ
  have hVp:∀z∈S k,V (z+1)=V z+σ:=by
    intro z hz
    dsimp[V];rw[Tp z hz,hE];push_cast;field_simp
  have hUl:∀ε>0,∃δ>0,∀z∈S H,z.im<δ→(U z).im<ε:=by
    intro ε hε
    obtain ⟨a,ha,hL⟩:=Rlow ε hε
    refine ⟨a/(m:ℝ),div_pos ha hmR,fun z hz hzi=>?_⟩
    exact hL _ (hScale hz) (by rw[show ((m:ℂ)*z).im=(m:ℝ)*z.im by simp[mul_im]];simpa[mul_comm] using (lt_div_iff₀ hmR).1 hzi)
  have hVl:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(V z).im<ε:=by
    intro ε hε
    obtain ⟨a,ha,hL⟩:=Tlow (ε*(m:ℝ)) (mul_pos hε hmR)
    refine ⟨a,ha,fun z hz hzi=>?_⟩
    have heq:(V z).im=(T z).im/(m:ℝ):=by simp[V,Complex.div_ofReal_im]
    rw[heq,div_lt_iff₀ hmR];exact hL _ hz hzi
  have hσ0:σ≠0:=by rcases hσ with h|h<;>simp[h]
  have hUup:=actual_topological_peripheral_upper_uniform hH hσ0 hVc hUm hVm hVU hUV hUp hVl
  have hVup:=actual_topological_peripheral_upper_uniform hk hσ0 hUc hVm hUm hUV hVU hVp hUl
  let χ:ℂ→ℂ:=fun z=>-I*U (I*z)
  let ψ:ℂ→ℂ:=fun z=>-I*V (I*z)
  have hRot {a:ℝ}:MapsTo (fun z:ℂ=>I*z) (verticalStrip a) (S a):=fun z hz=>by simpa[verticalStrip,S] using hz
  -- The original QR equations rule out zero derivatives by the
  -- genuine local inverse. Affine rotations and scalings preserve
  -- both the local analytic QC germ and the pointwise ratio.
  have hULocal:∀z∈verticalStrip H,HasLocalQC χ z∧DifferentiableAt ℝ χ z∧dz χ z≠0∧
      ‖dzbar χ z/dz χ z‖≤(K-1)/(K+1):=by
    intro z hz
    have hzR:=hScale (hRot hz)
    have hDz:=actual_qr_nonzero_ratio hK (hRQR _ hzR) (actual_inverse_strip_deriv_nonzero hT hR Rm hTR hzR)
    have hSand:=actual_linear_QC_sandwich (a:=(m:ℂ)*I) (b:=-I) (mul_ne_zero hmC I_ne_zero)
      (neg_ne_zero.2 I_ne_zero) (by simpa[mul_assoc] using hRLoc _ hzR)
      (by simpa[mul_assoc] using hR.differentiableAt ((isOpen_S h).mem_nhds hzR))
      (by simpa[mul_assoc] using hDz.1)
    exact ⟨by simpa[χ,U,mul_assoc] using hSand.1,
      by simpa[χ,U,mul_assoc] using hSand.2.1,
      by simpa[χ,U,mul_assoc] using hSand.2.2.1,
      by simpa[χ,U,mul_assoc] using hSand.2.2.2.trans_le (by simpa[mul_assoc] using hDz.2)⟩
  have hVLocal:∀z∈verticalStrip k,HasLocalQC ψ z∧DifferentiableAt ℝ ψ z∧dz ψ z≠0∧
      ‖dzbar ψ z/dz ψ z‖≤(K-1)/(K+1):=by
    intro z hz
    have hzT:=hRot hz
    have hDz:=actual_qr_nonzero_ratio hK (hTQR _ hzT) (actual_inverse_strip_deriv_nonzero hR hT Tm hRT hzT)
    have hSand:=actual_linear_QC_sandwich (a:=I) (b:=-I/(m:ℂ)) I_ne_zero
      (div_ne_zero (neg_ne_zero.2 I_ne_zero) hmC) (hTLoc _ hzT)
      (hT.differentiableAt ((isOpen_S k).mem_nhds hzT)) hDz.1
    have heq:(fun z:ℂ=>-I/(m:ℂ)*T (I*z))=ψ:=funext fun z=>by dsimp[ψ,V];ring
    rw[heq] at hSand
    exact ⟨hSand.1,hSand.2.1,hSand.2.2.1,hSand.2.2.2.trans_le hDz.2⟩
  have hDeckU:∀z∈S H,∀n:ℤ,U (z+n)=U z+((σ*n:ℤ):ℂ):=by
    intro z hz n
    simpa only [Int.cast_mul, mul_comm (n:ℂ) (σ:ℂ)] using actual_peripheral_lift_int_shift hUp z hz n
  have hDeckV:∀z∈S k,∀n:ℤ,V (z+n)=V z+((σ*n:ℤ):ℂ):=by
    intro z hz n
    simpa only [Int.cast_mul, mul_comm (n:ℂ) (σ:ℂ)] using actual_peripheral_lift_int_shift hVp z hz n
  have hBuild {a b:ℝ}{G:ℂ→ℂ}
      (Gc:ContinuousOn G (S a))(Gm:MapsTo G (S a) (S b))
      (Gp:∀z∈S a,∀n:ℤ,G (z+n)=G z+((σ*n:ℤ):ℂ))
      (Gl:∀ε>0,∃δ>0,∀z∈S a,z.im<δ→(G z).im<ε)
      (Gu:∀ε>0,∃δ>0,∀z∈S a,a-δ<z.im→b-ε<(G z).im)
      (Glocal:∀z∈verticalStrip a,HasLocalQC (fun z=>-I*G (I*z)) z∧
        DifferentiableAt ℝ (fun z=>-I*G (I*z)) z∧dz (fun z=>-I*G (I*z)) z≠0∧
        ‖dzbar (fun z=>-I*G (I*z)) z/dz (fun z=>-I*G (I*z)) z‖≤(K-1)/(K+1)):
      QCStripMap a b ((K-1)/(K+1)) (fun z=>-I*G (I*z)) σ:=by
    refine ⟨continuousOn_const.mul (Gc.comp (by fun_prop) hRot),?_,?_,?_,?_,
      fun z hz=>(Glocal z hz).1,fun z hz=>(Glocal z hz).2⟩
    · intro z hz;simpa[verticalStrip,S,mul_re] using Gm (hRot hz)
    · intro z hz n
      rw[show I*(z+(n:ℂ)*I)=I*z+((-n:ℤ):ℂ) by push_cast;linear_combination (n:ℂ)*I_mul_I,
        Gp _ (hRot hz) (-n)]
      push_cast;ring
    · intro ε hε
      obtain ⟨δ,hδ,hL⟩:=Gl ε hε
      exact ⟨δ,hδ,fun z hz hza=>by simpa[mul_re] using hL _ (hRot hz) (by simpa using hza)⟩
    · intro ε hε
      obtain ⟨δ,hδ,hL⟩:=Gu ε hε
      exact ⟨δ,hδ,fun z hz hza=>by simpa[mul_re] using hL _ (hRot hz) (by simpa using hza)⟩
  have hχ:=hBuild hUc hUm hDeckU hUl hUup hULocal
  have hψ:=hBuild hVc hVm hDeckV hVl hVup hVLocal
  have hinv₁:∀z∈verticalStrip H,ψ (χ z)=z:=by
    intro z hz
    dsimp[ψ,χ]
    rw[show I*(-I*U (I*z))=U (I*z) by linear_combination (-(U (I*z)))*I_mul_I,hVU _ (hRot hz)]
    linear_combination (-z)*I_mul_I
  have hinv₂:∀z∈verticalStrip k,χ (ψ z)=z:=by
    intro z hz
    dsimp[ψ,χ]
    rw[show I*(-I*V (I*z))=V (I*z) by linear_combination (-(V (I*z)))*I_mul_I,hUV _ (hRot hz)]
    linear_combination (-z)*I_mul_I
  have hψEq:ψ=(fun z:ℂ=>-I*T (I*z)/(m:ℂ)):=funext fun z=>by dsimp[ψ,V];ring
  refine ⟨σ,hσ,hE,hχ,?_,?_,?_⟩
  · exact hψEq▸hψ
  · exact hψEq▸hinv₁
  · exact hψEq▸hinv₂

end GeneralMultibrot.ActualPrimitiveNormalizedQCCover
