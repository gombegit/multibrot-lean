/- True two-sided marked cylinder height with an arbitrary signed
finite degree. The absolute degree is determined independently by
physical confined fibers. Both inequalities use the SAME actual
smooth cover and its actual inverse. -/
module
public import GeneralMultibrot.ActualPrimitiveSignedStripQR
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped ComplexConjugate
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualPrimitiveSignedStripQR GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveSignedStripHeight
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option autoImplicit false

theorem absQR_real_scale(r:ℝ):AbsQR 1 (r•ContinuousLinearMap.id ℝ ℂ):=
  qr_abs zero_le_one (QR_holo (a:=(r:ℂ)) (fun v=>by simp[Complex.real_smul]))

theorem absQR_reflected_scale(r:ℝ):AbsQR 1 ((r•ContinuousLinearMap.id ℝ ℂ).comp (Complex.conjCLE:ℂ→L[ℝ]ℂ)):=by
  simpa using (absQR_real_scale r).comp (by norm_num) (by norm_num) absQR_conj

theorem actual_signed_axis_linear {m:ℕ}(hm:0<m){e:ℤ}(hsign:e=(m:ℤ)∨e=-(m:ℤ)):
    ∃A B:ℂ→L[ℝ]ℂ,AbsQR 1 A∧AbsQR 1 B∧
      (∀z:ℂ,A (B z)=z)∧(∀z:ℂ,B (A z)=z)∧
      (∀z:ℂ,(A z).im=z.im/(m:ℝ))∧(∀z:ℂ,(B z).im=(m:ℝ)*z.im)∧A (e:ℂ)=1∧B 1=(e:ℂ):=by
  have hm0:0<(m:ℝ):=by exact_mod_cast hm
  rcases hsign with rfl|he
  · let A:ℂ→L[ℝ]ℂ:=(1/(m:ℝ))•ContinuousLinearMap.id ℝ ℂ
    let B:ℂ→L[ℝ]ℂ:=(m:ℝ)•ContinuousLinearMap.id ℝ ℂ
    refine ⟨A,B,absQR_real_scale _,absQR_real_scale _,?_,?_,?_,?_,?_,?_⟩
    · intro z
      change (1/(m:ℝ))•((m:ℝ)•z)=z
      rw[smul_smul,show (1/(m:ℝ))*(m:ℝ)=1 by field_simp [hm0.ne'],one_smul]
    · intro z
      change (m:ℝ)•((1/(m:ℝ))•z)=z
      rw[smul_smul,show (m:ℝ)*(1/(m:ℝ))=1 by field_simp [hm0.ne'],one_smul]
    · intro z;change ((1/(m:ℝ))•z).im=z.im/(m:ℝ)
      rw[smul_im];ring
    · intro z;exact smul_im _ _
    · change (1/(m:ℝ))•(m:ℂ)=1
      rw[Complex.real_smul];push_cast;field_simp[show (m:ℂ)≠0 by exact_mod_cast hm.ne']
    · change (m:ℝ)•(1:ℂ)=(m:ℂ)
      simp[Complex.real_smul]
  · let A:ℂ→L[ℝ]ℂ:=(-(1/(m:ℝ))•ContinuousLinearMap.id ℝ ℂ).comp (Complex.conjCLE:ℂ→L[ℝ]ℂ)
    let B:ℂ→L[ℝ]ℂ:=(-(m:ℝ)•ContinuousLinearMap.id ℝ ℂ).comp (Complex.conjCLE:ℂ→L[ℝ]ℂ)
    have hA(z:ℂ):A z=(-(1/(m:ℝ)))•conj z:=rfl
    have hB(z:ℂ):B z=(-(m:ℝ))•conj z:=rfl
    refine ⟨A,B,absQR_reflected_scale _,absQR_reflected_scale _,?_,?_,?_,?_,?_,?_⟩
    · intro z;rw[hA,hB]
      apply Complex.ext <;> simp[smul_re,smul_im] <;> field_simp [hm0.ne']
    · intro z;rw[hB,hA]
      apply Complex.ext <;> simp[smul_re,smul_im] <;> field_simp [hm0.ne']
    · intro z;rw[hA,smul_im,conj_im];ring
    · intro z;rw[hB,smul_im,conj_im];ring
    · rw[hA,he]
      apply Complex.ext <;> simp[smul_re,smul_im,hm0.ne']
    · rw[hB,he]
      apply Complex.ext <;> simp[smul_re,smul_im]

theorem actual_QR_reverse_deck {h k : ℝ} {T R : ℂ→ℂ} {e : ℤ}
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e) :
    ∀ z∈S k,R (z+e)=R z+1 := by
  intro z hz
  have hz':z+e∈S k:=by simpa[S] using hz
  have hRz := Rm hz
  have hRz' : R z+1∈S h := by simpa[S] using hRz
  have heq : T (R (z+e))=T (R z+1) := by rw [hTR _ hz',Tp _ hRz,hTR _ hz]
  have he := congrArg R heq
  simpa only [hRT _ (Rm hz'),hRT _ hRz'] using he


theorem actual_smooth_signed_cover_height {h k κ:ℝ}(hh:0<h)(hk:0<k)(hκ:0≤κ)
    {m:ℕ}(hm:0<m){e:ℤ}(hsign:e=(m:ℤ)∨e=-(m:ℤ))
    {T R:ℂ→ℂ}(hT:ContDiffOn ℝ 1 T (S h))(hR:ContDiffOn ℝ 1 R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (hTQR:∀z∈S h,QR κ (fderiv ℝ T z))(hRQR:∀z∈S k,QR κ (fderiv ℝ R z)):
    k≤κ*(m:ℝ)*h∧(m:ℝ)*h≤κ*k:=by
  have hm0:0<(m:ℝ):=by exact_mod_cast hm
  obtain ⟨A,B,hA,hB,hAB,hBA,hAim,hBim,hAe,hB1⟩:=actual_signed_axis_linear hm hsign
  let U:=A∘T
  let V:=R∘B
  have hAM:MapsTo A (S k) (S (k/(m:ℝ))):=by
    intro z hz;change 0<(A z).im∧(A z).im<k/(m:ℝ)
    rw[hAim];exact ⟨div_pos hz.1 hm0,div_lt_div_of_pos_right hz.2 hm0⟩
  have hBM:MapsTo B (S (k/(m:ℝ))) (S k):=by
    intro z hz;change 0<(B z).im∧(B z).im<k
    rw[hBim]
    exact ⟨mul_pos hm0 hz.1,by linarith [(lt_div_iff₀ hm0).1 hz.2]⟩
  have hUc:ContDiffOn ℝ 1 U (S h):=A.contDiff.contDiffOn.comp hT (mapsTo_univ _ _)
  have hVc:ContDiffOn ℝ 1 V (S (k/(m:ℝ))):=hR.comp B.contDiff.contDiffOn hBM
  have hUI:InjOn U (S h):=by
    intro z hz w hw he
    have he':T z=T w:=by simpa[U,hBA] using congrArg B he
    simpa only[hRT _ hz,hRT _ hw] using congrArg R he'
  have hVI:InjOn V (S (k/(m:ℝ))):=by
    intro z hz w hw he
    have he':B z=B w:=by simpa[V,hTR _ (hBM hz),hTR _ (hBM hw)] using congrArg T he
    simpa only[hAB] using congrArg A he'
  have hUp:∀z∈S h,U (z+1)=U z+1:=by
    intro z hz;change A (T (z+1))=A (T z)+1
    rw[Tp _ hz,map_add,hAe]
  have hVp:∀z∈S (k/(m:ℝ)),V (z+1)=V z+1:=by
    intro z hz;change R (B (z+1))=R (B z)+1
    rw[map_add,hB1,actual_QR_reverse_deck Tm Rm hRT hTR Tp _ (hBM hz)]
  have hUQR:∀z∈S h,AbsQR κ (fderiv ℝ U z):=by
    intro z hz
    have hD:=((hT.differentiableOn (by norm_num)).differentiableAt ((isOpen_S h).mem_nhds hz)).hasFDerivAt
    rw[show fderiv ℝ U z=A.comp (fderiv ℝ T z) from (A.hasFDerivAt.comp z hD).fderiv]
    simpa using hA.comp zero_le_one hκ (qr_abs hκ (hTQR z hz))
  have hVQR:∀z∈S (k/(m:ℝ)),AbsQR κ (fderiv ℝ V z):=by
    intro z hz
    have hD:=((hR.differentiableOn (by norm_num)).differentiableAt ((isOpen_S k).mem_nhds (hBM hz))).hasFDerivAt
    rw[show fderiv ℝ V z=(fderiv ℝ R (B z)).comp B from (hD.comp z B.hasFDerivAt).fderiv]
    simpa using (qr_abs hκ (hRQR _ (hBM hz))).comp hκ zero_le_one hB
  have h₁:=actual_smooth_absQR_strip_height hh (div_pos hk hm0) hκ hUc hUI (hAM.comp Tm) hUp hUQR
  have h₂:=actual_smooth_absQR_strip_height (div_pos hk hm0) hh hκ hVc hVI (Rm.comp hBM) hVp hVQR
  constructor
  · have :=(div_le_iff₀ hm0).1 h₂
    nlinarith
  · -- Use the true scalar division form of h₁.
    have hFin:κ*(k/(m:ℝ))=κ*k/(m:ℝ):=by ring
    rw[hFin] at h₁
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hm0).1 h₁)
end GeneralMultibrot.ActualPrimitiveSignedStripHeight
