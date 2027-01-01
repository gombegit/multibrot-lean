/-
Private general-degree Multibrot. Actual filled chart for a genuine
universal annular end of a bounded physical flower domain. The whole
actual round peripheral annulus (not just a collar and not a formal
symbolic surface) embeds conformally into the simply connected
filled chart. The terminal physical projection can be globally
noninjective; it is genuinely holomorphic locally univalent and
its restriction to the designated filled continuum is bijective.
-/
module
public import GeneralMultibrot.ActualCompleteAnnularFilling
public import GeneralMultibrot.CanonicalActualAnnularChart

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open scoped Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.BoundedUniversalCoverCore GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualAnalyticDiskRing GeneralMultibrot.AnalyticStripReflectionBound
open GeneralMultibrot.ActualLowAnnularExhaustion GeneralMultibrot.ActualJordanCollarFilling
open GeneralMultibrot.ActualCompleteAnnularFilling
noncomputable section
namespace GeneralMultibrot.ActualUniversalEndFilledChart
set_option maxHeartbeats 2200000

/-- A genuine actual AF peripheral quotient descending the precise
periodic rotation. This uses the true covering (from the actual AF
lifting data), not a postulated annular surface. -/
theorem actual_AF_round_immersion {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (hY:IsOpen Y)(A:AF Y N P h):
    ∃ Q:ℂ→ℂ,DifferentiableOn ℂ Q (roundAnnulus h)∧
      MapsTo Q (roundAnnulus h) Y∧(∀w∈roundAnnulus h,deriv Q w≠0)∧
      ∀z∈verticalStrip h,Q (annularExp z)=P (I*z):=by
  have D : DCov (S h) P Y := ⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  let R:ℂ→ℂ:=fun z=>P (I*z)
  have Dr:DCov (verticalStrip h) (fun z=>I*z) (S h):=DCov.of_inv
    (strip_open h) (by fun_prop) (by fun_prop) rotate_to_horizontal rotate_to_vertical
    (fun z _=>by linear_combination (-z)*I_sq) (fun z _=>by linear_combination (-z)*I_sq)
  have C':DCov (verticalStrip h) R Y:=D.comp (isOpen_S h) (strip_open h) Dr
  have Cp:∀z∈verticalStrip h,R (z+I)=R z:=fun z hz=>by
    change P (I*(z+I))=P (I*z)
    rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq]
    exact A.per (rotate_to_horizontal hz) (-1)
  exact peripheral_descended_immersion ⟨A.h_pos,C'.maps,C'.isCov (strip_open h) hY,C'.diff,C'.der,Cp⟩

/-- Exact original annulus realization inside the actual filled source
chart; all hypotheses are genuine previous physical end geometry.
In particular there is no assumption of global projection injectivity. -/
theorem actual_universal_end_filled_chart {K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (hYo:IsOpen Y)(hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)(U:UniversalEnd Y (𝓝ˢ K) θ P h):
    ∃ D C:Set ℂ,∃ Q J:ℂ→ℂ,IsOpen D∧Bornology.IsBounded D∧
      (∃ T>0,Nonempty ((ball (0:ℂ) T)≃ₜ D))∧
      IsCompact C∧C⊆D∧
      DifferentiableOn ℂ Q D∧(∀z∈D,deriv Q z≠0)∧BijOn Q C K∧
      (∃ H:ℂ≃ₜℂ,∃ V:Set ℂ,TauCeti.IsJordanDomain V∧K⊆V∧H '' K=C∧H '' V⊆D∧DifferentiableOn ℂ H V∧EqOn (Q∘H) id V∧
        ∃ y>0,y<h∧∀z∈verticalStrip y,J (annularExp z)=H (P (I*z)))∧
      DifferentiableOn ℂ J (roundAnnulus h)∧BijOn J (roundAnnulus h) (D\C)∧
      ∀z∈verticalStrip h,Q (J (annularExp z))=P (I*z):=by
  obtain ⟨y,a,ha,hay,hyah,D₀,H,hLow,hFib⟩:=actual_complete_low_Jordan_collar hK hKc hKn hY E U
  obtain ⟨p,hp⟩:=hKn
  obtain ⟨A,hAd,hAm,hAne,hAP⟩:=actual_AF_round_immersion hYo U.af
  let ρ:=Real.exp (2*Real.pi*y)
  let l:=Real.exp (2*Real.pi*(-y))
  let T:=Real.exp (2*Real.pi*(h-y))
  have hρ:0<ρ:=Real.exp_pos _
  have hρC:(ρ:ℂ)≠0:=by exact_mod_cast hρ.ne'
  have hy:0<y:=ha.trans hay
  have hyh:y<h:=by linarith
  have hl:0<l:=Real.exp_pos _
  have hl1:l<1:=Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.mpr hy))
  have hT:1<T:=Real.one_lt_exp_iff.mpr (mul_pos Real.two_pi_pos (sub_pos.mpr hyh))
  have hρl:ρ*l=1:=by
    dsimp [ρ,l];rw [←Real.exp_add,show 2*Real.pi*y+2*Real.pi*(-y)=0 by ring,Real.exp_zero]
  have hρT:ρ*T=Real.exp (2*Real.pi*h):=by
    dsimp [ρ,T];rw [←Real.exp_add,show 2*Real.pi*y+2*Real.pi*(h-y)=2*Real.pi*h by ring]
  let B:ℂ→ℂ:=fun w=>A ((ρ:ℂ)*w)
  have hScale:MapsTo (fun w:ℂ=>(ρ:ℂ)*w) (ring l T) (roundAnnulus h):=by
    intro w hw
    change 1<‖(ρ:ℂ)*w‖∧‖(ρ:ℂ)*w‖<Real.exp (2*Real.pi*h)
    rw [norm_mul,norm_real,Real.norm_of_nonneg hρ.le,←hρl,←hρT]
    exact ⟨mul_lt_mul_of_pos_left hw.1 hρ,mul_lt_mul_of_pos_left hw.2 hρ⟩
  have hBd:DifferentiableOn ℂ B (ring l T):=hAd.comp (differentiableOn_id.const_mul _) hScale
  have hBne:∀w∈ring l T,deriv B w≠0:=by
    intro w hw
    change deriv (fun w:ℂ=>A ((ρ:ℂ)*w)) w≠0
    rw [deriv_comp_mul_left,smul_eq_mul]
    exact mul_ne_zero hρC (hAne _ (hScale hw))
  have hBP:∀z∈stripBand (-a) a,B (annularExp z)=P ((y:ℂ)*I+I*z):=by
    intro z hz
    have hw:(y:ℂ)+z∈verticalStrip h:=by
      change 0<((y:ℂ)+z).re∧((y:ℂ)+z).re<h
      simp;constructor <;> linarith [hz.1,hz.2,hay,hyah]
    have he:annularExp ((y:ℂ)+z)=(ρ:ℂ)*annularExp z:=by
      unfold annularExp ρ
      rw [mul_add,exp_add,show 2*(Real.pi:ℂ)*(y:ℂ)=((2*Real.pi*y:ℝ):ℂ) by push_cast;rfl,←ofReal_exp]
    change A ((ρ:ℂ)*annularExp z)=_
    rw [←he,hAP _ hw]
    congr 1;ring
  have hBcollar: {w:ℂ|Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a)}⊆ring l T:=fun w hw=>
    ⟨(Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg hay) Real.two_pi_pos)).trans hw.1,
      hw.2.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos))⟩
  have hLowRep(w:ℂ)(hw:w∈ring l 1):∃z∈verticalStrip y,annularExp z=(ρ:ℂ)*w:=by
    have he:(ρ:ℂ)*w∈roundAnnulus y:=by
      change 1<‖(ρ:ℂ)*w‖∧‖(ρ:ℂ)*w‖<Real.exp (2*Real.pi*y)
      rw [norm_mul,norm_real,Real.norm_of_nonneg hρ.le,←hρl]
      change ρ*l<ρ*‖w‖∧ρ*‖w‖<ρ
      exact ⟨mul_lt_mul_of_pos_left hw.1 hρ,by simpa using mul_lt_mul_of_pos_left hw.2 hρ⟩
    rwa [←annularExp_image] at he
  have hLowS:verticalStrip y⊆verticalStrip h:=fun z hz=>⟨hz.1,hz.2.trans hyh⟩
  have hPLow:BijOn B (ring l 1) (D₀\K):=by
    refine ⟨?_,?_,?_⟩
    · intro w hw
      obtain ⟨z,hz,he⟩:=hLowRep w hw
      have hMem:I*z∈S y:=rotate_to_horizontal hz
      change A ((ρ:ℂ)*w)∈D₀\K
      rw [←hLow,←he,hAP _ (hLowS hz)]
      exact mem_image_of_mem _ hMem
    · intro u hu v hv he
      obtain ⟨z,hz,hzu⟩:=hLowRep u hu
      obtain ⟨w,hw,hwv⟩:=hLowRep v hv
      change A ((ρ:ℂ)*u)=A ((ρ:ℂ)*v) at he
      rw [←hzu,←hwv,hAP _ (hLowS hz),hAP _ (hLowS hw)] at he
      obtain ⟨n,hn⟩:=hFib _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
      have hzw:w=z+(-(n:ℂ))*I:=by linear_combination (-I)*hn+(w-z)*I_sq
      apply mul_left_cancel₀ hρC
      rw [←hzu,←hwv,hzw]
      simpa using (GeneralMultibrot.ActualLogCollarCone.annular_period_int z (-n)).symm
    · intro w hw
      rw [←hLow] at hw
      obtain ⟨z,hz,rfl⟩:=hw
      let v:ℂ:=-I*z
      have hv:v∈verticalStrip y:=rotate_to_vertical hz
      let u:=annularExp v/(ρ:ℂ)
      have hu:u∈ring l 1:=by
        change l<‖annularExp v/(ρ:ℂ)‖∧‖annularExp v/(ρ:ℂ)‖<1
        rw [norm_div,norm_real,Real.norm_of_nonneg hρ.le]
        have he:=annularExp_maps hv
        exact ⟨(lt_div_iff₀ hρ).mpr (by rw [mul_comm,hρl];exact he.1),
          (div_lt_one hρ).mpr he.2⟩
      refine ⟨u,hu,?_⟩
      change A ((ρ:ℂ)*(annularExp v/(ρ:ℂ)))=P z
      rw [show ((ρ:ℂ)*(annularExp v/(ρ:ℂ)))=annularExp v by field_simp [hρC],
        hAP _ (hLowS hv)]
      congr 1
      dsimp [v];linear_combination (-z)*I_sq
  obtain ⟨Ω,μ,hΩ,hΩBall,b,hb,hba,hEq⟩:=actual_physical_QC_filling H hp (hBd.mono hBcollar) hBP
  let r:=Real.exp (2*Real.pi*(-b))
  let R:=Real.exp (2*Real.pi*b)
  have hlr:l<r:=Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg (hba.trans hay)) Real.two_pi_pos)
  have hr:r<1:=Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.mpr hb))
  have hR:1<R:=Real.one_lt_exp_iff.mpr (mul_pos Real.two_pi_pos hb)
  have hRT:R<T:=Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)
  obtain ⟨D,C,Q,J,G⟩:=actual_complete_filled_annular_chart hK H.inner hΩ hΩBall hl hlr hr hR hRT
    hBd hBne hEq hPLow
  let j:ℂ→ℂ:=fun w=>J (w/(ρ:ℂ))
  have hScale':MapsTo (fun w:ℂ=>w/(ρ:ℂ)) (roundAnnulus h) (ring l T):=by
    intro w hw
    change l<‖w/(ρ:ℂ)‖∧‖w/(ρ:ℂ)‖<T
    rw [norm_div,norm_real,Real.norm_of_nonneg hρ.le]
    exact ⟨(lt_div_iff₀ hρ).mpr (by rw [mul_comm,hρl];exact hw.1),
      (div_lt_iff₀ hρ).mpr (by rw [mul_comm,hρT];exact hw.2)⟩
  have hScaleB:BijOn (fun w:ℂ=>w/(ρ:ℂ)) (roundAnnulus h) (ring l T):=by
    refine ⟨hScale',fun u hu v hv he=> (div_left_inj' hρC).mp he,?_⟩
    intro w hw
    exact ⟨(ρ:ℂ)*w,hScale hw,by field_simp [hρC]⟩
  have hjd:DifferentiableOn ℂ j (roundAnnulus h):=G.chart.comp (differentiableOn_id.div_const _) hScale'
  have hjb:BijOn j (roundAnnulus h) (D\C):=G.annular.comp hScaleB
  refine ⟨D,C,Q,j,G.disk,G.bounded,⟨T,zero_lt_one.trans hT,G.diskHomeo⟩,
    G.compact,G.contained,G.physical,G.unramified,G.inner,?_,hjd,hjb,?_⟩
  · obtain ⟨H₀,hIC,hIV,hId,hIQ,hLowJ⟩:=G.cap
    refine ⟨H₀,D₀,H.jordan,H.inner,hIC,hIV,hId,hIQ,y,hy,hyh,fun z hz=>?_⟩
    have hw:annularExp z/(ρ:ℂ)∈ring l 1:=by
      change l<‖annularExp z/(ρ:ℂ)‖∧‖annularExp z/(ρ:ℂ)‖<1
      rw [norm_div,norm_real,Real.norm_of_nonneg hρ.le]
      have he:=annularExp_maps hz
      exact ⟨(lt_div_iff₀ hρ).mpr (by rw [mul_comm,hρl];exact he.1),(div_lt_one hρ).mpr he.2⟩
    change J (annularExp z/(ρ:ℂ))=H₀ (P (I*z))
    rw [hLowJ hw]
    change H₀ (A ((ρ:ℂ)*(annularExp z/(ρ:ℂ))))=H₀ (P (I*z))
    rw [show ((ρ:ℂ)*(annularExp z/(ρ:ℂ)))=annularExp z by field_simp [hρC],hAP _ (hLowS hz)]
  · intro z hz
    rw [show j (annularExp z)=J (annularExp z/(ρ:ℂ)) from rfl,
      G.relates _ (hScale' (annularExp_maps hz))]
    change A ((ρ:ℂ)*(annularExp z/(ρ:ℂ)))=P (I*z)
    rw [show ((ρ:ℂ)*(annularExp z/(ρ:ℂ)))=annularExp z by field_simp [hρC],hAP _ hz]

end GeneralMultibrot.ActualUniversalEndFilledChart
