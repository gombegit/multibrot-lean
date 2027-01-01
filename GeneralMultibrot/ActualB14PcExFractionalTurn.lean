/- Explicit fractional peripheral turn from the identity to a
checked genuine integer annular QC twist. All intermediate
maps are radial-norm preserving with exact inverse. Their
literal rim trace is the prescribed signed integer circle. -/
module
public import GeneralMultibrot.ActualB14PcExPeripheralIntegerClass
public import GeneralMultibrot.ActualB14PcExSupportedIsotopy
public import GeneralMultibrot.ActualAKLSAnnularTwist
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAKLSAnnularTwist
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualAKLSLogCollarCalibration
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "J₁"=>Set.prod I₁ (univ:Set ℂ)
set_option maxHeartbeats 5000000

def radiusCut (a b:ℝ)(z:ℂ):ℝ:=
  cutoff (Real.log a/(2*Real.pi)) (Real.log b/(2*Real.pi))
    (Real.log (max a ‖z‖)/(2*Real.pi))
def radialTurn (χ:ℂ→ℝ)(k:ℤ)(p:ℝ × ℂ):ℂ:=
  p.2*exp ((p.1:ℂ)*(k:ℂ)*angularDeck*(χ p.2:ℂ))

private theorem cutoff_log_order {a b:ℝ}(ha:0<a)(hab:a<b):
    Real.log a/(2*Real.pi)<Real.log b/(2*Real.pi):=
  div_lt_div_of_pos_right (Real.strictMonoOn_log ha (ha.trans hab) hab) Real.two_pi_pos

theorem radiusCut_continuous {a b:ℝ}(ha:0<a):Continuous (radiusCut a b):=by
  have hm:Continuous (fun z:ℂ=>max a ‖z‖):=continuous_const.max continuous_norm
  have hl:Continuous (fun z:ℂ=>Real.log (max a ‖z‖)):=hm.log (fun z=>ne_of_gt (ha.trans_le (le_max_left _ _)))
  unfold radiusCut cutoff
  exact Real.smoothTransition.continuous.comp (((hl.div_const _).sub continuous_const).div_const _)

theorem radiusCut_zero {a b:ℝ}(ha:0<a)(hab:a<b){z:ℂ}(hz:‖z‖≤a):
    radiusCut a b z=0:=by
  have he:max a ‖z‖=a:=max_eq_left hz
  unfold radiusCut cutoff
  rw[he,sub_self,zero_div]
  exact Real.smoothTransition.zero_of_nonpos le_rfl

theorem radiusCut_one {a b:ℝ}(ha:0<a)(hab:a<b){z:ℂ}(hz:b≤‖z‖):
    radiusCut a b z=1:=by
  have hzA:a≤‖z‖:=hab.le.trans hz
  have hlog:Real.log b≤Real.log ‖z‖:=Real.log_le_log (ha.trans hab) hz
  have hh:0<Real.log b/(2*Real.pi)-Real.log a/(2*Real.pi):=sub_pos.2 (cutoff_log_order ha hab)
  unfold radiusCut cutoff
  rw[max_eq_right hzA]
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div hh).2
  linarith[div_le_div_of_nonneg_right hlog Real.two_pi_pos.le]

private theorem radialTurn_re (t u:ℝ)(k:ℤ):((t:ℂ)*(k:ℂ)*angularDeck*(u:ℂ)).re=0:=by
  unfold angularDeck;simp[Complex.mul_re,Complex.mul_im] <;> ring

theorem radialTurn_norm (χ:ℂ→ℝ)(k:ℤ)(p:ℝ × ℂ):
    ‖radialTurn χ k p‖=‖p.2‖:=by
  rw[radialTurn,norm_mul,norm_exp,radialTurn_re,Real.exp_zero,mul_one]

theorem radialTurn_continuous {χ:ℂ→ℝ}(hχ:Continuous χ)(k:ℤ):Continuous (radialTurn χ k):=by
  unfold radialTurn
  exact continuous_snd.mul (continuous_exp.comp
    (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul continuous_const |>.mul
      (Complex.continuous_ofReal.comp (hχ.comp continuous_snd))))

theorem radialTurn_inverse {χ:ℂ→ℝ}
    (hχ:∀z w:ℂ,‖z‖=‖w‖→χ z=χ w)(k:ℤ)(t:ℝ)(z:ℂ):
    radialTurn χ (-k) (t,radialTurn χ k (t,z))=z:=by
  have he:χ (radialTurn χ k (t,z))=χ z:=hχ _ _ (radialTurn_norm χ k (t,z))
  dsimp[radialTurn]
  rw[show χ (z*exp ((t:ℂ)*(k:ℂ)*angularDeck*(χ z:ℂ)))=χ z from he]
  have hPhase:exp ((t:ℂ)*(k:ℂ)*angularDeck*(χ z:ℂ))*exp ((t:ℂ)*((-k:ℤ):ℂ)*angularDeck*(χ z:ℂ))=1:=by
    rw[←exp_add]
    push_cast
    rw[show (t:ℂ)*(k:ℂ)*angularDeck*(χ z:ℂ)+(t:ℂ)*(-(k:ℂ))*angularDeck*(χ z:ℂ)=0 by ring,exp_zero]
  rw[mul_assoc,hPhase,mul_one]

/-- At time one the explicit fractional turn is exactly the
existing checked integer annular QC map. -/
theorem actual_radiusCut_integer_QC {a b:ℝ}(ha:0<a)(hab:a<b)(k:ℤ):
    ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧∀z:ℂ,radialTurn (radiusCut a b) k (1,z)=T z:=by
  let l:=Real.log a/(2*Real.pi)
  let u:=Real.log b/(2*Real.pi)
  have hlu:l<u:=cutoff_log_order ha hab
  obtain ⟨T,β,hT,hT0,hExp,hNorm,hLow,hHigh⟩:=actual_integer_annular_twist hlu k
  refine ⟨T,β,hT,?_⟩
  intro z
  by_cases hz:z=0
  · subst z;simp[radialTurn,hT0]
  let w:=normalizedLog z
  have hw:annularExp w=z:=annularExp_normalizedLog hz
  have hwRe:w.re=Real.log ‖z‖/(2*Real.pi):=by
    rw[←hw,annular_exp_norm,Real.log_exp]
    field_simp [Real.two_pi_pos.ne']
  by_cases hzL:‖z‖≤a
  · have hwl:w.re≤l:=by rw[hwRe];exact div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.2 hz) hzL) Real.two_pi_pos.le
    rw[show T z=z from hw ▸ hLow w hwl]
    simp[radialTurn,radiusCut_zero ha hab hzL]
  · have hza:a≤‖z‖:=(le_of_not_ge hzL)
    have hcut:radiusCut a b z=cutoff l u w.re:=by rw[radiusCut,max_eq_right hza,hwRe]
    rw[←hw,hExp]
    have hcut':radiusCut a b (annularExp w)=cutoff l u w.re:=by rw[hw,hcut]
    rw[radialTurn,Complex.ofReal_one,one_mul,hcut']
    unfold annularExp angularDeck
    rw[←exp_add]
    congr 1
    ring

theorem actual_PcEx_round_twist (outer:Bool){r:ℝ}(hr:1<r)(k:ℤ):
    ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧
      ∃P:PcExIsotopy T (if outer then {z|1/r<‖z‖} else {z|‖z‖<r}),
        (∀t∈I₁,P.P (t,1)=circleLoop k t)∧
        (∀t∈I₁,P.P (t,0)=0)∧
        (∀z,z∈roundPeripheral outer→T z=z)∧T 0=0:=by
  classical
  have hrp:0<r:=zero_lt_one.trans hr
  have hri:1/r<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hr
  let a:ℝ:=if outer then 1/r else 1
  let b:ℝ:=if outer then 1 else r
  have ha:0<a:=by cases outer <;> simp[a,hrp]
  have hab:a<b:=by cases outer <;> simp[a,b,hr,inv_lt_one_of_one_lt₀ hr]
  let χ:ℂ→ℝ:=if outer then radiusCut a b else fun z=>1-radiusCut a b z
  have hχ:Continuous χ:=by
    cases outer
    · exact continuous_const.sub (radiusCut_continuous ha)
    · exact radiusCut_continuous ha
  have hχnorm:∀z w:ℂ,‖z‖=‖w‖→χ z=χ w:=by
    intro z w h;cases outer <;> simp[χ,radiusCut,h]
  have hχ1:χ 1=1:=by
    cases outer
    · change 1-radiusCut a b 1=1
      have h:a=1:=rfl
      rw[radiusCut_zero ha hab (by simp[h]),sub_zero]
    · change radiusCut a b 1=1
      have h:b=1:=rfl
      exact radiusCut_one ha hab (by simp[h])
  have hχOut:∀z:ℂ,z∉(if outer then {z:ℂ|1/r<‖z‖} else {z|‖z‖<r})→χ z=0:=by
    intro z hz
    cases outer
    · change 1-radiusCut a b z=0
      have h:b= r:=rfl
      rw[radiusCut_one ha hab (le_of_not_gt hz),sub_self]
    · exact radiusCut_zero ha hab (le_of_not_gt hz)
  have hEnd:∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧∀z:ℂ,radialTurn χ k (1,z)=T z:=by
    cases outer
    · obtain ⟨T,β,hT,hE⟩:=actual_radiusCut_integer_QC ha hab (-k)
      refine ⟨T,β,hT,?_⟩
      intro z;rw[←hE z]
      change z*exp ((1:ℂ)*(k:ℂ)*angularDeck*((1-radiusCut a b z:ℝ):ℂ))=
        z*exp ((1:ℂ)*((-k:ℤ):ℂ)*angularDeck*(radiusCut a b z:ℂ))
      congr 1
      simp only[one_mul,Int.cast_neg,ofReal_sub,ofReal_one]
      rw[show (k:ℂ)*angularDeck*(1-(radiusCut a b z:ℂ))=
        (k:ℂ)*angularDeck+(-(k:ℂ))*angularDeck*(radiusCut a b z:ℂ) by ring,
        exp_add,exp_int_deck,one_mul]
    · exact actual_radiusCut_integer_QC ha hab k
  obtain ⟨T,β,hT,hT'⟩:=hEnd
  let P:PcExIsotopy T (if outer then {z|1/r<‖z‖} else {z|‖z‖<r}):=
    {P:=radialTurn χ k,Q:=radialTurn χ (-k),
      contP:=(radialTurn_continuous hχ k).continuousOn,
      contQ:=(radialTurn_continuous hχ (-k)).continuousOn,
      left:=fun t ht z=>radialTurn_inverse hχnorm k t z,
      right:=fun t ht z=>by simpa using radialTurn_inverse hχnorm (-k) t z,
      start:=fun z=>by simp[radialTurn],finish:=hT',
      out:=fun t ht z hz=>by simp[radialTurn,hχOut z hz]}
  refine ⟨T,β,hT,P,?_,?_,?_,?_⟩
  · intro t ht
    change radialTurn χ k (t,1)=circleLoop k t
    simp[radialTurn,circleLoop,hχ1]
  · intro t ht;change radialTurn χ k (t,0)=0;simp[radialTurn]
  · intro z hz;rw[←hT' z]
    have hχLow:χ z=1:=by
      cases outer
      · change 1-radiusCut a b z=1
        exact sub_eq_self.2 (radiusCut_zero ha hab hz.2)
      · exact radiusCut_one ha hab hz
    simp[radialTurn,hχLow,exp_int_deck]
  · rw[←hT' 0];simp[radialTurn]

end GeneralMultibrot.ActualB14PieceQc
