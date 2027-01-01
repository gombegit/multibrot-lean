/- Actual disk-supported Alexander contraction with the center
fixed at every time AND a jointly continuous inverse. The
formula is the genuine scaling of the given homeomorphism. -/
module
public import GeneralMultibrot.ActualRelativeDiskAlexander
public import GeneralMultibrot.ActualB14PcExAllCollarAlignment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4000000
local notation "I₁"=>Icc (0:ℝ) 1

def pcExAlexander (F:ℂ≃ₜℂ)(p:ℝ × ℂ):ℂ:=
  if p.1=0 then p.2 else (p.1:ℂ)*F (p.2/(p.1:ℂ))

private theorem pcEx_map_ball_of_support (F:ℂ≃ₜℂ){r:ℝ}
    (hOut:∀z:ℂ,r≤‖z‖→F z=z):
    ∀z:ℂ,‖z‖<r→‖F z‖<r:=by
  intro z hz
  by_contra! h
  have he:F (F z)=F z:=hOut _ h
  exact hz.not_ge ((F.injective he) ▸ h)

private theorem pcEx_inverse_support (F:ℂ≃ₜℂ){r:ℝ}
    (hOut:∀z:ℂ,r≤‖z‖→F z=z):
    ∀z:ℂ,r≤‖z‖→F.symm z=z:=by
  intro z hz
  exact F.injective (by rw[F.apply_symm_apply,hOut z hz])

theorem actual_pcExAlexander_continuous (F:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (hOut:∀z:ℂ,r≤‖z‖→F z=z):
    ContinuousOn (pcExAlexander F) (I₁×ˢ (univ:Set ℂ)):=by
  let A:=pcExAlexander F
  have hBound(t:ℝ)(ht:0≤t)(z:ℂ):‖A (t,z)-z‖≤2*r*t:=by
    by_cases he:t=0
    · subst t;simp[A,pcExAlexander]
    have ht':0<t:=lt_of_le_of_ne ht (Ne.symm he)
    have htc:(t:ℂ)≠0:=by exact_mod_cast he
    have hDiv:‖z/(t:ℂ)‖=‖z‖/t:=by rw[norm_div,norm_real,Real.norm_of_nonneg ht]
    by_cases hz:‖z‖<r*t
    · have hSmall:‖z/(t:ℂ)‖<r:=by rw[hDiv];exact (div_lt_iff₀ ht').2 hz
      have hImg:=pcEx_map_ball_of_support F hOut _ hSmall
      have hA:‖A (t,z)‖<r*t:=by
        rw[show A (t,z)=(t:ℂ)*F (z/(t:ℂ)) from if_neg he,norm_mul,norm_real,Real.norm_of_nonneg ht]
        simpa only[mul_comm r t] using (mul_lt_mul_iff_right₀ ht').2 hImg
      exact (norm_sub_le _ _).trans (by linarith)
    · have hLarge:r≤‖z/(t:ℂ)‖:=by rw[hDiv];exact (le_div_iff₀ ht').2 (le_of_not_gt hz)
      have hAz:A (t,z)=z:=by rw[show A (t,z)=(t:ℂ)*F (z/(t:ℂ)) from if_neg he,
        hOut _ hLarge,mul_comm,div_mul_cancel₀ _ htc]
      rw[hAz,sub_self,norm_zero];positivity
  intro x hx
  by_cases h0:x.1=0
  · have hAx:A x=x.2:=if_pos h0
    change Tendsto A (𝓝[I₁×ˢ (univ:Set ℂ)] x) (𝓝 (A x))
    rw[hAx]
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hT1:Tendsto (fun y:ℝ × ℂ=>y.1) (𝓝[I₁×ˢ (univ:Set ℂ)] x) (𝓝 0):=
      h0 ▸ continuous_fst.continuousAt.continuousWithinAt
    have hT2:Tendsto (fun y:ℝ × ℂ=>y.2) (𝓝[I₁×ˢ (univ:Set ℂ)] x) (𝓝 x.2):=
      continuous_snd.continuousAt.continuousWithinAt
    have hεr:0<ε/(4*r):=by positivity
    filter_upwards[hT1.eventually (Iio_mem_nhds hεr),
      hT2.eventually (ball_mem_nhds x.2 (show 0<ε/2 by positivity)),self_mem_nhdsWithin] with y hy1 hy2 hy
    rw[dist_eq_norm] at hy2
    have hh:‖A y-x.2‖≤‖A y-y.2‖+‖y.2-x.2‖:=by
      calc _=‖(A y-y.2)+(y.2-x.2)‖:=by congr 1;ring
           _≤_:=norm_add_le _ _
    have hySmall:2*r*y.1<ε/2:=by
      have he: y.1*(4*r)<ε:=(lt_div_iff₀ (by positivity :0<4*r)).1 hy1
      nlinarith
    rw[dist_eq_norm]
    exact hh.trans_lt (by linarith[hBound y.1 hy.1.1 y.2])
  · have hN:{y:ℝ × ℂ|y.1≠0}∈𝓝 x:=((isClosed_singleton.isOpen_compl).preimage continuous_fst).mem_nhds h0
    have hEq:A=ᶠ[𝓝 x](fun y:ℝ × ℂ=>(y.1:ℂ)*F (y.2/(y.1:ℂ))):=by
      filter_upwards[hN] with y hy;exact if_neg hy
    have hxc:(x.1:ℂ)≠0:=by exact_mod_cast h0
    have hC:ContinuousAt (fun y:ℝ × ℂ=>(y.1:ℂ)*F (y.2/(y.1:ℂ))) x:=by
      have htC:ContinuousAt (fun y:ℝ × ℂ=>(y.1:ℂ)) x:=by fun_prop
      exact htC.mul (F.continuous.continuousAt.comp (continuous_snd.continuousAt.div htC hxc))
    exact (hC.congr hEq.symm).continuousWithinAt

theorem actual_pcExAlexander_fix (F:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (hOut:∀z:ℂ,r≤‖z‖→F z=z):
    ∀t∈I₁,∀z:ℂ,r≤‖z‖→pcExAlexander F (t,z)=z:=by
  intro t ht z hz
  by_cases ht0:t=0
  · simp[pcExAlexander,ht0]
  have ht':0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htc:(t:ℂ)≠0:=by exact_mod_cast ht0
  have hLarge:r≤‖z/(t:ℂ)‖:=by
    rw[norm_div,norm_real,Real.norm_of_nonneg ht.1,le_div_iff₀ ht']
    exact (mul_le_of_le_one_right hr.le ht.2).trans hz
  rw[pcExAlexander,if_neg ht0,hOut _ hLarge,mul_comm,div_mul_cancel₀ _ htc]

theorem actual_pcExAlexander_fix_zero (F:ℂ≃ₜℂ)(h0:F 0=0)(t:ℝ):
    pcExAlexander F (t,0)=0:=by by_cases ht:t=0 <;> simp[pcExAlexander,ht,h0]

theorem actual_pcExAlexander_inverse (F:ℂ≃ₜℂ)(t:ℝ)(z:ℂ):
    pcExAlexander F.symm (t,pcExAlexander F (t,z))=z:=by
  by_cases ht:t=0
  · simp[pcExAlexander,ht]
  have htc:(t:ℂ)≠0:=by exact_mod_cast ht
  simp only[pcExAlexander,ht,if_false]
  have he:((t:ℂ)*F (z/(t:ℂ)))/(t:ℂ)=F (z/(t:ℂ)):=by
    rw[mul_comm (t:ℂ),mul_div_cancel_right₀ _ htc]
  rw[he,F.symm_apply_apply,mul_comm (t:ℂ),div_mul_cancel₀ _ htc]

theorem actual_pcExAlexander_full (F:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (h0:F 0=0)(hOut:∀z:ℂ,r≤‖z‖→F z=z):
    ContinuousOn (pcExAlexander F) (I₁×ˢ (univ:Set ℂ))∧
    ContinuousOn (pcExAlexander F.symm) (I₁×ˢ (univ:Set ℂ))∧
    (∀t∈I₁,Injective (fun z:ℂ=>pcExAlexander F (t,z)))∧
    (∀t z,pcExAlexander F.symm (t,pcExAlexander F (t,z))=z)∧
    (∀t z,pcExAlexander F (t,pcExAlexander F.symm (t,z))=z)∧
    (∀z,pcExAlexander F (0,z)=z)∧
    (∀z,pcExAlexander F (1,z)=F z)∧
    (∀t,pcExAlexander F (t,0)=0)∧
    (∀t∈I₁,∀z:ℂ,r≤‖z‖→pcExAlexander F (t,z)=z):=by
  refine ⟨actual_pcExAlexander_continuous F hr hOut,
    actual_pcExAlexander_continuous F.symm hr (pcEx_inverse_support F hOut),?_,
    actual_pcExAlexander_inverse F,(by simpa only[Homeomorph.symm_symm] using actual_pcExAlexander_inverse F.symm),
    fun z=>by simp[pcExAlexander],fun z=>by simp[pcExAlexander],
    actual_pcExAlexander_fix_zero F h0,actual_pcExAlexander_fix F hr hOut⟩
  intro t ht x y he
  change pcExAlexander F (t,x) = pcExAlexander F (t,y) at he
  rw[←actual_pcExAlexander_inverse F t x,←actual_pcExAlexander_inverse F t y,he]

end GeneralMultibrot.ActualB14PieceQc
