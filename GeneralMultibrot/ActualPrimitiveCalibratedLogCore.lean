/- Direct global logarithm and calibrated descent. Neither winding
of arbitrary translated circles nor a global QC power lift is needed
for these statements. -/
module
public import GeneralMultibrot.CanonicalWinding
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualPrimitiveCalibratedZeroTwistFragment
set_option maxHeartbeats 3000000

theorem actual_marked_global_annular_log {H:ℂ→ℂ}
    (hH:Continuous H)(hHne:∀w:ℂ,w≠0→H w≠0)
    {a b:ℝ}(ha:0<a)(hab:a<b)
    {L:ℂ→ℂ}(hL:ContinuousOn L {w:ℂ|a≤‖w‖∧‖w‖≤b})
    (hLog:∀w:ℂ,a≤‖w‖→‖w‖≤b→Complex.exp (L w)=H w/w):
    ∃M:ℂ→ℂ,Continuous M∧(∀z,Complex.exp (M z)=H (Complex.exp z))∧
      (∀z:ℂ,a≤‖Complex.exp z‖→‖Complex.exp z‖≤b→
        M z=z+L (Complex.exp z)):=by
  have hb:0<b:=ha.trans hab
  have hU:IsSimplyConnected (univ:Set ℂ):=
    (convex_univ (𝕜:=ℝ) (E:=ℂ)).isSimplyConnected ⟨0,mem_univ _⟩
  have hComp:Continuous (H∘Complex.exp):=hH.comp Complex.continuous_exp
  have hNe:0∉(H∘Complex.exp) '' (univ:Set ℂ):=by
    rintro ⟨z,_,hz⟩
    exact hHne (Complex.exp z) (Complex.exp_ne_zero z) hz
  obtain ⟨M₀,hM₀On,hME₀On⟩:=
    Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ hComp.continuousOn hNe
  have hM₀:Continuous M₀:=continuousOn_univ.mp hM₀On
  have hME₀ (z:ℂ):Complex.exp (M₀ z)=H (Complex.exp z):=
    hME₀On (mem_univ z)
  let z₀:ℂ:=(Real.log a:ℂ)
  have hz₀:‖Complex.exp z₀‖=a:=by
    simp[z₀,←Complex.ofReal_exp,Real.exp_log ha,abs_of_pos ha]
  have hExp (z:ℂ)(hzA:a≤‖Complex.exp z‖)(hzB:‖Complex.exp z‖≤b):
      Complex.exp (z+L (Complex.exp z))=H (Complex.exp z):=by
    rw[Complex.exp_add,hLog _ hzA hzB]
    field_simp [Complex.exp_ne_zero z]
  obtain ⟨j,hj⟩:=Complex.exp_eq_exp_iff_exists_int.1
    ((hME₀ z₀).trans (hExp z₀ (by rw[hz₀]) (by rw[hz₀];exact hab.le)).symm)
  let T:ℂ:=2*(Real.pi:ℂ)*I
  have hTj:Complex.exp ((j:ℂ)*T)=1:=by
    apply Complex.exp_eq_one_iff.2
    exact ⟨j,rfl⟩
  let M:ℂ→ℂ:=fun z=>M₀ z-(j:ℂ)*T
  have hM:Continuous M:=hM₀.sub continuous_const
  have hME (z:ℂ):Complex.exp (M z)=H (Complex.exp z):=by
    change Complex.exp (M₀ z-(j:ℂ)*T)=_
    rw[Complex.exp_sub,hME₀,hTj,div_one]
  have hMmark:M z₀=z₀+L (Complex.exp z₀):=by
    change M₀ z₀-(j:ℂ)*T=z₀+L (Complex.exp z₀)
    change M₀ z₀=z₀+L (Complex.exp z₀)+(j:ℂ)*T at hj
    rw[hj,add_sub_cancel_right]
  let K:Set ℂ:={w:ℂ|a≤‖w‖∧‖w‖≤b}
  let S:Set ℂ:={z:ℂ|Real.log a≤z.re∧z.re≤Real.log b}
  have hConv:Convex ℝ S:=((convex_Icc (Real.log a) (Real.log b)).linear_preimage Complex.reLm)
  have hS (z:ℂ):z∈S↔Complex.exp z∈K:=by
    change Real.log a≤z.re∧z.re≤Real.log b↔a≤‖Complex.exp z‖∧‖Complex.exp z‖≤b
    rw[Complex.norm_exp,Real.log_le_iff_le_exp ha,Real.le_log_iff_exp_le hb]
  have hzS:z₀∈S:=(hS z₀).2 (by simp[K,hz₀,hab.le])
  have hLC:ContinuousOn (fun z:ℂ=>L (Complex.exp z)) S:=by
    change ContinuousOn (L∘Complex.exp) S
    exact hL.comp Complex.continuous_exp.continuousOn (fun z hz=>(hS z).1 hz)
  have hC:ContinuousOn (fun z:ℂ=>z+L (Complex.exp z)) S:=
    continuous_id.continuousOn.add hLC
  refine ⟨M,hM,hME,?_⟩
  intro z hzA hzB
  have hz:z∈S:=(hS z).2 ⟨hzA,hzB⟩
  have heq:=log_unique hConv.isPreconnected hM.continuousOn hC
    (fun w hw=>(hME w).trans (hExp w ((hS w).1 hw).1 ((hS w).1 hw).2).symm) hzS hz
  change M z-M z₀=z+L (Complex.exp z)-(z₀+L (Complex.exp z₀)) at heq
  rw[hMmark] at heq
  have he:=congrArg (fun w:ℂ=>w+(z₀+L (Complex.exp z₀))) heq
  simpa only [sub_add_cancel] using he

/-- Descend the actual calibrated logarithmic displacement to
the round exterior. Its identity on an actual inner open collar
also makes the extension through the origin continuous. -/
theorem actual_calibrated_log_displacement {G M:ℂ→ℂ}
    (hM:Continuous M)(hE:∀z,Complex.exp (M z)=G (Complex.exp z))
    {r:ℝ}(hr:0<r)
    (hId:∀z,‖Complex.exp z‖≤r→M z=z):
    ∃L:ℂ→ℂ,Continuous L∧
      (∀z:ℂ,L (Complex.exp z)=M z-z)∧
      (∀w:ℂ,w≠0→Complex.exp (L w)=G w/w)∧
      (∀w:ℂ,‖w‖≤r→L w=0):=by
  let T:ℂ:=2*(Real.pi:ℂ)*I
  have hT:Complex.exp T=1:=Complex.exp_two_pi_mul_I
  let l:ℂ→ℂ:=fun z=>M z-z
  have hl:Continuous l:=hM.sub continuous_id
  have hPeriod:Function.Periodic l T:=by
    intro z
    let z₀:ℂ:=(Real.log r:ℂ)
    have hz₀:‖Complex.exp z₀‖=r:=by simp[z₀,←Complex.ofReal_exp,Real.exp_log hr,abs_of_pos hr]
    have hz₀T:‖Complex.exp (z₀+T)‖=r:=by rw[Complex.exp_add,hT,mul_one,hz₀]
    have hShift:Continuous (fun w:ℂ=>M (w+T)):=hM.comp (continuous_id.add continuous_const)
    have he:=log_unique (S:=(univ:Set ℂ)) isPreconnected_univ
      hShift.continuousOn hM.continuousOn
      (fun w _=>by change Complex.exp (M (w+T))=Complex.exp (M w); rw[hE,hE,Complex.exp_add,hT,mul_one]) (mem_univ z₀) (mem_univ z)
    change M (z+T)-M (z₀+T)=M z-M z₀ at he
    rw[hId z₀ hz₀.le,hId (z₀+T) hz₀T.le] at he
    change M (z+T)-(z+T)=M z-z
    linear_combination he
  have hFiber (a b:ℂ)(he:Complex.exp a=Complex.exp b):l a=l b:=by
    obtain ⟨k,hk⟩:=Complex.exp_eq_exp_iff_exists_int.1 he
    have heq:a=b+k•T:=by dsimp[T];rw[zsmul_eq_mul];linear_combination hk
    rw[heq];exact (hPeriod.zsmul k) b
  let Z:=({0}:Set ℂ)ᶜ
  let e:ℂ→Z:=fun z=>⟨Complex.exp z,Complex.exp_ne_zero z⟩
  have hEc:Continuous e:=Complex.continuous_exp.subtype_mk _
  have hEo:IsOpenMap e:=(IsOpen.isOpenEmbedding_subtypeVal isClosed_singleton.isOpen_compl).isOpenMap_iff.mpr Complex.isOpenMap_exp
  have hEs:Surjective e:=fun z=>⟨Complex.log z,Subtype.ext (Complex.exp_log z.2)⟩
  have hEq:IsQuotientMap e:=hEo.isQuotientMap hEc hEs
  let q:Z→ℂ:=fun w=>l (Complex.log w)
  have hqe (z:ℂ):q (e z)=l z:=hFiber (Complex.log (Complex.exp z)) z (Complex.exp_log (Complex.exp_ne_zero _))
  have hqc:Continuous q:=hEq.continuous_iff.2 (by simpa only[Function.comp_def,hqe] using hl)
  let L:ℂ→ℂ:=fun w=>if hw:w≠0 then q ⟨w,hw⟩ else 0
  have hLexp (z:ℂ):L (Complex.exp z)=M z-z:=by
    change (if hw:Complex.exp z≠0 then q ⟨Complex.exp z,hw⟩ else 0)=M z-z
    rw [dif_pos (Complex.exp_ne_zero _)]
    exact hqe z
  have hZero:∀w:ℂ,‖w‖≤r→L w=0:=by
    intro w hw
    by_cases h:w=0
    · simp[L,h]
    · change (if hw:w≠0 then q ⟨w,hw⟩ else 0)=0
      rw [dif_pos h]
      change M (Complex.log w)-Complex.log w=0
      have hLw:‖Complex.exp (Complex.log w)‖≤r:=by rwa[Complex.exp_log h]
      rw[hId _ hLw,sub_self]
  have hLc:Continuous L:=by
    rw[continuous_iff_continuousAt]
    intro w
    by_cases hw:w=0
    · subst w
      have he:L=ᶠ[𝓝 (0:ℂ)] (fun _=>0):=Filter.eventually_of_mem (ball_mem_nhds _ hr)
        (fun z hz=>hZero z (mem_ball_zero_iff.1 hz).le)
      exact continuousAt_const.congr_of_eventuallyEq he
    · have hLZ:ContinuousOn L Z:=by
        rw[continuousOn_iff_continuous_domRestrict]
        convert hqc using 1
        funext z;exact dif_pos z.2
      exact hLZ.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hw)
  refine ⟨L,hLc,hLexp,?_,hZero⟩
  intro w hw
  calc
    Complex.exp (L w)=Complex.exp (L (Complex.exp (Complex.log w))):=by rw[Complex.exp_log hw]
    _=Complex.exp (M (Complex.log w)-Complex.log w):=by rw[hLexp]
    _=G w/w:=by rw[Complex.exp_sub,hE,Complex.exp_log hw]

end GeneralMultibrot.ActualPrimitiveCalibratedZeroTwistFragment
