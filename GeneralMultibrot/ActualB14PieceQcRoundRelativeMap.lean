/-  The actual round patch has bounded local QC on the open
piece and an exact pair of mutually inverse based universal lifts.
The ambient comparison is preserved on the whole thick core. -/
module
public import GeneralMultibrot.ActualB14PieceQcRoundPatchHomeomorph
public import GeneralMultibrot.UnboundedMotionLiftCompare
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedPunctureCharts
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4200000
local notation "𝔻"=>ball (0:ℂ) 1
variable {ι:Type*}[Fintype ι]{r ρ:ℝ}(P Q:RoundAtlas ι r)

lemma actual_round_atlas_chart_sandwich_localQC (A B:ℂ≃ₜℂ)
    (hA:DifferentiableOn ℂ A.symm (pieAnn r))(hB:DifferentiableOn ℂ B.symm (pieAnn r))
    {z:ℂ}(hz:A z∈pieAnn r):BoundedLocalQC (B.symm∘A) z 2:=by
  let U:=A.symm '' pieAnn r
  have hWo:IsOpen (pieAnn r):=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU:IsOpen U:=A.symm.isOpenMap _ hWo
  have hAz:MapsTo A U (pieAnn r):=by rintro _ ⟨w,hw,rfl⟩;simpa using hw
  have he:EqOn (invFunOn A.symm (pieAnn r)) A U:=by
    rintro _ ⟨w,hw,rfl⟩
    rw [A.apply_symm_apply]
    exact A.symm.injective.injOn.leftInvOn_invFunOn hw
  have hAd:DifferentiableOn ℂ A U:=(DifferentiableOn.invFunOn hA hWo A.symm.injective.injOn).congr he.symm
  have hD:DifferentiableOn ℂ (B.symm∘A) U:=hB.comp hAd hAz
  have hz':z∈U:=⟨A z,hz,A.symm_apply_apply z⟩
  exact actual_holomorphic_local_QC_two hU hD hz' (ProperExterior.deriv_ne_zero_of_injOn hU hD
    (B.symm.injective.comp A.injective).injOn hz')

theorem actual_roundPatch_localQC (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ)
    {β:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H β){K:ℝ}(hβ:β.K≤K)(hK:2≤K):
    ∀z∈pieDomain P.A P.B r,BoundedLocalQC (roundPatch P Q H) z K:=by
  intro z hz
  have hρ':1/ρ<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hρ)];simpa
  have hρr':1/r<1/ρ:=one_div_lt_one_div_of_lt (zero_lt_one.trans hρ) hρr
  by_cases hA:1/ρ<‖P.A z‖
  · have hq:=actual_round_atlas_chart_sandwich_localQC P.A Q.A P.dA Q.dA ⟨hρr'.trans hA,hz.1⟩
    have hU:IsOpen {z:ℂ|1/ρ<‖P.A z‖}:=isOpen_lt continuous_const P.A.continuous.norm
    exact (hq.mono hK).congr (eventually_of_mem (hU.mem_nhds hA) (fun w hw=>(roundPatch_extended_outer P Q hρ hρr H h hw).symm))
  · by_cases hB:∃i,‖P.B i z‖<ρ
    · obtain ⟨i,hi⟩:=hB
      have hq:=actual_round_atlas_chart_sandwich_localQC (P.B i) (Q.B i) (P.dB i) (Q.dB i) ⟨hz.2 i,hi.trans hρr⟩
      have hU:IsOpen {z:ℂ|‖P.B i z‖<ρ}:=isOpen_lt (P.B i).continuous.norm continuous_const
      exact (hq.mono hK).congr (eventually_of_mem (hU.mem_nhds hi) (fun w hw=>(roundPatch_extended_inner P Q hρ hρr H h hw).symm))
    · have hA':‖P.A z‖<ρ:=(le_of_not_gt hA).trans_lt (hρ'.trans hρ)
      have hB':∀i,1/ρ<‖P.B i z‖:=fun i=>(hρ'.trans hρ).trans_le (le_of_not_gt (fun he=>hB ⟨i,he⟩))
      have hU:IsOpen {z:ℂ|‖P.A z‖<ρ∧∀i:ι,1/ρ<‖P.B i z‖}:=by
        rw[show {z:ℂ|‖P.A z‖<ρ∧∀i:ι,1/ρ<‖P.B i z‖}={z:ℂ|‖P.A z‖<ρ}∩⋂i:ι,{z:ℂ|1/ρ<‖P.B i z‖} by ext z;simp]
        exact (isOpen_lt P.A.continuous.norm continuous_const).inter (isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const (P.B i).continuous.norm)
      have hq:BoundedLocalQC (H:ℂ→ℂ) z K:=⟨H,β,hH,hβ,Eventually.of_forall fun _=>rfl⟩
      exact hq.congr (eventually_of_mem (hU.mem_nhds ⟨hA',hB'⟩)
        (fun x hx=>(roundPatch_extended_core P Q hρ hρr H h hx.1.le (fun i=>(hx.2 i).le)).symm))

theorem actual_roundPatch_collar_eq (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):
    ∀i w,1/r<‖w‖→‖w‖≤1→ roundPatch P Q H (pieCollar P.A P.B i w)=pieCollar Q.A Q.B i w:=by
  intro i w hw hw'
  have hρ':1/ρ<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hρ)];simpa
  cases i with
  | none=>
    change roundPatch P Q H (P.A.symm w⁻¹)=Q.A.symm w⁻¹
    have hw0:0<‖w‖:=(one_div_pos.2 (zero_lt_one.trans (hρ.trans hρr))).trans hw
    have hA:1/ρ<‖P.A (P.A.symm w⁻¹)‖:=by
      rw[P.A.apply_symm_apply,norm_inv]
      exact hρ'.trans_le (by rw[one_le_inv₀ hw0];exact hw')
    rw[roundPatch_extended_outer P Q hρ hρr H h hA]
    simp[patchOuter]
  | some i=>
    change roundPatch P Q H ((P.B i).symm w)=(Q.B i).symm w
    have hi:‖P.B i ((P.B i).symm w)‖<ρ:=by rw[(P.B i).apply_symm_apply];exact hw'.trans_lt hρ
    rw[roundPatch_extended_inner P Q hρ hρr H h hi]
    simp[patchInner]

/-- Same cover, same based lifts. This is the actual analytic
transport needed by the finite-atlas PieceQc argument. -/
theorem actual_roundPatch_relative_map (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ)
    {β γ:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H β)
    (hI:NoWanderingDomains.IsQCAnalytic H.symm γ){K:ℝ}(hβ:β.K≤K)(hγ:γ.K≤K)(hK:2≤K)
    (A B:Region (ι:=Option ι) r)
    (hA:A.O=pieDomain P.A P.B r)(hB:B.O=pieDomain Q.A Q.B r)
    (hφ:A.φ=pieCollar P.A P.B)(hψ:B.φ=pieCollar Q.A Q.B)
    (hA0:A.p 0=A.φ none 1)(hB0:B.p 0=B.φ none 1):
    ∃D:RelativeMap A B K,D.H=roundPatch P Q H∧D.I=roundPatch Q P H.symm:=by
  let R:=actual_roundPatch_homeomorph P Q hρ hρr H h
  have hs:=roundBandAlignment_symm P Q H h
  have hR:MapsTo R A.O B.O:=by rw[hA,hB];exact actual_roundPatch_maps_piece P Q hρ hρr H h
  have hS:MapsTo R.symm B.O A.O:=by rw[hA,hB];exact actual_roundPatch_maps_piece Q P hρ hρr H.symm hs
  have hRp:B.p 0=R (A.p 0):=by
    rw[hA0,hB0,hφ,hψ]
    exact (actual_roundPatch_collar_eq P Q hρ hρr H h none 1
      (by rw[norm_one,div_lt_iff₀ (zero_lt_one.trans (hρ.trans hρr)),one_mul];exact hρ.trans hρr) (by simp)).symm
  have hSp:A.p 0=R.symm (B.p 0):=by rw[hRp,R.symm_apply_apply]
  have hA0':(0:ℂ)∈𝔻:=mem_ball_self one_pos
  obtain ⟨L,hL,hLm,hLe,hL0⟩:=actual_lift_convex B.cover B.opn (convex_ball (0:ℂ) 1)
    (R.continuous.continuousOn.comp A.cover.diff.continuousOn A.cover.maps) (hR.comp A.cover.maps) hA0' hA0' hRp
  obtain ⟨J,hJ,hJm,hJe,hJ0⟩:=actual_lift_convex A.cover A.opn (convex_ball (0:ℂ) 1)
    (R.symm.continuous.continuousOn.comp B.cover.diff.continuousOn B.cover.maps) (hS.comp B.cover.maps) hA0' hA0' hSp
  have hJL:∀z∈𝔻,J (L z)=z:=by
    have he:=lift_eq (q:=A.p) (convex_ball (0:ℂ) 1).isPreconnected (hJ.comp hL hLm) continuous_id.continuousOn
      (fun x hx=>A.cover.inj_near (mem_ball1.1 (hJm (hLm hx))))
      (fun x hx=>by change A.p (J (L x))=A.p x;rw[hJe _ (hLm hx),Function.comp_apply,hLe _ hx,Function.comp_apply,R.symm_apply_apply])
      hA0' (by change J (L 0)=0;rw[hL0,hJ0])
    exact he
  have hLJ:∀z∈𝔻,L (J z)=z:=by
    have he:=lift_eq (q:=B.p) (convex_ball (0:ℂ) 1).isPreconnected (hL.comp hJ hJm) continuous_id.continuousOn
      (fun x hx=>B.cover.inj_near (mem_ball1.1 (hLm (hJm hx))))
      (fun x hx=>by change B.p (L (J x))=B.p x;rw[hLe _ (hJm hx),Function.comp_apply,hJe _ hx,Function.comp_apply,R.apply_symm_apply])
      hA0' (by change L (J 0)=0;rw[hJ0,hL0])
    exact he
  let D:RelativeMap A B K:={
    H:=R,I:=R.symm,L:=L,J:=J,hH:=R.continuous.continuousOn,
    hI:=R.symm.continuous.continuousOn,mH:=hR,mI:=hS,invH:=fun z _=>R.symm_apply_apply z,
    invI:=fun z _=>R.apply_symm_apply z,
    qH:=by rw[hA];exact actual_roundPatch_localQC P Q hρ hρr H h hH hβ hK,
    qI:=by rw[hB];exact actual_roundPatch_localQC Q P hρ hρr H.symm hs hI hγ hK,
    collarH:=by rw[hφ,hψ];exact actual_roundPatch_collar_eq P Q hρ hρr H h,
    collarI:=by rw[hφ,hψ];exact actual_roundPatch_collar_eq Q P hρ hρr H.symm hs,
    hL:=hL,hJ:=hJ,mL:=hLm,mJ:=hJm,pinL:=hL0,pinJ:=hJ0,sqL:=hLe,sqJ:=hJe,invL:=hJL,invJ:=hLJ}
  exact ⟨D,rfl,rfl⟩

end GeneralMultibrot.ActualB14PieceQc
