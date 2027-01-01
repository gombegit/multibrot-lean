/- The TWO actual strict Green cap inclusions persist by
frontier-only continuity on the support-free gap. The outer
inclusion uses preconnectedness and the literal fixed critical
mark 0, so no interior principal continuity or orientation
assumption is needed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
public import GeneralMultibrot.TauCeti.Topology.Frontier
public import GeneralMultibrot.ActualPrimitiveMatedStableCapSandwich
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open TauCeti GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedProjectorCoreCapture
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatedStableCapSandwich
namespace GeneralMultibrot.ActualPrimitiveMatedPrescribedSandwich
set_option autoImplicit false
set_option maxHeartbeats 5500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_mated_closed_cap_frontier_height {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)
    {r:ℝ}{z:ℂ}(hz:z∈frontier {w|matedGreen d a R w≤r}):
    matedGreen d a R z=r:=by
  let t:=matedGreen d a R
  let K:={z:ℂ|t z≤r}
  have ht:Continuous t:=matedGreen_continuous hd a R
  have hK:IsClosed K:=isClosed_le ht continuous_const
  have hO:IsOpen {z:ℂ|t z<r}:=isOpen_lt ht continuous_const
  have hOK:{z:ℂ|t z<r}⊆interior K:=interior_maximal (fun w hw=>show t w ≤ r from le_of_lt hw) hO
  have hLe:t z≤r:=hK.frontier_subset hz
  exact le_antisymm hLe (not_lt.mp fun hlt=>hz.2 (hOK hlt))

theorem actual_mated_prescribed_stable_sandwich
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)(R:ℂ≃ₜℂ)
    {b c h l r:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)
    (hcl:c/(d:ℝ)<l)(hlr:l<r)(hrh:r<h)
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    (F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
      (P×ˢ {z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ))
    (hD:∀p∈P,(⇑(D p):ℂ→ℂ)=F p)
    (hD0:D p₀=Homeomorph.refl ℂ)
    (s:E→ℂ)(hs:ContinuousAt s p₀)(hs0:s p₀≠0)
    (hA:ContinuousAt (fun p=>D p (R 0)) p₀)
    {W:Set ℂ}(hWo:IsOpen W)(hWs:IsSimplyConnected W)
    (hInner0:normalizeReference R (s p₀) hs0 '' {z|matedGreen d a R z≤l}⊆W)
    (hOuter0:closure W⊆normalizeReference R (s p₀) hs0 '' {z|matedGreen d a R z<r}):
    ∀ᶠ p in 𝓝 p₀,∃H:ℂ≃ₜℂ,
      (∀z,H z=s p*(D p (R z)-D p (R 0)))∧H 0=0∧
      H '' {z|greenPotential d a z≤l}⊆W∧
      closure W⊆H '' {z|greenPotential d a z<r}:=by
  let t:=matedGreen d a R
  let N:=normalizeReference R (s p₀) hs0
  let Oi:={z:ℂ|t z≤l}
  let Or:={z:ℂ|t z<r}
  let L:={z:ℂ|t z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  have hl:0<l:=(div_pos (hh.trans (hhb.trans_le hbc)) (by positivity:(0:ℝ)<d)).trans hcl
  have hr:0<r:=hl.trans hlr
  have hIK:IsCompact Oi:=by
    have he:Oi={z:ℂ|t z∈Icc 0 l}:=by
      ext z;exact ⟨fun hz=>⟨matedGreen_nonneg hd a R z,hz⟩,fun hz=>hz.2⟩
    rw[he]
    exact isCompact_matedGreenSet hd a R isCompact_Icc
  have hIb:Bornology.IsBounded Oi:=hIK.isBounded
  obtain ⟨hRo,hRs,hRb,hRK,hRC,hR0⟩:=actual_mated_open_cap hd ha R hr
  have hI0:R 0∈Oi:=by
    change t (R 0)≤l
    simp only[t,matedGreen,R.symm_apply_apply,greenPotential_zero_of_mem hd ha]
    exact hl.le
  have hW0:(0:ℂ)∈W:=hInner0 ⟨_,hI0,by rw[normalizeReference_apply,sub_self,mul_zero]⟩
  have hConn:IsPreconnected (closure W):=hWs.isPathConnected.isConnected.isPreconnected.closure
  let G(p:E):ℂ≃ₜℂ:=if hn:s p≠0 then
    (D p).trans ((Homeomorph.addRight (-D p (R 0))).trans (Homeomorph.mulLeft₀ (s p) hn))
    else Homeomorph.refl ℂ
  have hG(p:E)(hn:s p≠0)(z:ℂ):G p z=s p*(D p z-D p (R 0)):=by simp[G,hn,sub_eq_add_neg]
  have hG0:G p₀=N:=Homeomorph.ext fun z=>by
    rw[hG _ hs0,hD0,normalizeReference_apply];rfl
  have hNon:∀ᶠ p in 𝓝 p₀,s p≠0:=hs.eventually_ne hs0
  have hOff {k:ℝ}(hk:c/(d:ℝ)<k)(hkh:k<h){z:ℂ}(hz:t z=k):z∈Lᶜ:=by
    change t z∉Icc 0 (c/(d:ℝ))∪Icc b c
    rw[hz]
    rintro (hLow|hHigh)
    · exact (not_le_of_gt hk) hLow.2
    · exact (not_le_of_gt (hkh.trans hhb)) hHigh.1
  have hCont(z:ℂ)(hz:z∈Lᶜ):ContinuousAt (fun q:E × ℂ=>G q.1 q.2) (p₀,z):=by
    have hc:ContinuousAt (fun q:E × ℂ=>s q.1*(F q.1 q.2-D q.1 (R 0))) (p₀,z):=
      (hs.comp_of_eq continuous_fst.continuousAt rfl).mul
        ((hF (p₀,z) ⟨hp₀,hz⟩).continuousAt.sub (hA.comp_of_eq continuous_fst.continuousAt rfl))
    apply hc.congr
    have ht : Tendsto Prod.fst (𝓝 (p₀,z)) (𝓝 p₀) := continuous_fst.continuousAt
    filter_upwards[ht.eventually hNon, ht.eventually_mem (hP.mem_nhds hp₀)] with q hqn hqp
    rw[hG _ hqn,hD _ hqp]
  have hFi:∀z∈frontier Oi,t z=l:=fun z hz=>actual_mated_closed_cap_frontier_height hd a R hz
  have hFr:∀z∈frontier Or,t z=r:=fun z hz=>actual_mated_frontier_height hd a R hz
  have hInner:=actual_capture_from_frontier_family hP hp₀ hIb hWo (hWs.filledHull_subset hWo) G
    (fun z hz=>hCont z (hOff hcl (hlr.trans hrh) (hFi z hz)))
    (fun z hz=>by
      rw[hG0]
      exact hInner0 ⟨z,(hFi z hz).le,rfl⟩)
  have hFrK:IsCompact (frontier Or):=isCompact_of_isClosed_isBounded isClosed_frontier
    (hRb.closure.subset frontier_subset_closure)
  have hBaseOuter:∀z∈frontier Or,G p₀ z∉closure W:=by
    intro z hz hzW
    rw[hG0] at hzW
    obtain ⟨v,hv,heq⟩:=hOuter0 hzW
    have he':v=z:=N.injective heq
    subst v
    exact (lt_irrefl r) ((hFr z hz) ▸ hv)
  have hOuterTrace:∀ᶠ p in 𝓝 p₀,∀z∈frontier Or,G p z∉closure W:=by
    apply hFrK.eventually_forall_of_forall_eventually
    intro z hz
    exact (hCont z (hOff (hcl.trans hlr) hrh (hFr z hz))).tendsto.eventually_mem
      (isClosed_closure.isOpen_compl.mem_nhds (hBaseOuter z hz))
  filter_upwards[hInner,hOuterTrace,hNon] with p hip hop hn
  let H:=R.trans (G p)
  have hH(z:ℂ):H z=s p*(D p (R z)-D p (R 0)):=hG p hn _
  have hH0:H 0=0:=by rw[hH,sub_self,mul_zero]
  have hGo:G p (R 0)=0:=hH0
  have hOuterDis:Disjoint (closure W) (frontier ((G p) '' Or)):=by
    rw[←(G p).image_frontier]
    refine disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨w,hw,rfl⟩:=hz'
    exact hop w hw hz
  have hHit:(closure W∩(G p) '' Or).Nonempty:=
    ⟨0,subset_closure hW0,⟨R 0,hR0,hGo⟩⟩
  have hOut:closure W⊆(G p) '' Or:=hConn.subset_of_disjoint_frontier hOuterDis hHit
  refine ⟨H,hH,hH0,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hzI:R z∈Oi:=by
      change t (R z)≤l
      simpa only[t,matedGreen,R.symm_apply_apply] using! hz
    exact hip ⟨R z,subset_closure hzI,rfl⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩:=hOut hz
    refine ⟨R.symm x,?_,?_⟩
    · exact hx
    · change G p (R (R.symm x))=G p x
      rw[R.apply_symm_apply]
end GeneralMultibrot.ActualPrimitiveMatedPrescribedSandwich
