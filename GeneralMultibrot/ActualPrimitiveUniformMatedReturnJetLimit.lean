/- The SAME chosen actual principal family yields a joint small-parameter /
moving-reference limit, including actual d jets. The filter is atTop × nhds
q₀; no pointwise-to-uniform inference without a compact or analytic theorem.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMatedContourFamily
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveUniformSmallPrincipal
namespace GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_joint_small_principal_dist
    {ι:Type*}{l:Filter ι}{β:ι→BeltramiCoeff}{D:ι→ℂ≃ₜℂ}
    (R:ℝ)(hPr:∀ᶠ i in l,IsPrincipalSolution (β i) (D i))
    (hSupp:∀ᶠ i in l,∀z,R<‖z‖→(β i).μ z=0)
    (hNorm:Tendsto (fun i=>(β i).normInf) l (𝓝 0)) :
    ∀ε>0,∀ᶠ i in l,∀z,dist (D i z) z<ε:=by
  intro ε hε
  obtain ⟨δ,hδ,hStab⟩:=actual_uniform_small_principal R hε
  filter_upwards[hPr,hSupp,hNorm.eventually_mem (Iio_mem_nhds hδ)] with i hp hs hn
  exact hStab _ _ hn.le hs hp

theorem actual_near_identity_apply_filter
    {ι:Type*}{l:Filter ι}{D:ι→ℂ≃ₜℂ}
    (hD:∀ε>0,∀ᶠ i in l,∀z,dist (D i z) z<ε)
    {z:ι→ℂ}{z₀:ℂ}(hz:Tendsto z l (𝓝 z₀)):
    Tendsto (fun i=>D i (z i)) l (𝓝 z₀)∧Tendsto (fun i=>(D i).symm (z i)) l (𝓝 z₀):=by
  have hLim(A:ι→ℂ→ℂ)(hA:∀ε>0,∀ᶠ i in l,∀w,dist (A i w) w<ε):
      Tendsto (fun i=>A i (z i)) l (𝓝 z₀):=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards[hA (ε/2) (half_pos hε),Metric.tendsto_nhds.1 hz (ε/2) (half_pos hε)] with i hi hzi
    exact (dist_triangle _ (z i) _).trans_lt (by linarith[hi (z i)])
  exact ⟨hLim (fun i=>⇑(D i)) hD,hLim (fun i=>⇑((D i).symm)) (fun ε he=>
    (hD ε he).mono fun i hi w=>by simpa[dist_comm] using hi ((D i).symm w))⟩

theorem actual_joint_mated_return_jet_limit
    {E:Type*}[NormedAddCommGroup E]{q₀:E}
    {d:ℕ}{a:ℕ→ℂ}{a₀:ℂ}(ha:Tendsto a atTop (𝓝 a₀))
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}
    (hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)
    (hHi:∀z,Joint (fun j=>⇑((H j).symm)) H₀.symm z)
    {D:(ℕ×E)→ℂ≃ₜℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    {W:Set ℂ}(hW:IsOpen W)
    (hHol:∀ᶠ i in atTop×ˢ𝓝 q₀,DifferentiableOn ℂ
      ((D i)∘conjugateIter d (a i.1) (H i.1)∘(D i).symm) W):
    ∀n:ℕ,TendstoLocallyUniformlyOn
      (fun i:ℕ×E=>iteratedDeriv n ((D i)∘conjugateIter d (a i.1) (H i.1)∘(D i).symm))
      (iteratedDeriv n (conjugateIter d a₀ H₀)) (atTop×ˢ𝓝 q₀) W:=by
  let l:Filter (ℕ×E):=atTop×ˢ𝓝 q₀
  let G(i:ℕ×E):ℂ→ℂ:=(D i)∘conjugateIter d (a i.1) (H i.1)∘(D i).symm
  let Q:=conjugateIter d a₀ H₀
  have hQ:Continuous Q:=by unfold Q conjugateIter criticalIter;fun_prop
  have hJoint(z:ℂ):Tendsto (fun u:(ℕ×E) × ℂ=>G u.1 u.2)
      (l×ˢ𝓝 z) (𝓝 (Q z)):=by
    let l':Filter ((ℕ×E) × ℂ):=l×ˢ𝓝 z
    have hN:Tendsto (fun u:(ℕ×E) × ℂ=>u.1.1) l' atTop:=tendsto_fst.comp tendsto_fst
    have hD':∀ε>0,∀ᶠ i in l',∀w,dist (D i.1 w) w<ε:=
      fun ε he=>tendsto_fst.eventually (hD ε he)
    have hInv: Tendsto (fun u:(ℕ×E) × ℂ=>(D u.1).symm u.2) l' (𝓝 z):=
      (actual_near_identity_apply_filter hD' tendsto_snd).2
    have hHinv:= (hHi z).at hN hInv
    have hIt:Tendsto (fun u:(ℕ×E) × ℂ=>criticalIter d (a u.1.1) ((H u.1.1).symm ((D u.1).symm u.2)))
        l' (𝓝 (criticalIter d a₀ (H₀.symm z))):=by
      have hC:Continuous (fun v:ℂ × ℂ=>criticalIter d v.1 v.2):=by unfold criticalIter;fun_prop
      exact hC.continuousAt.tendsto.comp ((ha.comp hN).prodMk_nhds hHinv)
    exact (actual_near_identity_apply_filter hD' ((hH _).at hN hIt)).1
  have hU:TendstoLocallyUniformlyOn G Q l W:=by
    rw[tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have h1:Tendsto (fun u:(ℕ×E) × ℂ=>Q u.2) (l×ˢ𝓝[W] z) (𝓝 (Q z)):=
      (hQ.continuousWithinAt.tendsto.comp tendsto_snd)
    have h2:Tendsto (fun u:(ℕ×E) × ℂ=>G u.1 u.2) (l×ˢ𝓝[W] z) (𝓝 (Q z)):=
      (hJoint z).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))
  intro n
  change TendstoLocallyUniformlyOn (fun i=>iteratedDeriv n (G i)) (iteratedDeriv n Q) l W
  have hAll:∀m:ℕ,∀ᶠ i in l,DifferentiableOn ℂ (iteratedDeriv m (G i)) W:=by
    intro m
    filter_upwards[hHol] with i hi
    have hAn:∀k:ℕ,AnalyticOnNhd ℂ (iteratedDeriv k (G i)) W:=by
      intro k
      induction k with
      |zero=>simpa using hi.analyticOnNhd hW
      |succ k ih=>simpa only [iteratedDeriv_succ] using ih.deriv
    exact (hAn m).differentiableOn
  induction n with
  |zero=>simpa using hU
  |succ n ih=>
    have hdif:=ih.deriv (hAll n) hW
    simpa [iteratedDeriv_succ,Function.comp_def] using hdif

end GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
