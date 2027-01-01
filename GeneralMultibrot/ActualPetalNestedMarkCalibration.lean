/- Simultaneously choose the true inside-to-global lift on a
common small petal ring. The local anchor fixes its integer shift;
the low boundary limits are derived from the two marked end
transports, not postulated as uniform over independent lifts. -/
module
public import GeneralMultibrot.ActualPetalBasedLineUniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_petal_nested_mark_calibration {W₀ W K:Set ℂ}
    (A₀:RingCoordinates W₀ K)(A:RingCoordinates W K)(hSub:W₀\K⊆W\K)
    {p P:ℂ→ℂ}{h:ℝ}(R:EndTransport A.P P id A.h h)
    (L:ActualLiftedEnd p P h)
    {a₀ a:ℂ}(ha₀:a₀∈S A₀.h)(ha:a∈S A.h)
    (hA:A₀.P a₀=A.P a)(hPin:L.T' (R.T a)=0):
    ∃U:ℂ→ℂ,ContinuousOn U (S A₀.h)∧MapsTo U (S A₀.h) (S h)∧
      (∀z∈S A₀.h,P (U z)=A₀.P z)∧L.T' (U a₀)=0∧
      ∃x:ℝ,Tendsto U (𝓝[S A₀.h] (0:ℂ)) (𝓝 (x:ℂ)):=by
  obtain ⟨T⟩:=actual_inner_end_transport_from_local_injectivity A₀.chart A.chart
    differentiableOn_id (fun z hz=>hSub hz) (fun O hO=>A₀.chart.af.low O hO)
    ⟨A₀.h/2,half_pos A₀.chart.af.h_pos,fun x hx y hy H=>H⟩
  have hEq:A.P (T.T a₀)=A.P a:=(T.c a₀ ha₀).trans hA
  obtain ⟨n,hn⟩:=A.fibers _ (T.m ha₀) _ ha hEq
  let V:ℂ→ℂ:=fun z=>T.T z+n
  have hVm:MapsTo V (S A₀.h) (S A.h):=fun z hz=>CanonicalIdeal.add_mem (T.m hz) n
  let U:ℂ→ℂ:=R.T∘V
  have hVc:ContinuousOn V (S A₀.h):=T.d.continuousOn.add continuousOn_const
  have hUc:ContinuousOn U (S A₀.h):=R.d.continuousOn.comp hVc hVm
  have hUm:MapsTo U (S A₀.h) (S h):=R.m.comp hVm
  have hUV:∀z∈S A₀.h,P (U z)=A₀.P z:=by
    intro z hz
    change P (R.T (V z))=A₀.P z
    rw[R.c _ (hVm hz),id_eq,show V z=T.T z+n from rfl,A.chart.af.per (T.m hz) n,T.c _ hz] <;> rfl
  have hPin':L.T' (U a₀)=0:=by change L.T' (R.T (T.T a₀+n))=0;rw[←hn,hPin]
  let x:ℝ:=T.k 0+n
  have hVlow:Tendsto V (𝓝[S A₀.h] (0:ℂ)) (𝓝 (x:ℂ)):=by
    simpa [V,x] using (T.low 0).add_const (n:ℂ)
  have hVwithin:Tendsto V (𝓝[S A₀.h] (0:ℂ)) (𝓝[S A.h] (x:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨hVlow,mem_of_superset self_mem_nhdsWithin (fun z hz=>hVm hz)⟩
  exact ⟨U,hUc,hUm,hUV,hPin',R.k x,(R.low x).comp hVwithin⟩

theorem actual_petal_two_lower_limits {k:ℝ}(hk:0<k){U V:ℂ→ℂ}{x y:ℝ}
    (hU:Tendsto U (𝓝[S k] (0:ℂ)) (𝓝 (x:ℂ)))
    (hV:Tendsto V (𝓝[S k] (0:ℂ)) (𝓝 (y:ℂ))):
    ∀ε>0,∃z∈S k,(U z).im<ε∧(V z).im<ε:=by
  have hz:0∈closure (S k):=Metric.mem_closure_iff.2 (by
    intro ε hε
    let t:=min (ε/2) (k/2)
    have ht:0<t:=lt_min (half_pos hε) (half_pos hk)
    let z:ℂ:=(t:ℂ)*I
    refine ⟨z,⟨by simpa[z,mul_im] using ht,by
      change ((t:ℂ)*I).im<k
      rw [show ((t:ℂ)*I).im=t by simp[mul_im]]
      exact (min_le_right _ _).trans_lt (half_lt_self hk)⟩,?_⟩
    have htε:t<ε:=(min_le_left (ε/2) (k/2)).trans_lt (half_lt_self hε)
    simpa [z,dist_eq_norm,norm_mul,Real.norm_eq_abs,abs_of_pos ht] using htε)
  haveI:NeBot (𝓝[S k] (0:ℂ)):=mem_closure_iff_nhdsWithin_neBot.1 hz
  intro ε hε
  have hUt:Tendsto (fun z=>(U z).im) (𝓝[S k] (0:ℂ)) (𝓝 0):=by simpa [Function.comp_def] using (continuous_im.tendsto (x:ℂ)).comp hU
  have hVt:Tendsto (fun z=>(V z).im) (𝓝[S k] (0:ℂ)) (𝓝 0):=by simpa [Function.comp_def] using (continuous_im.tendsto (y:ℂ)).comp hV
  have hE:∀ᶠ z in 𝓝[S k] (0:ℂ),z∈S k∧(U z).im<ε∧(V z).im<ε:=by
    filter_upwards [self_mem_nhdsWithin,hUt.eventually (gt_mem_nhds hε),hVt.eventually (gt_mem_nhds hε)] with z hZ hU' hV'
    exact ⟨hZ,hU',hV'⟩
  exact hE.exists

end GeneralMultibrot.ActualNormalizedFilledEnd
