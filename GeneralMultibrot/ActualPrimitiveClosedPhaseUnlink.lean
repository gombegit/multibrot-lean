/- Alternating strict circular order survives approximation by the
same actual eventually-periodic ray families. Compact closure need
not carry a continuous landing map. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalRayContinuumUnlink
public import GeneralMultibrot.ActualPrimitiveClosedPhaseCycleExact
public import GeneralMultibrot.ActualAKLSRelativeCircleOrder
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSRelativeCircleOrder
open GeneralMultibrot.ActualPrimitivePhysicalRayContinuumUnlink GeneralMultibrot.ActualPrimitivePhaseAngledCycle
namespace GeneralMultibrot.ActualPrimitiveClosedPhaseUnlink
set_option maxHeartbeats 2000000

theorem actual_angle_approx_of_closed {A:Set ℂ}
    (hA:A⊆{z:ℂ|‖z‖=1}){a ε:ℝ}(ha:phaseAngle a∈closure A)
    (hε:0<ε)(hε':ε<1/2):
    ∃t∈Ioo (a-ε) (a+ε),phaseAngle t∈A:=by
  let F:=phaseAngle ''Icc (a+ε) (a+1-ε)
  have hC:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hF:IsClosed F:=(isCompact_Icc.image hC).isClosed
  have hNo:phaseAngle a∉F:=by
    rintro ⟨t,ht,e⟩
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 e
    have hk0:0<(k:ℝ):=by linarith[ht.1]
    have hk1:(k:ℝ)<1:=by linarith[ht.2]
    have h₀:0<k:=by exact_mod_cast hk0
    have h₁:k<1:=by exact_mod_cast hk1
    omega
  obtain ⟨z,hz,hzA⟩:=mem_closure_iff_nhds.1 ha Fᶜ (hF.isOpen_compl.mem_nhds hNo)
  obtain ⟨t,ht,e⟩:=actual_angle_in_one_turn (hA hzA) (a-ε)
  have hT0:a-ε<t:=by
    apply lt_of_le_of_ne ht.1
    intro he
    have ht':t+1∈Icc (a+ε) (a+1-ε):=by constructor <;> linarith
    exact hz ⟨t+1,ht',by simpa only[Int.cast_one] using (phaseAngle_add_int t (1:ℤ)).trans e⟩
  have hT1:t<a+ε:=by
    by_contra! he
    exact hz ⟨t,⟨he,by linarith[ht.2]⟩,e⟩
  exact ⟨t,⟨hT0,hT1⟩,e.symm ▸ hzA⟩

theorem actual_closed_physical_angle_continua_unlink {d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈multibrotSet d){K L:Set ℂ}
    (hK:IsPreconnected K)(hL:IsPreconnected L)(hLC:IsCompact L)
    (hKG:K⊆filledJuliaSet d c)(hLG:L⊆filledJuliaSet d c)(hDis:Disjoint K L)
    {a b u v:ℝ}(hab:a<b)(hbu:b<u)(huv:u<v)(hv1:v<a+1)
    (ha:phaseAngle a∈closure (actualEventualAnglesAt (c:=c) hd K))
    (hb:phaseAngle b∈closure (actualEventualAnglesAt (c:=c) hd L))
    (hu:phaseAngle u∈closure (actualEventualAnglesAt (c:=c) hd K))
    (hv:phaseAngle v∈closure (actualEventualAnglesAt (c:=c) hd L)):False:=by
  let ε:=min (min (b-a) (u-b)) (min (v-u) (a+1-v))/4
  have hε:0<ε:=by
    dsimp[ε]
    exact div_pos (lt_min (lt_min (sub_pos.mpr hab) (sub_pos.mpr hbu))
      (lt_min (sub_pos.mpr huv) (sub_pos.mpr hv1))) (by norm_num)
  have hBounds:4*ε≤b-a∧4*ε≤u-b∧4*ε≤v-u∧4*ε≤a+1-v:=by
    have h:=min_le_left (min (b-a) (u-b)) (min (v-u) (a+1-v))
    have h':=min_le_right (min (b-a) (u-b)) (min (v-u) (a+1-v))
    dsimp[ε]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith[min_le_left (b-a) (u-b),
      min_le_right (b-a) (u-b),min_le_left (v-u) (a+1-v),min_le_right (v-u) (a+1-v)]
  have hε':ε<1/2:=by linarith[hBounds.1,hab,hbu,huv,hv1]
  obtain ⟨a',ha',haL⟩:=actual_angle_approx_of_closed
    (A := actualEventualAnglesAt (c:=c) hd K) (fun _ h=>h.1) ha hε hε'
  obtain ⟨b',hb',hbL⟩:=actual_angle_approx_of_closed
    (A := actualEventualAnglesAt (c:=c) hd L) (fun _ h=>h.1) hb hε hε'
  obtain ⟨u',hu',huL⟩:=actual_angle_approx_of_closed
    (A := actualEventualAnglesAt (c:=c) hd K) (fun _ h=>h.1) hu hε hε'
  obtain ⟨v',hv',hvL⟩:=actual_angle_approx_of_closed
    (A := actualEventualAnglesAt (c:=c) hd L) (fun _ h=>h.1) hv hε hε'
  obtain ⟨x₀,hx₀,hxL₀⟩:=haL.2.2
  obtain ⟨y₀,hy₀,hyL₀⟩:=hbL.2.2
  obtain ⟨x₁,hx₁,hxL₁⟩:=huL.2.2
  obtain ⟨y₁,hy₁,hyL₁⟩:=hvL.2.2
  exact actual_physical_disjoint_continua_ray_unlink hd hc hK hL hLC hKG hLG hDis
    hx₀ hx₁ hy₀ hy₁
    (show a'<b' by linarith[ha'.2,hb'.1,hBounds.1])
    (show b'<u' by linarith[hb'.2,hu'.1,hBounds.2.1])
    (show u'<v' by linarith[hu'.2,hv'.1,hBounds.2.2.1])
    (show v'<a'+1 by linarith[hv'.2,ha'.1,hBounds.2.2.2])
    hxL₀ hyL₀ hxL₁ hyL₁

end GeneralMultibrot.ActualPrimitiveClosedPhaseUnlink
