/- A uniform strict contraction for the actual normalized degree-d
filled source over the whole marked target middle. All selected
components are real connected inverse collars; a distinct root
over a genuinely unramified child's target is omitted. No arbitrary
output core or assumed short path is used. -/
module
public import GeneralMultibrot.ActualFilledComponentGapCore
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualUniformCoreRadiusChoice
public import GeneralMultibrot.UnboundedMarkedMultiplierCover
public import GeneralMultibrot.PowerCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_filled_power_middle_contraction {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {r τ:ℝ}(hr:0<r)(hr1:r<1)(hτ:0<τ):
    ∃k:ℝ,0<k∧k<1∧∀(Y T C:Fin q→Set ℂ)(b:Fin q→ℂ)
      (hYc:∀i,IsPreconnected (Y i))(hYn:∀i,(Y i).Nontrivial)(hb:∀i,b i∈Y i)
      (hYD:∀i,Y i⊆ball (0:ℂ) 1)
      (hTC:∀i,T i⊆C i)(hCc:∀i,IsCompact (C i))(hCf:∀i,IsPreconnected (C i)ᶜ)
      (hCd:∀i j,i≠j→Disjoint (C i) (C j))(hCr:∀i,C i⊆closedBall (0:ℂ) r)
      (hTarget:∀i,∀z∈T i,ball z τ⊆C i)
      (next:Fin q→Fin q)(hNext:Injective next)
      (hMap:∀i,MapsTo (fun z:ℂ=>z^d) (Y i) (T (next i)))
      (j:Fin q){V:Set ℂ}(hVo:IsOpen V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
      (hV0:(0:ℂ)∉V)(hCV:C (next j)⊆V),
      let g:ℂ→ℂ:=fun z=>z^d
      let S:=ball (0:ℂ) 1\⋃i,T i
      let D:=ball (0:ℂ) 1\⋃i,Y i
      let U:=g⁻¹'S
      ∀(hS:IsOpen S)(hD:IsOpen D)(hU:IsOpen U)(hCov:UnboundedCuspTheory.Cov g U S)
        {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f D)(hfm:MapsTo f D S)
        {x:ℂ}(hx:x∈U)(hxR:‖g x‖≤r)(hxC:∀i,g x∉C i)
        {P:ℂ→ℂ}(hP:Univ D P)(hP0:P 0=x),
        lam S (f x)*‖deriv f x‖≤k*‖deriv g x‖*lam S (g x):=by
  obtain ⟨t₀,t,t₁,ht₀,ht₀t,htt₁,ht₁1,hrpow⟩:=actual_uniform_chart_radii (d:=d) hr1
  let M:ℝ:=(d:ℝ)*2^d
  have hM:0<M:=by dsimp[M];positivity [show 0<d by omega]
  let μ:=min ((1-t)/2) (τ/M)
  have ht:0<t:=ht₀.trans ht₀t
  have ht1:t<1:=htt₁.trans ht₁1
  have hμ:0<μ:=lt_min (half_pos (sub_pos.2 ht1)) (div_pos hτ hM)
  obtain ⟨k,hk0,hk1,HC⟩:=actual_filled_cover_core_contraction (R:=2) (by norm_num) hμ
  refine ⟨k,hk0,hk1,?_⟩
  intro Y T C b hYc hYn hb hYD hTC hCc hCf hCd hCr hTarget next hNext hMap j V hVo hVb hVf hV0 hCV
    g S D U hS hD hU hCov f hfd hfm x hx hxR hxC P hP hP0
  have hLip:∀u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,dist (g u) (g v)≤M*dist u v:=by
    intro u hu v hv
    rw [dist_eq_norm,dist_eq_norm]
    exact GeneralMultibrot.UnboundedMarkedMultiplierCover.norm_pow_sub_pow_le_two
      ((mem_ball_zero_iff.1 hu).le.trans (by norm_num))
      ((mem_ball_zero_iff.1 hv).le.trans (by norm_num)) d
  have hRoot:∀z:ℂ,‖g z‖≤r→z∈ball (0:ℂ) t:=by
    intro z hz
    apply mem_ball_zero_iff.2
    by_contra! H
    have hh:t₀^d≤‖z‖^d:=pow_le_pow_left₀ ht₀.le (ht₀t.le.trans H) d
    have he:‖g z‖=‖z‖^d:=by dsimp[g];rw [norm_pow]
    rw [he] at hz
    exact (not_le_of_gt hrpow) (hh.trans hz)
  let N:Fin q→Set ℂ:=fun i=>connectedComponentIn (g⁻¹'C (next i)) (b i)
  have hPoly:criticalIter d 0=g:=by funext z; simp [criticalIter,g]
  have hBase:∀i,g (b i)∈C (next i):=fun i=>hTC _ (hMap i (hb i))
  have hNC(i:Fin q):IsCompact (N i)∧IsConnected (N i)∧IsPreconnected (N i)ᶜ:=by
    have H:=actual_inverse_component_compact_full (d:=d) (t:=1) hd 0 (hCc (next i)) (hCf (next i))
      (x:=b i) (by simpa only [iterate_one,hPoly] using hBase i)
    simpa only [iterate_one,hPoly,N] using H
  have hNmaps(i:Fin q):MapsTo g (N i) (C (next i)):=connectedComponentIn_subset (g⁻¹'C (next i)) (b i)
  have hNt:∀i,N i⊆ball (0:ℂ) t:=fun i z hz=>
    hRoot z (mem_closedBall_zero_iff.1 (hCr _ (hNmaps i hz)))
  have hNd:∀i l,i≠l→Disjoint (N i) (N l):=by
    intro i l hi
    exact disjoint_left.2 (fun z hz hz'=>disjoint_left.1 (hCd _ _ (fun H=>hi (hNext H)))
      (hNmaps i hz) (hNmaps l hz'))
  have hY'N:∀i,Y i⊆N i:=fun i=>(hYc i).subset_connectedComponentIn (hb i)
    ((hMap i).mono_right (hTC (next i)))
  let Core:=ball (0:ℂ) t\⋃i,N i
  obtain ⟨hCore,hμ0,hThick,hBound⟩:=actual_filled_component_gap_core hq hYc hb hYn hYD
    (fun i=>(hMap i).mono_right (hTC (next i))) (fun i=>rfl)
    (fun i=>(hNC i).1) (fun i=>(hNC i).2.1.isPreconnected) (fun i=>(hNC i).2.2)
    hNd hM hτ ht ht1 hNt hLip (fun i p hp=>hTarget _ _ (hMap i hp))
  have hxCore:x∈Core:=⟨hRoot x hxR,fun H=>by
    obtain ⟨i,hi⟩:=mem_iUnion.1 H
    exact hxC _ (hNmaps i hi)⟩
  let W:=connectedComponentIn (g⁻¹'V) (b j)
  have hjN:b j∈N j:=mem_connectedComponentIn (show b j∈g⁻¹'C (next j) from hBase j)
  have hNW:N j⊆W:=(hNC j).2.1.isPreconnected.subset_connectedComponentIn hjN
    ((show N j⊆g⁻¹'C (next j) from connectedComponentIn_subset _ _).trans (preimage_mono hCV))
  have hInj:InjOn g W:=by
    have hBase':(criticalIter d 0)^[1] (b j)∈V:=by simpa only [iterate_one,hPoly] using hCV (hBase j)
    have H:=actual_full_noncritical_iterate_inj hd 0 hVo hVb hVf hBase' (fun z hz i hi=>by
      have hi':i=0:=by omega
      subst i
      simp only [iterate_zero,id_eq]
      intro he
      have hv:z∈((criticalIter d 0)^[1])⁻¹'V:=connectedComponentIn_subset _ _ hz
      change ((criticalIter d 0)^[1]) z∈V at hv
      rw [he] at hv
      exact hV0 (by simpa [criticalIter,zero_pow (show d≠0 by omega)] using hv))
    simpa only [iterate_one,hPoly,W] using H
  let y:=g (b j)
  have hyT:y∈T (next j):=hMap j (hb j)
  have hyV:y∈V:=hCV (hTC _ hyT)
  have hy0:y≠0:=fun H=>hV0 (H ▸ hyV)
  let Fib:={z:ℂ//z^d=y}
  have hFib:Nat.card Fib=d:=powerFiber_natCard d (by omega) y hy0
  letI:Finite Fib:=Nat.finite_of_card_ne_zero (by rw [hFib];omega)
  letI:Fintype Fib:=Fintype.ofFinite _
  have hfib2:1<Fintype.card Fib:=by rw [←Nat.card_eq_fintype_card,hFib];omega
  have hFibN:Nontrivial Fib:=Fintype.one_lt_card_iff_nontrivial.1 hfib2
  obtain ⟨u,v,huv⟩:=hFibN.exists_pair_ne
  have hExtra:∃z:ℂ,g z=y∧z∉N j:=by
    by_cases H:u.val∈N j
    · refine ⟨v,v.2,?_⟩
      intro Hv
      exact huv (Subtype.ext (hInj (hNW H) (hNW Hv) (u.2.trans v.2.symm)))
    · exact ⟨u,u.2,H⟩
  obtain ⟨z,hz,hzOff⟩:=hExtra
  have hzCore:z∈Core:=by
    refine ⟨hRoot z (by rw [hz];exact mem_closedBall_zero_iff.1 (hCr _ (hTC _ hyT))),?_⟩
    intro H
    obtain ⟨i,hi⟩:=mem_iUnion.1 H
    by_cases he:i=j
    · exact hzOff (he ▸ hi)
    · have hTi:g z∈C (next i):=hNmaps i hi
      have hTj:g z∈C (next j):=hz.symm ▸ (hTC _ hyT)
      exact disjoint_left.1 (hCd (next i) (next j) (fun H=>he (hNext H))) hTi hTj
  have hzU:z∉U:=fun H=>H.2 (hz.symm ▸ mem_iUnion.2 ⟨next j,hyT⟩)
  have hUD:U⊆D:=by
    intro w hw
    refine ⟨?_,?_⟩
    · apply mem_ball_zero_iff.2
      by_contra! H
      have HH:=one_le_pow₀ H (n:=d)
      have Hw:‖g w‖<1:=mem_ball_zero_iff.1 hw.1
      dsimp[g] at Hw
      rw [norm_pow] at Hw
      exact (not_lt_of_ge HH) Hw
    · intro H
      obtain ⟨i,hi⟩:=mem_iUnion.1 H
      exact hw.2 (mem_iUnion.2 ⟨next i,hMap i hi⟩)
  have hCB:Core⊆closedBall x (2*1):=fun w hw=>mem_closedBall.2 (by simpa using hBound w hw x hxCore)
  exact HC hU hD hS hUD hCov (fun _ hw=>hw) hfd hfm hCore hxCore hzCore hx hzU hx hP hP0 1 one_pos
    hCB (fun w hw=>by simpa using hThick w hw)

end GeneralMultibrot.ActualNormalizedFilledEnd
