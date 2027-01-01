/- Full genuine physical-to-model periodic ray transfer, retaining
the non-tangential logarithmic cone of the actual transported ray.
The local m successive conjugacy domains are checked on the same
physical tail, as in the original hybrid_periodic_ray_transfer. -/
module
public import GeneralMultibrot.ActualLittleReturnStraightening
public import GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
public import GeneralMultibrot.ActualB13InvariantLogCone
public import GeneralMultibrot.ActualB13ExteriorLogConeHomotopy

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleReturnStraightening
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
noncomputable section
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_hybrid_periodic_log_cone {d n m:ℕ} (hd:2≤d) (hn:0<n) (hm:0<m)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImage:J '' littleFill L=filledJuliaSet d a)
    {b u:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1) (huFix:u^(d^(n*m))=u)
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)) :
    ∃v:ℂ,∃W:ℝ→ℂ,∃s C:ℝ,‖v‖=1∧v^(d^m)=v∧0<s∧0≤C∧
      ContinuousOn W (Ioo 0 s)∧Tendsto W (𝓝[>]0) (𝓝 0)∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (J b))∧
      ∀t∈Ioo 0 s,J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t)=
        globalChi d hd a (Complex.exp (W t)*v)∧0<(W t).re∧‖W t‖≤C*(W t).re := by
  let f:=criticalIter d c
  let F:=f^[n]
  let g:=criticalIter d a
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let γ:=J ∘ R
  let D:ℝ:=(d:ℝ)^(n*m)
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hbV:b∈L.V := hUV (hVU (hKV hb))
  have hKs:littleFill L⊆filledJuliaSet d c := by
    intro w hw
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,w,hw,rfl⟩)
  have hBk:∀i:ℕ,F^[i] b∈littleFill L := by
    intro i j
    rw [←Function.iterate_add_apply]
    exact hb _
  have hRC:ContinuousOn R (Ioi 0) := continuousOn_ray hd (globalChart d hd) hc hu
  have hFC:Continuous F := return_continuous d c n
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),∀ i∈Finset.range m,F^[i] (R t)∈V0 := by
    apply (eventually_all_finset _).2
    intro i hi
    have hLim := ((hFC.iterate i).continuousAt.tendsto (x:=b)).comp hRay
    exact hLim.eventually (hVo.mem_nhds (hKV (hBk i)))
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  have hSmall:∀t∈Ioo (0:ℝ) δ,∀i<m,F^[i] (R t)∈V0 :=
    fun t ht i hi=>hδ' ht i (Finset.mem_range.mpr hi)
  have hRT:∀t∈Ioo (0:ℝ) δ,R t∈V0 := by
    intro t ht
    simpa using hSmall t ht 0 hm
  have hγ:ContinuousOn γ (Ioo 0 δ) := hJc.comp (hRC.mono Ioo_subset_Ioi_self)
    (fun t ht=>hUV (hVU (hRT t ht)))
  have hOut:∀t∈Ioo 0 δ,γ t∉filledJuliaSet d a := by
    intro t ht hK
    rw [←hImage] at hK
    obtain ⟨z,hz,he⟩ := hK
    have heq:=hJi (hUV (littleFill_subset_U L hz)) (hUV (hVU (hRT t ht))) he
    have hRin:R t∈filledJuliaSet d c:=heq ▸ hKs hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 hRin
  have hD:1<D := by dsimp [D]; exact one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (Nat.mul_ne_zero hn.ne' hm.ne')
  have hDp:0<D := zero_lt_one.trans hD
  have hMaps:∀t∈Ioo 0 (δ/D),g^[m] (γ t)=γ (D*t) := by
    intro t ht
    have hdt:D*t<δ := by rw [mul_comm]; exact (lt_div_iff₀ hDp).mp ht.2
    have htt:t<δ := lt_trans (by nlinarith [mul_pos ht.1 (sub_pos.mpr hD)]) hdt
    have ht0 : t∈Ioo (0:ℝ) δ := ⟨ht.1,htt⟩
    have hConjIter:∀i≤m,g^[i] (J (R t))=J (F^[i] (R t)) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
        exact (hConj _ (hSmall t ht0 i (by omega))).symm
    have hFmap:F^[m] (R t)=R (D*t) := by
      dsimp [F,f]
      rw [←Function.iterate_mul]
      have hh:=map_iterate_ray hd (globalChart d hd) hc hu ht.1 (n*m)
      rw [huFix] at hh
      exact hh
    change g^[m] (J (R t))=J (R (D*t))
    rw [hConjIter m le_rfl,hFmap]
  have hRV:Tendsto R (𝓝[>] 0) (𝓝[L.V] b) := tendsto_nhdsWithin_iff.2
    ⟨hRay,hEv.mono fun _ ht=>hUV (hVU (by simpa using ht 0 (Finset.mem_range.mpr hm)))⟩
  have hJlim:Tendsto J (𝓝[L.V] b) (𝓝 (J b)) := hJc b hbV
  have hLim:Tendsto γ (𝓝[>] 0) (𝓝 (J b)) := hJlim.comp hRV
  let Φ:=fun t=>globalPhi d hd a (γ t)
  let C₀:=globalChart d hd
  have hDom(t:ℝ)(ht:t∈Ioo 0 δ):(a,γ t)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a (γ t)
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hΦ:ContinuousOn Φ (Ioo 0 δ):=C₀.phi_cont.comp (continuousOn_const.prodMk hγ) hDom
  have hNorm(t:ℝ)(ht:t∈Ioo 0 δ):1<‖Φ t‖:=by
    change 1<‖globalPhi d hd a (γ t)‖
    rw[C₀.phi_norm _ (hDom t ht),Real.one_lt_exp_iff]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hΦstep(t:ℝ)(ht:t∈Ioo 0 (δ/D)):Φ (D*t)=Φ t^(d^m):=by
    have hDt:D*t<δ:=by rw[mul_comm];exact (lt_div_iff₀ hDp).1 ht.2
    have ht':t∈Ioo 0 δ:=⟨ht.1,(lt_of_lt_of_le ht.2 (div_le_self hδ.le hD.le))⟩
    have h:=globalPhi_iterate d hd (hDom t ht') m
    change globalPhi d hd a (g^[m] (γ t))=Φ t^(d^m) at h
    rwa[hMaps t ht] at h
  have hPow:2≤d^m:=by
    have h:=one_lt_pow₀ (show 1<d by omega) hm.ne'
    omega
  obtain ⟨v,W,s,C,hv,hPer,hs,hsδ,hC,hW,hWlim,hPhiLim,hCone⟩:=
    actual_invariant_exterior_log_cone hPow hD hδ hΦ hNorm hΦstep
  obtain ⟨w,hw,hwPer,hwLim,hwLand⟩:=invariant_exterior_access_periodic_ray_and_limit hd hm ha hδ hD hγ hOut hMaps hLim
  have he:v=w:=tendsto_nhds_unique hPhiLim hwLim
  refine ⟨v,W,s,C,hv,hPer,hs,hC,hW,hWlim,he.symm ▸ hwLand,?_⟩
  intro t ht
  have ht':t∈Ioo 0 δ:=⟨ht.1,ht.2.trans hsδ⟩
  have hE:(globalChi d hd a) (Φ t)=γ t:=C₀.chi_phi _ (hDom t ht')
  rw[(hCone t ht).1] at hE
  exact ⟨hE.symm,(hCone t ht).2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
