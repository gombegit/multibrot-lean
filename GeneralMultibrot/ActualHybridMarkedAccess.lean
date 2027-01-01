/-
Actual marked beta noncut for a genuine little return: the analytic
straightening is constructed from the physical return itself; the
physical ray is then sent through the true conjugacy. Its invariant
exterior access determines a fixed external phase of the straightened
polynomial, rather than presuming a beta marking.
-/
module
public import GeneralMultibrot.ActualLittleReturnStraightening
public import GeneralMultibrot.ActualCharacteristicHybridFill
public import GeneralMultibrot.ActualInvariantExteriorAccess
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualLittleReturnStraightening GeneralMultibrot.ActualInvariantExteriorAccess
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualBetaNoncut GeneralMultibrot.ActualCharacteristicExactFill
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualBackwardSectorChain
noncomputable section
namespace GeneralMultibrot.ActualHybridMarkedAccess
set_option maxHeartbeats 2200000

/-- An actual periodic external ray landing at the actual critical-value
phase of a little return transfers to a fixed phase of an actually
straightened unicritical polynomial. Neither the straightening nor the
noncut of the mark is an assumption. -/
theorem actual_marked_phase_noncut_of_actual_return {d n : ℕ} (hd:2≤d) (hn:0<n)
    {c q:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U, ∀ i:ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L)
    {A:ℝ} (hA:A∈landingAngles d hd c q) (hAP:(phaseAngle A)^(d^n)=phaseAngle A) :
    IsPreconnected ((criticalIter d c '' littleFill L) \ {q}) := by
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE⟩ :=
    actual_little_return_straightening hd hn L hU hVc hVb hVf hSkip h0
  let f:=criticalIter d c
  let b:=f^[n-1] q
  have hb: b∈littleFill L := by
    obtain ⟨w,hw,he⟩ := hq
    change f^[n-1] q ∈ littleFill L
    rw [←he,←Function.iterate_succ_apply,show (n-1).succ=n by omega]
    exact littleFill_return_invariant L hw
  have hKs:littleFill L⊆filledJuliaSet d c := by
    intro w hw
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,w,hw,rfl⟩)
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hbV:b∈L.V := hUV (hVU (hKV hb))
  let u := (phaseAngle A)^(d^(n-1))
  have hu:‖u‖=1 := by simp [u,norm_pow,norm_phaseAngle]
  have huFix:u^(d^n)=u := by
    dsimp [u]
    rw [←pow_mul,Nat.mul_comm (d^(n-1)) (d^n),pow_mul,hAP]
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  have hR:Tendsto R (𝓝[>] 0) (𝓝 b) := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) (n-1) hA
  have hRC:ContinuousOn R (Ioi 0) := continuousOn_ray hd (globalChart d hd) hc hu
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),R t∈V0 := hR.eventually (hVo.mem_nhds (hKV hb))
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  let D:ℝ := (d:ℝ)^n
  have hD:1<D := by
    dsimp [D]
    exact one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hDp:0<D := zero_lt_one.trans hD
  let γ := J ∘ R
  have hγ:ContinuousOn γ (Ioo 0 δ) := hJc.comp (hRC.mono Ioo_subset_Ioi_self)
    (fun t ht=>hUV (hVU (hδ' ht)))
  have hOut:∀t∈Ioo 0 δ,γ t∉filledJuliaSet d a := by
    intro t ht hK
    obtain ⟨z,hz⟩ := χ.surjective ⟨γ t,hK⟩
    have he : J z=J (R t) := (hχ z).symm.trans (congrArg Subtype.val hz)
    have hRT : R t∈V0:=hδ' ht
    have heq := hJi (hUV (littleFill_subset_U L z.2)) (hUV (hVU hRT)) he
    have hRin : R t∈filledJuliaSet d c := heq ▸ hKs z.2
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 hRin
  have hMap:∀t∈Ioo 0 (δ/D),criticalIter d a (γ t)=γ (D*t) := by
    intro t ht
    have hdt:D*t<δ := by rw [mul_comm]; exact (lt_div_iff₀ hDp).mp ht.2
    have htt:t<δ := lt_trans (by nlinarith [mul_pos ht.1 (sub_pos.mpr hD)]) hdt
    have hRt:R t∈V0:=hδ' ⟨ht.1,htt⟩
    have he : f^[n] (R t)=R (D*t) := by
      have hh:=map_iterate_ray hd (globalChart d hd) hc hu ht.1 n
      rw [huFix] at hh
      exact hh
    change criticalIter d a (J (R t))=J (R (D*t))
    rw [←he,hConj _ hRt]
  have hRV:Tendsto R (𝓝[>] 0) (𝓝[L.V] b) := tendsto_nhdsWithin_iff.2
    ⟨hR,hEv.mono fun _ ht=>hUV (hVU ht)⟩
  have hJlim:Tendsto J (𝓝[L.V] b) (𝓝 (J b)) := hJc b hbV
  have hLim:Tendsto γ (𝓝[>] 0) (𝓝 (J b)) := hJlim.comp hRV
  obtain ⟨v,hv,hvFix,hvLand⟩ := invariant_exterior_access_fixed_ray hd ha hδ hD hγ hOut hMap hLim
  obtain ⟨θ,hθ⟩ := exists_real_angle hv
  have hθLand:θ∈landingAngles d hd a (J b) := by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ)) (𝓝[>] 0) (𝓝 (J b))
    rwa [hθ]
  have hθFix:(phaseAngle θ)^d=phaseAngle θ := by rwa [hθ]
  have hNC := (actual_beta_noncut hd ha hθLand hθFix).isPreconnected
  exact actual_marked_phase_noncut_of_hybrid hd hn L hU hVc hVb hVf hSkip h0 hq χ
    (fun z hz=>by rw [hχ z,show (z:ℂ)=b from hz]) hNC

/-- The actual canonical raw characteristic return has exactly the old
little fill. No hybrid-conjugacy premise and no marked-noncut premise
remain. The supplied finite portrait and old actual return geometry are
physical inputs only. -/
theorem actual_characteristic_return_preserves_actual_fill {d n : ℕ}
    (hd : 2≤d) (hn : 0<n) {c q : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c q) (hB : B∈landingAngles d hd c q)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    (hAM : ∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix : orbitPoint d c q n=q) (hRep : 1<‖cycleMultiplier d c q n‖)
    (hcU : c∈connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),α∉Ioo A B)
    (hAvoid : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c q j))
        (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (Lold : LittleReturn d c n)
    (hOldU : Lold.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' Lold.V) 0)
    (hOldVc : IsPreconnected Lold.V) (hOldVb : Bornology.IsBounded Lold.V)
    (hOldVf : IsPreconnected Lold.Vᶜ)
    (hOldSkip : ∀ z∈Lold.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hOld0 : (0:ℂ)∈littleFill Lold)
    (hqK1 : q∈criticalIter d c '' littleFill Lold) :
    ∃ V : Set ℂ,∃ L : LittleReturn d c n,
      L.V=(criticalIter d c) ⁻¹' V ∧
      L.U=(criticalIter d c) ⁻¹' backwardSource d c n 0 V q ∧
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      Bornology.IsBounded L.V ∧ IsPreconnected L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0) ∧
      littleFill L=littleFill Lold :=
  actual_characteristic_return_preserves_little_fill hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU
    hEx hAvoid Lold hOldU hOldVc hOldVb hOldVf hOldSkip hOld0 hqK1
    (actual_marked_phase_noncut_of_actual_return hd hn hc Lold hOldU hOldVc hOldVb hOldVf hOldSkip hOld0 hqK1 hA hAP)

end GeneralMultibrot.ActualHybridMarkedAccess
