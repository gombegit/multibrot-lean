/-
Transfer of arbitrary periodic physical rays through an actual little
return hybrid conjugacy. Unlike the single beta anchor, all intermediate
return tails must be checked to remain in the conjugacy neighborhood.
-/
module
public import GeneralMultibrot.ActualHybridMarkedAccess
public import GeneralMultibrot.ActualInvariantPeriodicPhaseLimit

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleReturnStraightening
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
noncomputable section
namespace GeneralMultibrot.ActualHybridPeriodicAccess
set_option maxHeartbeats 1800000

/-- On every true little filled set, an actual physical ray of phase
period dividing n*m determines an actual straightened model access of
phase period dividing m. The transfer is made through the true
neighborhood conjugacy, not an angle substitution. -/
theorem hybrid_periodic_ray_transfer {d n m:ℕ} (hd:2≤d) (hn:0<n) (hm:0<m)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImage:J '' littleFill L=filledJuliaSet d a)
    {b u:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1) (huFix:u^(d^(n*m))=u)
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)) :
    ∃ v:ℂ,‖v‖=1 ∧ v^(d^m)=v ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b)) := by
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
  exact invariant_exterior_access_periodic_ray_and_limit hd hm ha hδ hD hγ hOut hMaps hLim

/-- A genuinely constructed hybrid chart transfers simultaneously every
actual periodic ray of the return-multiple phase type. The chart depends
only on the existing true little return, not on m, b or the angle. -/
theorem actual_hybrid_periodic_ray_transfers {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U, ∀ i:ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) :
    ∃ a:ℂ, ∃ χ:littleFill L ≃ₜ filledJuliaSet d a, ∃ J:ℂ→ℂ,
      a∈multibrotSet d ∧ (χ ⟨0,h0⟩:ℂ)=0 ∧ ContinuousOn J L.V ∧ InjOn J L.V ∧
      (∀ b:littleFill L,(χ b:ℂ)=J b) ∧
      ∀ m:ℕ, 0<m → ∀ b:littleFill L, ∀ u:ℂ, ‖u‖=1 → u^(d^(n*m))=u →
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (b:ℂ))→
        ∃ v:ℂ,‖v‖=1 ∧ v^(d^m)=v ∧
          Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v) ∧
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (χ b:ℂ)) := by
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE⟩ :=
    actual_little_return_straightening hd hn L hU hVc hVb hVf hSkip h0
  have hImage:J '' littleFill L=filledJuliaSet d a := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hχ ⟨z,hz⟩) ▸ (χ ⟨z,hz⟩).2
    · intro hw
      let z:=χ.symm ⟨w,hw⟩
      refine ⟨z,z.2,?_⟩
      rw [←hχ z]
      exact congrArg Subtype.val (χ.apply_symm_apply ⟨w,hw⟩)
  refine ⟨a,χ,J,ha,hχ0,hJc,hJi,hχ,?_⟩
  intro m hm b u hu huf hRay
  rw [hχ b]
  exact hybrid_periodic_ray_transfer hd hn hm hc ha L hJc hJi hVo hKV hVU hConj hImage b.2 hu huf hRay

end GeneralMultibrot.ActualHybridPeriodicAccess
