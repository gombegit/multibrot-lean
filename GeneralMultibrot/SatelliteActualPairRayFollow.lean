/- SPDX-License-Identifier: Apache-2.0
Full actual two-sided satellite-root ray/critical-basin boundary record
in degree d. The actual parent/child radial parameter path carries the
same genuinely periodic external ray; local analytic access through
the parabolic root proves membership in the parent boundary, which
then transports throughout the entire parent component. -/
module
public import GeneralMultibrot.SatelliteActualPairPathModels
public import GeneralMultibrot.SatelliteRayBoundaryMotion
public import GeneralMultibrot.ActualSatelliteRepellingFollow
public import GeneralMultibrot.SatelliteActualRootModel

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteActualPairPathModels GeneralMultibrot.SatelliteActualRootPathAssembly
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteMovingJointChart
open GeneralMultibrot.SatelliteRayBoundaryMotion GeneralMultibrot.ActualSatelliteRepellingFollow
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.SatelliteActualPairRayFollow
noncomputable section
open scoped Classical
set_option maxHeartbeats 3300000

lemma chartRadius_strict_closed {d : ℕ} (hd : 2≤d) {s : ℝ} (hs:s∈Icc (-1:ℝ) 1) (hs0:s≠0) :
    chartRadius d s<1 := by
  rcases lt_or_eq_of_le (abs_le.mpr hs) with h|h
  · exact (chartRadius_nonzero hd h hs0).1.2
  · simp [chartRadius_end hd h]

/-- Any nonrepelling periodic orbit at the actual satellite root is
already fixed by the true p*k return. -/
theorem root_cycles {d p k : ℕ} (hd : 2≤d) (hk : 0<k) {c b : ℂ}
    (hb : ExactPeriodicPoint d c b p) (hξ : IsPrimitiveRoot (cycleMultiplier d c b p) k) :
    ∀ y : ℂ,∀ l : ℕ,0<l→(criticalIter d c)^[l] y=y→
      1<‖deriv ((criticalIter d c)^[l]) y‖∨(criticalIter d c)^[p*k] y=y := by
  intro y l hl hy
  rw [deriv_iterate_eq_cycleMultiplier]
  by_cases h : 1<‖cycleMultiplier d c y l‖
  · exact Or.inl h
  · right
    have hB : ‖cycleMultiplier d c b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hξ.pow_eq_one (by omega)
    obtain ⟨j,hj⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic
      (show PeriodicPointOfPeriod d c y l from ⟨hl,hy⟩) hB.le (not_lt.mp h)
    rw [←hj]
    change (criticalIter d c)^[p*k] ((criticalIter d c)^[j] b)=(criticalIter d c)^[j] b
    rw [←Function.iterate_add_apply,Nat.add_comm (p*k) j,Function.iterate_add_apply,Function.iterate_mul]
    exact congrArg ((criticalIter d c)^[j]) ((show IsFixedPt ((criticalIter d c)^[p]) b from hb.periodic.2).iterate k)

/-- A local genuine open conformal access, continuously closed only in
the physical plane, necessarily lands on the actual Fatou boundary. -/
theorem physical_local_access_boundary {d : ℕ} {c x : ℂ} {Φ : ℂ→ℂ} {a : ℝ→ℂ}
    (A : Conf Φ (fatouComponent d c 0))
    (ha : ContinuousOn a (Icc (0:ℝ) 1))
    (hHp : ∀ t∈Ico (0:ℝ) 1,a t∈Hp)
    (hEnd : (a 1).im=0)
    (hPhys : ContinuousOn (fun t=>if t<1 then Φ (a t) else x) (Icc (0:ℝ) 1)) :
    x∈frontier (fatouComponent d c 0) := by
  let U:=fatouComponent d c 0
  have hE : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ), t∈Ico (0:ℝ) 1:=Ico_mem_nhdsLT zero_lt_one
  have haL : Tendsto a (𝓝[<] (1:ℝ)) (𝓝 (a 1)) := by
    have h := (ha 1 (by norm_num)).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h
  have hL : Tendsto (Φ∘a) (𝓝[<] (1:ℝ)) (𝓝 x) := by
    have h := (hPhys 1 (by norm_num)).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT zero_lt_one,if_neg (lt_irrefl _)] at h
    exact h.congr' (hE.mono fun t ht=>by simp [ht.2])
  have hIn : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),Φ (a t)∈U := hE.mono fun t ht=>A.mem (hHp t ht)
  have hCl : x∈closure U:=isClosed_closure.mem_of_tendsto hL (hIn.mono fun _ hz=>subset_closure hz)
  refine ⟨hCl,?_⟩
  rw [(fatouComponent_isOpen d c 0).interior_eq]
  intro hx
  have hL' : Tendsto (Φ∘a) (𝓝[<] (1:ℝ)) (𝓝[U] x):=tendsto_nhdsWithin_iff.mpr ⟨hL,hIn⟩
  have hInv := ((A.inv_diff x hx).continuousWithinAt.tendsto).comp hL'
  have he : a 1=Conf.inv Φ x:=tendsto_nhds_unique haL (hInv.congr' (hE.mono fun t ht=>A.inv_map (hHp t ht)))
  have hHm:=A.inv_mem hx
  rw [←he] at hHm
  change 0<(a 1).im at hHm
  rw [hEnd] at hHm
  exact (lt_irrefl _) hHm

/-- Root and both complete sides: genuine periodic external ray, actual
critical-basin boundary membership, actual anchored conformal charts,
and arbitrarily small local physical accesses through the root. -/
theorem actual_satellite_pair_follow {d p k m : ℕ} (hd : 2≤d) (hk : 2≤k) (hm : 0<m)
    {cp cc : ℂ} (hcp : cp∈attractingPeriodLocus d p)
    (hcc : cc∈attractingPeriodLocus d (p*k))
    (Ap : HyperbolicMultiplierChart d p cp) (Ac : HyperbolicMultiplierChart d (p*k) cc)
    {Fp Fc : ℂ→ℂ} (hFp : ContinuousOn Fp (closedBall 0 1)) (hFc : ContinuousOn Fc (closedBall 0 1))
    (hEp : EqOn Fp Ap.ψ (ball 0 1)) (hEc : EqOn Fc Ac.ψ (ball 0 1))
    {η b : ℂ} (hη : ‖η‖=1) (hAttach : Fp η=Fc 1)
    (hb : ExactPeriodicPoint d (Fc 1) b p)
    (hPrim : IsPrimitiveRoot (cycleMultiplier d (Fc 1) b p) k)
    (hξη : η^(d-1)=cycleMultiplier d (Fc 1) b p)
    (E : ExteriorData d) (hE : ∀c,E.chart c=parameterPhi d hd c)
    {u xc : ℂ} (hu : ‖u‖=1) (huP : u^(d^m)=u) (huN : u^(d^(p*k))≠u)
    (hCenterRay : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ac.center u) (𝓝[>] (0:ℝ)) (𝓝 xc))
    (hCenterBd : xc∈frontier (fatouComponent d Ac.center 0))
    (hCenterNot : (criticalIter d Ac.center)^[p*k] xc≠xc) :
    let c:=pairPath d Fp Fc η
    let ξ:=cycleMultiplier d (Fc 1) b p
    ∃ (Φ : ℝ→ℂ→ℂ) (x : ℝ→ℂ) (R : ℝ→ℝ→ℂ) (v₀ : ℂ),
      ContinuousOn c (Icc (-1:ℝ) 1) ∧
      ContinuousOn x (Icc (-1:ℝ) 1) ∧
      ContinuousOn (fun q:ℝ × ℝ=>R q.1 q.2) (Icc (-1:ℝ) 1×ˢuniv) ∧
      (∀ s∈Icc (-1:ℝ) 1,x s∈frontier (fatouComponent d (c s) 0) ∧
        (criticalIter d (c s))^[m] (x s)=x s ∧ (criticalIter d (c s))^[p*k] (x s)≠x s ∧
        1<‖cycleMultiplier d (c s) (x s) m‖ ∧
        Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) (c s) u) (𝓝[>] (0:ℝ)) (𝓝 (x s)) ∧
        R s 0=x s ∧ ∀ t>0,R s t=rayPt (fun q=>globalChi d hd q.1 q.2) (c s) u t) ∧
      (∀ s∈Ioo (-1:ℝ) 1,Conf (Φ s) (fatouComponent d (c s) 0) ∧ Φ s I=0 ∧
        ∀ z∈Hp,(criticalIter d (c s))^[p*k] (Φ s z)=Φ s (moving d k ξ s z)) ∧
      ContinuousOn (fun q:ℝ × ℂ=>Φ q.1 q.2) (Ioo (-1:ℝ) 1×ˢHp) ∧ v₀.im=0 ∧
      ∀ ε>0,∃ δ>0,δ<1 ∧ ∃ ϖ : ℝ→ℝ→ℂ,
        ContinuousOn (fun q:ℝ × ℝ=>ϖ q.1 q.2) (Ioo (-δ) δ×ˢ Icc 0 1) ∧
        (∀ s∈Ioo (-δ) δ,(∀ t∈Icc (0:ℝ) 1,‖ϖ s t-v₀‖<ε) ∧
          (∀ t∈Ico (0:ℝ) 1,0<(ϖ s t).im) ∧ (ϖ s 1).im=0) ∧
        ϖ 0 1=v₀ ∧
        ContinuousOn (fun q:ℝ × ℝ=>if q.2<1 then Φ q.1 (ϖ q.1 q.2) else x q.1) (Ioo (-δ) δ×ˢ Icc 0 1) := by
  let c:=pairPath d Fp Fc η
  let ξ:=cycleMultiplier d (Fc 1) b p
  let S:=Icc (-1:ℝ) 1
  letI : ConnectedSpace S:=isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  obtain ⟨Φ₀,hΦ₀,hI₀,hRet₀⟩:=GeneralMultibrot.SatelliteParabolicDiskModel.actual_root_model hd hk hb hPrim
  obtain ⟨hc,Φ,hΦ0,hA,hBase,hConj,hJ⟩:=actual_pair_path_models hd hb.1 (by omega) hcp hcc Ap Ac hFp hFc hEp hEc hη hξη hPrim hAttach hΦ₀ hI₀ hRet₀
  have hc0 : c 0=Fc 1:=pairPath_zero hd Fp Fc η
  have hpNeg (s:ℝ) (hs:s∈S) (h : s<0) :
      c s=Ap.ψ (η*(chartRadius d s:ℂ)) ∧ (η*(chartRadius d s:ℂ))∈ball (0:ℂ) 1 := by
    have hr:=chartRadius_closed hd hs
    have hr':=chartRadius_strict_closed hd hs h.ne
    have hζ : (η*(chartRadius d s:ℂ))∈ball (0:ℂ) 1:=by rwa [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg hr.1]
    exact ⟨by rw [show c s=Fp (η*(chartRadius d s:ℂ)) by simp [c,pairPath,h.not_ge],hEp hζ],hζ⟩
  have hpPos (s:ℝ) (hs:s∈S) (h : 0<s) :
      c s=Ac.ψ (chartRadius d s:ℂ) ∧ (chartRadius d s:ℂ)∈ball (0:ℂ) 1 := by
    have hr:=chartRadius_closed hd hs
    have hr':=chartRadius_strict_closed hd hs h.ne'
    have hζ : (chartRadius d s:ℂ)∈ball (0:ℂ) 1:=by rwa [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hr.1]
    exact ⟨by rw [show c s=Fc (chartRadius d s:ℂ) by simp [c,pairPath,h.le],hEc hζ],hζ⟩
  let A : S→ℂ:=fun s=>c s
  have hAc : Continuous A:=(continuousOn_iff_continuous_restrict.1 hc)
  have hPath (s:S) : A s=Fc 1∨HasAttractingCycle d (A s) := by
    rcases lt_trichotomy (s:ℝ) 0 with h|h|h
    · right;change HasAttractingCycle d (c s)
      rw [(hpNeg s s.2 h).1]
      exact connectedComponentIn_subset _ _ (Ap.ψ_maps (hpNeg s s.2 h).2)
    · left;change c s=Fc 1
      rw [h,hc0]
    · right;change HasAttractingCycle d (c s)
      rw [(hpPos s s.2 h).1]
      exact connectedComponentIn_subset _ _ (Ac.ψ_maps (hpPos s s.2 h).2)
  let s₁ : S:=⟨1,by dsimp [S];norm_num⟩
  have hc1 : A s₁=Ac.center:=by
    change c 1=Ac.center
    rw [(hpPos 1 (by dsimp [S];norm_num) one_pos).1,chartRadius_end hd (by norm_num : |(1:ℝ)|=1),ofReal_zero,Ac.ψ_zero]
  have hLast : ∀ x,Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) (A s₁) u) (𝓝[>] 0) (𝓝 x) →
      orbitPoint d (A s₁) x (p*k)≠x := by
    intro x hx
    rw [hc1] at hx ⊢
    rw [tendsto_nhds_unique hx hCenterRay]
    exact hCenterNot
  obtain ⟨Y,T,hYc,hTc,hY,hT0,hT⟩:=actual_satellite_follow hd hk E hE hb hPrim hu hm huP huN hAc hPath s₁ hLast
  let x : ℝ→ℂ:=fun s=>if h:s∈S then Y ⟨s,h⟩ else 0
  let R : ℝ→ℝ→ℂ:=fun s t=>if h:s∈S then T (⟨s,h⟩,t) else 0
  have hxC : ContinuousOn x S := by
    apply continuousOn_iff_continuous_restrict.2
    exact hYc.congr fun s=>by simp [x,s.property]
  have hRc : ContinuousOn (fun q:ℝ × ℝ=>R q.1 q.2) (S×ˢuniv) := by
    apply continuousOn_iff_continuous_restrict.2
    have hC : Continuous (fun q : S×ˢ(univ:Set ℝ)=>T (⟨q.1.1,q.2.1⟩,q.1.2)) :=
      hTc.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val))
    exact hC.congr fun q=>by simp [R,q.property.1]
  have hRay (s:ℝ) (hs:s∈S) :
      (criticalIter d (c s))^[m] (x s)=x s∧
      1<‖cycleMultiplier d (c s) (x s) m‖∧(criticalIter d (c s))^[p*k] (x s)≠x s ∧
      Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) (c s) u) (𝓝[>] (0:ℝ)) (𝓝 (x s)) := by
    have h:=hY ⟨s,hs⟩
    simpa [x,hs,A,orbitPoint] using And.intro h.1.2 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2))
  have hF (s:ℝ) (hs:s∈S) : (criticalIter d (c s))^[m*(p*k)] (x s)=x s := by
    rw [Function.iterate_mul]
    exact (show IsFixedPt ((criticalIter d (c s))^[m]) (x s) from (hRay s hs).1).iterate _
  have hPositiveBd (s:ℝ) (hs:s∈S) (h:0<s) : x s∈frontier (fatouComponent d (c s) 0) := by
    obtain ⟨hC,hζ⟩:=hpPos s hs h
    have hL₀ : Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) (Ac.ψ 0) u) (𝓝[>] (0:ℝ)) (𝓝 xc):=by rwa [Ac.ψ_zero]
    have hL₁ := (hRay s hs).2.2.2
    rw [hC] at hL₁ ⊢
    exact (actual_boundary_ray_motion hd hcc Ac (mem_ball_self one_pos) hζ hu hL₀ hL₁).1 (by rwa [Ac.ψ_zero])
  have hCyc := root_cycles hd (by omega) hb hPrim
  have hcyc : ∀ y : ℂ,∀ l : ℕ,0<l→(criticalIter d (c 0))^[l] y=y→
      1<‖deriv ((criticalIter d (c 0))^[l]) y‖∨(criticalIter d (c 0))^[p*k] y=y := by
    rwa [hc0]
  obtain ⟨v₀,hReal,hLocal⟩:=actual_root_local_paths hd (Nat.mul_pos hb.1 (by omega)) (by omega) hm hPrim hc hA hBase hConj hJ hcyc hxC hF
    (fun s hs=>(hRay s ⟨by linarith [hs.1],hs.2.le⟩).2.2.1)
    (fun s hs=>hPositiveBd s ⟨by linarith [hs.1],hs.2.le⟩ hs.1)
  have hBd : ∀ s∈S,x s∈frontier (fatouComponent d (c s) 0) := by
    obtain ⟨δ,hδ,hδ1,ϖ,hϖc,hϖ,hϖ0,hPhys⟩:=hLocal 1 one_pos
    have hSmall (s:ℝ) (hs:s∈Ioo (-δ) δ) : x s∈frontier (fatouComponent d (c s) 0) := by
      have hs' : s∈Ioo (-1:ℝ) 1:=⟨by linarith [hs.1],by linarith [hs.2]⟩
      have hP : ContinuousOn (ϖ s) (Icc (0:ℝ) 1):=hϖc.comp (f:=fun t:ℝ=>(s,t)) (by fun_prop) (fun _ ht=>⟨hs,ht⟩)
      have hQ : ContinuousOn (fun t:ℝ=>if t<1 then Φ s (ϖ s t) else x s) (Icc (0:ℝ) 1):=
        hPhys.comp (f:=fun t:ℝ=>(s,t)) (by fun_prop) (fun _ ht=>⟨hs,ht⟩)
      exact physical_local_access_boundary (hA s hs') hP (hϖ s hs).2.1 (hϖ s hs).2.2 hQ
    intro s hs
    rcases lt_trichotomy s 0 with h|h|h
    · let s₀:ℝ:= -δ/2
      have hs₀ : s₀∈Ioo (-δ) δ:=⟨by dsimp [s₀];linarith,by dsimp [s₀];linarith⟩
      have hs₀' : s₀∈S:=⟨by dsimp [s₀];linarith,by dsimp [s₀];linarith⟩
      obtain ⟨hc₀,hζ₀⟩:=hpNeg s₀ hs₀' (by dsimp [s₀];linarith)
      obtain ⟨hc₁,hζ₁⟩:=hpNeg s hs h
      have hL₀ := (hRay s₀ hs₀').2.2.2
      have hL₁ := (hRay s hs).2.2.2
      have hB₀ := hSmall s₀ hs₀
      rw [hc₀] at hL₀ hB₀
      rw [hc₁] at hL₁ ⊢
      exact (actual_boundary_ray_motion hd hcp Ap hζ₀ hζ₁ hu hL₀ hL₁).1 hB₀
    · subst s;exact hSmall 0 ⟨by linarith,hδ⟩
    · exact hPositiveBd s hs h
  have hJoint:=actual_joint_chart hd (by omega) hPrim (hc.mono Ioo_subset_Icc_self) hA hBase hConj
  refine ⟨Φ,x,R,v₀,hc,hxC,hRc,?_,fun s hs=>⟨hA s hs,hBase s hs,hConj s hs⟩,hJoint,hReal,hLocal⟩
  intro s hs
  have h:=hRay s hs
  have hsS : s∈S:=hs
  refine ⟨hBd s hs,h.1,h.2.2.1,h.2.1,h.2.2.2,by simp [R,x,hsS,hT0],?_⟩
  intro t ht
  change R s t=rayPt (fun q=>globalChi d hd q.1 q.2) (c s) u t
  change (if h:s∈S then T (⟨s,h⟩,t) else 0)=_
  rw [dif_pos hsS]
  exact hT ⟨s,hsS⟩ t ht

end
end GeneralMultibrot.SatelliteActualPairRayFollow
