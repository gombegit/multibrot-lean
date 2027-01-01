/- Align a same physical periodic contact in the two actual
normalized terminal charts using arbitrarily fine genuine pulled
phase grids, not an assumed tuning-phase formula. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalModelEquality
public import GeneralMultibrot.ActualAKLSPhaseRotationRigidity
public import GeneralMultibrot.ActualHybridPeriodicAccess

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualAKLSRelativeCircleOrder GeneralMultibrot.ActualAKLSFineLatticeAngle
open GeneralMultibrot.ActualAKLSPhysicalModelEquality GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualHybridPeriodicAccess GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualSatelliteMarkedIntersections
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence Bornology GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualAKLSContactModelAlignment
set_option maxHeartbeats 5500000

/-- The lower-period mark shares the exact same label rotation as the
deep pulled grid. Here it is fixed by the terminal return and the two
actual physical rays have identical angle and true landings. -/
theorem actual_contact_model_phase_rotation {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hJ:IsHomeomorph C.Ca.J)(hG:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {ω u x y:ℂ}(hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w)
    (hx:x∈littleFill S.base.left.L)(hy:y∈littleFill S.base.right.L)
    (hxFix:(criticalIter d a)^[n] x=x)(hyFix:(criticalIter d b)^[n] y=y)
    (hxne:x≠C.x)(hyne:y≠C.y)
    (hu:‖u‖=1)(huFix:u^(d^n)=u)
    (hUa:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>]0) (𝓝 x))
    (hUb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>]0) (𝓝 y)):
    ∃v w:ℂ,‖v‖=1∧‖w‖=1∧w=ω*v ∧
      Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) C.Ca.a v) (𝓝[>]0) (𝓝 (C.Ca.J x)) ∧
      Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) C.Cb.a w) (𝓝[>]0) (𝓝 (C.Cb.J y)):=by
  obtain ⟨v,hv,_,hvLim,hvLand⟩:=hybrid_periodic_ray_transfer hd S.base.hn (m:=1) one_pos
    ha.1 C.Ca.ha.1 S.base.left.L C.Ca.Jc C.Ca.Ji C.Ca.Vo C.Ca.KV C.Ca.VU C.Ca.Conj C.Ca.Img
    hx hu (by simpa only [Nat.mul_one] using huFix) hUa
  obtain ⟨w,hw,_,hwLim,hwLand⟩:=hybrid_periodic_ray_transfer hd S.base.hn (m:=1) one_pos
    hb.1 C.Cb.ha.1 S.base.right.L C.Cb.Jc C.Cb.Ji C.Cb.Vo C.Cb.KV C.Cb.VU C.Cb.Conj C.Cb.Img
    hy hu (by simpa only [Nat.mul_one] using huFix) hUb
  let X:=fun m=>physicalFullPulledPhases S.base.left m C.x
  let Θ:=actualLandedPhases d hd a C.x
  obtain ⟨u₀,hu₀,v₀,hv₀,huv₀⟩:=C.hTwo
  let a₀:=C.Ha u₀
  let b₀:=C.Hb u₀
  have ha₀:‖a₀‖=1:=(C.hBijA.mapsTo hu₀).1
  have hb₀:‖b₀‖=1:=(C.hBijB.mapsTo (C.hΘ ▸ hu₀)).1
  have ha₀ne:a₀≠0:=norm_ne_zero_iff.1 (ha₀.trans_ne one_ne_zero)
  have hb₀ne:b₀≠0:=norm_ne_zero_iff.1 (hb₀.trans_ne one_ne_zero)
  have hBase(m:ℕ):u₀∈X m:=base_phase_mem_all_depths ha.1 C P hu₀ m
  have hBa(m:ℕ):P.Ha m u₀=a₀:=(phase_family_base_values ha.1 C P hu₀ m).1
  have hBb(m:ℕ):P.Hb m u₀=b₀:=(phase_family_base_values ha.1 C P hu₀ m).2
  have hωA:ω*a₀=b₀:=by simpa only [hBa 0,hBb 0] using (hLabels 0 u₀ (hBase 0)).symm
  have hK:littleFill S.base.left.L⊆filledJuliaSet d a:=fun z hz=>littleCycle_subset_filled S.base.hn _
    (mem_littleCycle.2 ⟨0,S.base.hn,z,hz,rfl⟩)
  have hL:littleFill S.base.right.L⊆filledJuliaSet d b:=fun z hz=>littleCycle_subset_filled S.base.hn _
    (mem_littleCycle.2 ⟨0,S.base.hn,z,hz,rfl⟩)
  have hq:0<C.q:=by have := C.hq;omega
  have hRep₀(k:ℕ):u₀^(d^(n*(C.q*k)))=u₀:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Nat.mul_succ C.q k,Nat.mul_add,pow_add,pow_mul,ih,C.hPer u₀ hu₀]
  have hxAll(m:ℕ):(criticalIter d a)^[n*m] x=x:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hxFix m
  have hyAll(m:ℕ):(criticalIter d b)^[n*m] y=y:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hyFix m
  have hExtra(m:ℕ)(z:ℂ)(hz:z∈X m):
      z≠u∧P.Ha m z≠v∧P.Hb m z≠w:=by
    obtain ⟨zA,hzA,zB,hzB,hLandA,hLandB,hMA,hMB⟩:=actual_phasefamily_model_landings hd ha hb C P m hz
    obtain ⟨_,zA',hzA',hzF,hzRay⟩:=(full_pulled_phases_membership ha.1 S.base.left m).1 hz
    have heA:zA=zA':=tendsto_nhds_unique hLandA hzRay
    have hzAneq:zA≠x:=by
      intro he
      rw [←iterate_mul,←heA,he,hxAll] at hzF
      exact hxne hzF
    have hzBmem:z∈physicalFullPulledPhases S.base.right m C.y:=P.Xcommon m ▸ hz
    obtain ⟨_,zB',hzB',hzF',hzRay'⟩:=(full_pulled_phases_membership hb.1 S.base.right m).1 hzBmem
    have heB:zB=zB':=tendsto_nhds_unique hLandB hzRay'
    have hzBneq:zB≠y:=by
      intro he
      rw [←iterate_mul,←heB,he,hyAll] at hzF'
      exact hyne hzF'
    refine ⟨?_,?_,?_⟩
    · intro he
      exact hzAneq (tendsto_nhds_unique (he ▸ hLandA) hUa)
    · intro he
      exact hzAneq (hJ.injective (tendsto_nhds_unique (he ▸ hMA) hvLand))
    · intro he
      exact hzBneq (hG.injective (tendsto_nhds_unique (he ▸ hMB) hwLand))
  have hxaN:‖v/a₀‖=1:=by rw [norm_div,hv,ha₀,div_one]
  have hxbN:‖w/b₀‖=1:=by rw [norm_div,hw,hb₀,div_one]
  obtain ⟨xa,hxa,hxaP⟩:=actual_angle_in_one_turn hxaN 0
  obtain ⟨xb,hxb,hxbP⟩:=actual_angle_in_one_turn hxbN 0
  have he:xa=xb:=by
    apply actual_arbitrarily_fine_lattice_position_eq (by simpa using hxa) (by simpa using hxb)
    intro M
    let N:=C.q*(M+1)
    let D:=d^N
    have hMN:M≤N:=by dsimp [N];nlinarith
    have hD:0<D:=pow_pos (by omega:d>0) _
    have hNpow:∀k:ℕ,k≤d^k:=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih=>
        rw [pow_succ]
        have h1:1≤d^k:=pow_pos (by omega:d>0) _
        have h2:2*(d^k)≤d*(d^k):=Nat.mul_le_mul_right _ hd
        rw [mul_comm d] at h2;omega
    have hMD:M≤D:=hMN.trans (hNpow N)
    have haPow:a₀^D=a₀:=by
      have h:=P.HaPow N u₀ (hBase N)
      rw [hBa N,hRep₀ (M+1)] at h
      exact h
    let I:=Option (X N)
    let U:I→ℂ:=fun i=>i.elim u Subtype.val
    let QA:I→ℂ:=fun i=>i.elim v (fun j=>P.Ha N j)
    let QB:I→ℂ:=fun i=>i.elim w (fun j=>P.Hb N j)
    let i₀:I:=some ⟨u₀,hBase N⟩
    have hUI:Injective U:=by
      intro i j h
      cases i with
      | none =>
        cases j with
        | none=>rfl
        | some j=>exact False.elim ((hExtra N j j.2).1 h.symm)
      | some i =>
        cases j with
        | none=>exact False.elim ((hExtra N i i.2).1 h)
        | some j=>exact congrArg some (Subtype.ext h)
    have hQAI:Injective QA:=by
      intro i j h
      cases i with
      | none =>
        cases j with
        | none=>rfl
        | some j=>exact False.elim ((hExtra N j j.2).2.1 h.symm)
      | some i =>
        cases j with
        | none=>exact False.elim ((hExtra N i i.2).2.1 h)
        | some j=>exact congrArg some (Subtype.ext ((P.HaBij N).injOn i.2 j.2 h))
    have hQBI:Injective QB:=by
      intro i j h
      cases i with
      | none =>
        cases j with
        | none=>rfl
        | some j=>exact False.elim ((hExtra N j j.2).2.2 h.symm)
      | some i =>
        cases j with
        | none=>exact False.elim ((hExtra N i i.2).2.2 h)
        | some j=>exact congrArg some (Subtype.ext ((P.HbBij N).injOn i.2 j.2 h))
    have hUN(i:I):‖U i‖=1:=by
      cases i with
      | none=>exact hu
      | some z=>exact (full_pulled_phases_membership ha.1 S.base.left N).1 z.2 |>.1
    have hQAN(i:I):‖QA i‖=1:=by
      cases i with
      | none=>exact hv
      | some z=>exact ((P.HaBij N).mapsTo z.2).1
    have hQBN(i:I):‖QB i‖=1:=by
      cases i with
      | none=>exact hw
      | some z=>exact ((P.HbBij N).mapsTo z.2).1
    have hLA(i:I):Tendsto (fun t=>globalPhi d hd C.Ca.a
      (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a (U i) t))) (𝓝[>]0) (𝓝 (QA i)):=by
      cases i with
      | none=>exact hvLim
      | some z=>exact P.HaLim N z z.2
    have hLB(i:I):Tendsto (fun t=>globalPhi d hd C.Cb.a
      (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b (U i) t))) (𝓝[>]0) (𝓝 (QB i)):=by
      cases i with
      | none=>exact hwLim
      | some z=>exact P.HbLim N z z.2
    obtain ⟨s,t,hs,ht,hsP,htP,hOrd⟩:=actual_shared_relative_circle_order hd ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1
      hK hL hJ hG C.Ca.Img C.Cb.Img hα hβ hInf hInG U QA QB i₀ hUI hUN hQAI hQBI hQAN hQBN hLA hLB
    have hA0:QA i₀=a₀:=hBa N
    have hB0:QB i₀=b₀:=hBb N
    have hs0:s none=xa:=actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using hs none) (by simpa using hxa)
      (by rw [hsP,hA0,hxaP];rfl)
    have ht0:t none=xb:=actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using ht none) (by simpa using hxb)
      (by rw [htP,hB0,hxbP];rfl)
    refine ⟨D,hMD,hD,?_⟩
    intro j
    have hReal:(j:ℝ)/(D:ℝ)∈Ico (0:ℝ) 1:=by
      have hDR:0<(D:ℝ):=by exact_mod_cast hD
      exact ⟨by positivity,(div_lt_one hDR).2 (by exact_mod_cast j.isLt)⟩
    have hPow:(phaseAngle ((j:ℝ)/(D:ℝ)))^D=1:=
      (actual_unit_root_angle_lattice hD hReal).2 ⟨j,rfl⟩
    have hRoot:a₀*phaseAngle ((j:ℝ)/(D:ℝ))∈pulledPhases d N
        (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)):=by
      refine ⟨by rw [norm_mul,ha₀,norm_phaseAngle,mul_one],?_⟩
      change (a₀*phaseAngle ((j:ℝ)/(D:ℝ)))^D∈_
      rw [mul_pow,haPow,hPow,mul_one]
      exact C.hBijA.mapsTo hu₀
    obtain ⟨z,hz,hGrid⟩:=(P.HaBij N).surjOn hRoot
    let l:I:=some ⟨z,hz⟩
    have hsGrid:s l=(j:ℝ)/(D:ℝ):=actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using hs l) (by simpa using hReal) (by
      rw [hsP,hA0];change P.Ha N z/a₀=_
      rw [hGrid,mul_comm,mul_div_cancel_right₀ _ ha₀ne])
    have htGrid:t l=(j:ℝ)/(D:ℝ):=actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using ht l) (by simpa using hReal) (by
      rw [htP,hB0];change P.Hb N z/b₀=_
      rw [hLabels N z hz,hGrid,←mul_assoc,hωA,mul_comm,mul_div_cancel_right₀ _ hb₀ne])
    simpa only [hs0,ht0,hsGrid,htGrid] using hOrd none l
  have hPhase:v/a₀=w/b₀:=by rw [←hxaP,←hxbP,he]
  have hMul:=congrArg (fun z:ℂ=>z*b₀) hPhase
  rw [div_mul_cancel₀ _ hb₀ne,←hωA] at hMul
  have hEq:w=ω*v:=by
    calc
      w = (v/a₀)*(ω*a₀) := hMul.symm
      _ = ω*((v/a₀)*a₀) := by ring
      _ = ω*v := by rw [div_mul_cancel₀ _ ha₀ne]
  exact ⟨v,w,hv,hw,hEq,hvLand,hwLand⟩

end GeneralMultibrot.ActualAKLSContactModelAlignment
