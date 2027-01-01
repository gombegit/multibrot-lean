/-
Private general-degree Multibrot.  Exact physical cusp marking for the
peripheral analytic cover of a genuine compact island.  In the inverse
direction choose the actual low target lift, use the finite true power
fiber of the Böttcher map, and compare limits on a cofinal branch.  No
continuity of the conformal boundary extension is needed.  Consequently
consecutive real marked intervals are transported as consecutive
intervals by the genuine strictly increasing reflected boundary map.
-/
module
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.RayPullbackLanding
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.ActualDynamicalRaySectors

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
set_option maxHeartbeats 2500000

lemma positive_scale_left_end {a : ℝ} (ha : 0<a) :
    Tendsto (fun t :ℝ=>a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun t : ℝ=>a*t) := by fun_prop
    simpa using (hc.tendsto (0:ℝ)).mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ha ht

/-- Every actual global ray landed in the compact island has a
definite circular limit in its ordinary exterior, with no LC assumed. -/
theorem actual_global_landed_ray_ordinary_phase {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c)
    {u p : ℂ} (hu : ‖u‖=1) (hp : p∈K)
    (hLand : Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 p)) :
    ∃ q : ℂ,‖q‖=1∧Tendsto (θ∘rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 q) := by
  let γ := extendLanding (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) p
  have hγ : Continuous γ := continuous_extendLanding
    (continuousOn_ray hd (globalChart d hd) hc hu) hLand
  have hγ0 : γ 0=p := by simp [γ,extendLanding]
  have hOut : ∀ t∈Ioc (0:ℝ) 1,γ t∈Kᶜ := by
    intro t ht hk
    change extendLanding _ p t∈K at hk
    rw [extendLanding,if_pos ht.1] at hk
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 (hKF hk)
  obtain ⟨q,hq,hql,_⟩ := actual_landed_arc_direction E hK hγ (hγ0.symm ▸ hp) hOut
  refine ⟨q,hq,hql.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change θ (γ t)=θ (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u t)
  simp [γ,extendLanding,show 0<t from ht]

/-- A genuine selected inverse peripheral lift of a particular
target global ray produces a true global inverse ray landed in the
source compact island, with the EXACT prescribed ordinary real
source phase.  No global Julia boundary parametrization is used. -/
theorem actual_inverse_global_ray_intrinsic_mark {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d)
    {K K' Y Y' : Set ℂ} {φ θ φ' θ' P Q V : ℂ→ℂ}
    {h k : ℝ} {N' : Filter ℂ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair K' φ' θ')
    (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c)
    (hY' : Y'⊆K'ᶜ)
    (A : AF Y (𝓝ˢ K) P h) (B : AF Y' N' Q k)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ' Q k)
    (Vm : MapsTo V (S k) (S h))
    (Ve : ∀ w∈S k,criticalIter d c (P (V w))=Q w)
    {x y : ℝ} (Vlim : Tendsto V (𝓝[S k] (y:ℂ)) (𝓝 (x:ℂ)))
    {v p : ℂ} (hv : ‖v‖=1)
    (hLand : Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 p))
    (hYray : ∀ᶠ t : ℝ in 𝓝[>] 0,rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t∈Y')
    (hPhase : Tendsto (θ'∘rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 (R'.axisPhase y))) :
    ∃ u z : ℂ,‖u‖=1∧u^d=v∧z∈K∧criticalIter d c z=p∧
      Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)∧
      Tendsto (θ∘rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase x)) := by
  have hdN : 0<d := by omega
  have hdR : 0<(d:ℝ) := by exact_mod_cast hdN
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv];norm_num)
  obtain ⟨g,hg,hgQ⟩ := actual_physical_approach_lifts_to_mark E' hY' B R' y hYray hPhase
  let l := V∘g
  have hl : Tendsto l (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Vlim.comp hg,
      (hg.eventually self_mem_nhdsWithin).mono (fun _ ht=>Vm ht)⟩
  let L := {u:ℂ|u^d=v}
  have hLf : L.Finite := GeneralMultibrot.PowerCovering.powerFiber_finite d hdN v hv0
  have hAll : ∀ᶠ t : ℝ in 𝓝[>] 0,∃ u∈L,P (l t)=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/d) := by
    filter_upwards [self_mem_nhdsWithin,hg.eventually self_mem_nhdsWithin,hgQ] with t ht hgs hgq
    have ht0 : 0<t := ht
    have hF : criticalIter d c (P (l t))=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t :=
      (Ve _ hgs).trans hgq
    have hG : greenPotential d c (P (l t))=t/d := by
      have he := congrArg (greenPotential d c) hF
      rw [greenPotential_step d hd,ray_green hd (globalChart d hd) hc hv ht0] at he
      exact (eq_div_iff hdR.ne').mpr (by linarith)
    have hGpos : 0<greenPotential d c (P (l t)) := by rw [hG];exact div_pos ht0 hdR
    obtain ⟨a,ha,hs,haP⟩ := physicalStrip_onto hd hc hGpos
    let u := stripExp (0,a.2)
    have hu : ‖u‖=1 := by simp [u,stripExp_norm]
    have hRay : P (l t)=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/d) := by
      calc
        _ = physicalStrip hd c a := haP.symm
        _ = physicalStrip hd c (t/d,a.2) := congrArg (physicalStrip hd c) (Prod.ext (hs.trans hG) rfl)
        _ = _ := physicalStrip_as_ray hd c a.2 (t/d)
    have hEq : rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c (u^d) t=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t := by
      rw [hRay,map_ray hd (globalChart d hd) hc hu (div_pos ht0 hdR)] at hF
      rw [show (d:ℝ)*(t/d)=t by field_simp] at hF
      exact hF
    have huPow : ‖u^d‖=1 := by simp [norm_pow,hu]
    have huEq := congrArg (globalPhi d hd c) hEq
    have hPhi : globalPhi d hd c (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c (u^d) t)=(Real.exp t:ℂ)*u^d :=
      ray_phi hd (globalChart d hd) hc huPow ht0
    have hPhi' : globalPhi d hd c (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t)=(Real.exp t:ℂ)*v :=
      ray_phi hd (globalChart d hd) hc hv ht0
    rw [hPhi,hPhi'] at huEq
    exact ⟨u,mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos t).ne') huEq,hRay⟩
  obtain ⟨u,hu,hFreq⟩ := hLf.frequently_exists.mp hAll.frequently
  have huPow : u^d=v := hu
  have huN : ‖u‖=1 := by
    have hh : ‖u‖^d=1^d := by rw [←norm_pow,huPow,hv,one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hdN.ne').mp hh
  obtain ⟨z,hzF,_,hzLand⟩ := RayPullbackLanding.ray_landing_pullback hd (globalChart d hd) hc huN
    (w:=p) (by rw [huPow];exact hLand)
  have hScale : Tendsto (fun t :ℝ=>t/d) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [div_eq_mul_inv,mul_comm] using positive_scale_left_end (inv_pos.mpr hdR)
  have hzL : Tendsto (fun t :ℝ=>rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/d)) (𝓝[>] 0) (𝓝 z) := hzLand.comp hScale
  have hzK : z∈K := by
    by_contra hzK
    obtain ⟨U,W,hU,hW,hKU,hzW,hUW⟩ := normal_separation hK.isClosed
      (isClosed_singleton (x:=z)) (disjoint_singleton_right.mpr hzK)
    obtain ⟨ε,hε,hLow⟩ := A.low U (hU.mem_nhdsSet.mpr hKU)
    have hUl : ∀ᶠ t : ℝ in 𝓝[>] 0,P (l t)∈U := by
      have hli := continuous_im.continuousAt.tendsto.comp (hl.mono_right nhdsWithin_le_nhds)
      filter_upwards [hl.eventually self_mem_nhdsWithin,hli.eventually (gt_mem_nhds (show (x:ℂ).im<ε by simpa))] with t ht ht'
      exact hLow _ ht ht'
    obtain ⟨t,htFreq,htU,htW⟩ := (hFreq.and_eventually (hUl.and
      (hzL.eventually (hW.mem_nhds (hzW (mem_singleton z)))))).exists
    exact disjoint_left.mp hUW htU (htFreq.symm ▸ htW)
  obtain ⟨q,hq,hql⟩ := actual_global_landed_ray_ordinary_phase hd hc E hK hKF huN hzK hzLand
  have hSource := (actual_reflected_general_phase R x).comp hl
  have hOther : Tendsto (fun t :ℝ=>θ (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/d))) (𝓝[>] 0) (𝓝 q) :=
    hql.comp hScale
  have hEq := tendsto_nhds_unique_of_frequently_eq hSource hOther (hFreq.mono fun t ht=>congrArg θ ht)
  exact ⟨u,z,huN,huPow,hzK,hzF,hzLand,hEq.symm ▸ hql⟩

end GeneralMultibrot.CanonicalFullContinuum
