/- Private general-degree AL6.3 arbitrary actual iterate version of
true physical ordinary inverse ray marks. Finite physical fiber of
`z ↦ z^(d^n)` is used strictly to select a cofinal actual inverse ray;
no global period factor is used in any width bound. -/
module
public import GeneralMultibrot.CanonicalActualConsecutiveMarkTransport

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
set_option maxHeartbeats 2600000

theorem actual_iterate_inverse_global_ray_intrinsic_mark {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d)
    {K K' Y Y' : Set ℂ} {φ θ φ' θ' P Q V : ℂ→ℂ}
    {h k : ℝ} {N' : Filter ℂ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair K' φ' θ')
    (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c)
    (hY' : Y'⊆K'ᶜ)
    (A : AF Y (𝓝ˢ K) P h) (B : AF Y' N' Q k)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ' Q k)
    (Vm : MapsTo V (S k) (S h))
    (Ve : ∀ w∈S k,((criticalIter d c)^[n]) (P (V w))=Q w)
    {x y : ℝ} (Vlim : Tendsto V (𝓝[S k] (y:ℂ)) (𝓝 (x:ℂ)))
    {v p : ℂ} (hv : ‖v‖=1)
    (hLand : Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 p))
    (hYray : ∀ᶠ t : ℝ in 𝓝[>] 0,rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t∈Y')
    (hPhase : Tendsto (θ'∘rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 (R'.axisPhase y))) :
    ∃ u z : ℂ,‖u‖=1∧u^(d^n)=v∧z∈K∧((criticalIter d c)^[n]) z=p∧
      Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)∧
      Tendsto (θ∘rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase x)) := by
  have hdN : 0<d^n := pow_pos (by omega : 0<d) _
  have hdR : 0<(d:ℝ)^n := pow_pos (by exact_mod_cast (show 0<d by omega)) _
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv];norm_num)
  obtain ⟨g,hg,hgQ⟩ := actual_physical_approach_lifts_to_mark E' hY' B R' y hYray hPhase
  let l := V∘g
  have hl : Tendsto l (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Vlim.comp hg,
      (hg.eventually self_mem_nhdsWithin).mono (fun _ ht=>Vm ht)⟩
  let L := {u:ℂ|u^(d^n)=v}
  have hLf : L.Finite := GeneralMultibrot.PowerCovering.powerFiber_finite (d^n) hdN v hv0
  have hAll : ∀ᶠ t : ℝ in 𝓝[>] 0,∃ u∈L,P (l t)=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/(d:ℝ)^n) := by
    filter_upwards [self_mem_nhdsWithin,hg.eventually self_mem_nhdsWithin,hgQ] with t ht hgs hgq
    have ht0 : 0<t := ht
    have hF : ((criticalIter d c)^[n]) (P (l t))=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t :=
      (Ve _ hgs).trans hgq
    have hG : greenPotential d c (P (l t))=t/(d:ℝ)^n := by
      have he := congrArg (greenPotential d c) hF
      rw [greenPotential_iterate d hd,ray_green hd (globalChart d hd) hc hv ht0] at he
      exact (eq_div_iff hdR.ne').mpr (by linarith)
    have hGpos : 0<greenPotential d c (P (l t)) := by rw [hG];exact div_pos ht0 hdR
    obtain ⟨a,ha,hs,haP⟩ := physicalStrip_onto hd hc hGpos
    let u := stripExp (0,a.2)
    have hu : ‖u‖=1 := by simp [u,stripExp_norm]
    have hRay : P (l t)=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/(d:ℝ)^n) := by
      calc
        _ = physicalStrip hd c a := haP.symm
        _ = physicalStrip hd c (t/(d:ℝ)^n,a.2) := congrArg (physicalStrip hd c) (Prod.ext (hs.trans hG) rfl)
        _ = _ := physicalStrip_as_ray hd c a.2 (t/(d:ℝ)^n)
    have hEq : rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c (u^(d^n)) t=rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t := by
      rw [hRay,map_iterate_ray hd (globalChart d hd) hc hu (div_pos ht0 hdR) n] at hF
      rw [show (d:ℝ)^n*(t/(d:ℝ)^n)=t by field_simp] at hF
      exact hF
    have huPow : ‖u^(d^n)‖=1 := by simp [norm_pow,hu]
    have huEq := congrArg (globalPhi d hd c) hEq
    have hPhi : globalPhi d hd c (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c (u^(d^n)) t)=(Real.exp t:ℂ)*u^(d^n) :=
      ray_phi hd (globalChart d hd) hc huPow ht0
    have hPhi' : globalPhi d hd c (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c v t)=(Real.exp t:ℂ)*v :=
      ray_phi hd (globalChart d hd) hc hv ht0
    rw [hPhi,hPhi'] at huEq
    exact ⟨u,mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos t).ne') huEq,hRay⟩
  obtain ⟨u,hu,hFreq⟩ := hLf.frequently_exists.mp hAll.frequently
  have huPow : u^(d^n)=v := hu
  have huN : ‖u‖=1 := by
    have hh : ‖u‖^(d^n)=1^(d^n) := by rw [←norm_pow,huPow,hv,one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hdN.ne').mp hh
  obtain ⟨z,hzF,_,hzLand⟩ := RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd) hc huN n
    (w:=p) (by rw [huPow];exact hLand)
  have hScale : Tendsto (fun t :ℝ=>t/(d:ℝ)^n) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [div_eq_mul_inv,mul_comm] using positive_scale_left_end (inv_pos.mpr hdR)
  have hzL : Tendsto (fun t :ℝ=>rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/(d:ℝ)^n)) (𝓝[>] 0) (𝓝 z) := hzLand.comp hScale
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
  have hOther : Tendsto (fun t :ℝ=>θ (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u (t/(d:ℝ)^n))) (𝓝[>] 0) (𝓝 q) :=
    hql.comp hScale
  have hEq := tendsto_nhds_unique_of_frequently_eq hSource hOther (hFreq.mono fun t ht=>congrArg θ ht)
  exact ⟨u,z,huN,huPow,hzK,hzF,hzLand,hEq.symm ▸ hql⟩


end GeneralMultibrot.CanonicalFullContinuum
