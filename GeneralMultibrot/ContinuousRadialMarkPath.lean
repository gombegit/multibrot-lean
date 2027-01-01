/- Actual continuous repelling boundary mark along a hyperbolic
radial multiplier path. Combining local normalized charts with
the invariant radius trap prevents arbitrary jumps of the landing. -/
module
public import GeneralMultibrot.BasinProfileMotion
public import GeneralMultibrot.CenterNormalizedMarkDirection

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RadialMarkStability GeneralMultibrot.BasinProfileMotion
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.UnboundedReturnModel
open GeneralMultibrot.NearNeutralFixedMark
namespace GeneralMultibrot.ContinuousRadialMarkPath
set_option maxHeartbeats 1000000

theorem actual_radial_mark_path_continuous {d p:ℕ} (hd:2≤d) (hp:0<p)
    {c z η:ℝ→ℂ} {r:ℝ→ℝ} {ψ:ℝ→ℂ→ℂ}
    (hc:ContinuousOn c (Ico (0:ℝ) 1))
    (hη:ContinuousOn η (Ico (0:ℝ) 1))
    (hr:ContinuousOn r (Ico (0:ℝ) 1))
    (hηU:∀ t∈Ico (0:ℝ) 1,‖η t‖=1)
    (hrU:∀ t∈Ico (0:ℝ) 1,0≤r t ∧ r t<1)
    (hψh:∀ t∈Ico (0:ℝ) 1,DifferentiableOn ℂ (ψ t) (ball 0 1))
    (hψ:∀ t∈Ico (0:ℝ) 1,TendstoLocallyUniformlyOn ψ (ψ t) (𝓝[Ico (0:ℝ) 1] t) (ball 0 1))
    (hFix:∀ t∈Ico (0:ℝ) 1,(criticalIter d (c t))^[p] (z t)=z t)
    (hRep:∀ t∈Ico (0:ℝ) 1,1<‖cycleMultiplier d (c t) (z t) p‖)
    (hLand:∀ t∈Ico (0:ℝ) 1,Tendsto (fun x:ℝ=>ψ t (η t*(x:ℂ))) (𝓝[>] (-1)) (𝓝 (z t)))
    (hAdvance:∀ t∈Ico (0:ℝ) 1,∀ x∈Ioo (-1:ℝ) 0,x<returnMap d (r t) x)
    (hConj:∀ t∈Ico (0:ℝ) 1,∀ x∈Ioo (-1:ℝ) 0,
      (criticalIter d (c t))^[p] (ψ t (η t*(x:ℂ)))=
        ψ t (η t*(returnMap d (r t) x:ℂ))) :
    ContinuousOn z (Ico (0:ℝ) 1) := by
  intro t ht
  let l := 𝓝[Ico (0:ℝ) 1] t
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ht)
  have hMem : ∀ᶠ s in l,s∈Ico (0:ℝ) 1 := self_mem_nhdsWithin
  have hct : Tendsto c l (𝓝 (c t)) := hc t ht
  have hηt : Tendsto η l (𝓝 (η t)) := hη t ht
  have hrt : Tendsto r l (𝓝 (r t)) := hr t ht
  have hrep := hRep t ht
  have hmne : cycleMultiplier d (c t) (z t) p≠1 := by
    intro he;rw [he,norm_one] at hrep;linarith
  obtain ⟨γ,hγ0,hγ,hγfix⟩ := exists_analytic_periodic_branch (show orbitPoint d (c t) (z t) p=z t from hFix t ht) hmne
  obtain ⟨L,hL,δ,hδ,R,hR,hexp⟩ := uniform_repelling_expansion hrep hγ.continuousAt hγ0 hγfix
  let b := γ∘c
  have hb : Tendsto b l (𝓝 (z t)) := by
    have h := hγ.continuousAt.tendsto.comp hct
    rwa [hγ0] at h
  have hNear : ∀ᶠ s in l,c s∈ball (c t) δ := hct.eventually (ball_mem_nhds _ hδ)
  have hExp : ∀ᶠ s in l,∀ w∈closedBall (b s) R,
      L*dist w (b s)≤dist ((criticalIter d (c s))^[p] w) (b s) := by
    filter_upwards [hNear] with s hs w hw
    simpa only [dist_eq_norm,orbitPoint,b,Function.comp_apply] using hexp (c s) hs w hw
  have hProfiles := moving_rotated_radial_profiles (hψ t ht) (hψh t ht).continuousOn
    hηt (hMem.mono hηU) (hηU t ht)
  have hModel' (x:ℝ) (hx:x∈Ioo (-1:ℝ) 0) :
      Tendsto (fun s=>returnMap d (r s) x) l (𝓝 (returnMap d (r t) x)) := by
    exact (returnMap_continuousAt_radius (by omega:0<d) (hrU t ht).1 (hrU t ht).2 (Ioo_subset_Icc_self hx)).tendsto.comp hrt
  have hB₀ : Tendsto (returnMap d (r t)) (𝓝[>] (-1:ℝ)) (𝓝 (-1)) := by
    have hh := (returnMap_hasDerivAt_negative_one (by omega:0<d) (hrU t ht).1 (hrU t ht).2).continuousAt.tendsto
    rw [returnMap_negative_one (by omega:0<d) (hrU t ht).1 (hrU t ht).2] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hCont : ∀ᶠ s in l,ContinuousOn (fun x:ℝ=>ψ s (η s*(x:ℂ))) (Ioo (-1:ℝ) 0) := by
    filter_upwards [hMem] with s hs
    apply (hψh s hs).continuousOn.comp (by fun_prop)
    intro x hx
    rw [mem_ball_zero_iff,norm_mul,hηU s hs,one_mul,norm_real,Real.norm_of_nonpos hx.2.le]
    linarith [hx.1]
  have hMono : ∀ᶠ s in l,MonotoneOn (returnMap d (r s)) (Icc (-1:ℝ) 0) :=
    hMem.mono fun s hs=>returnMap_mono_negative (by omega:0<d) (hrU s hs).1 (hrU s hs).2
  have he := radial_landing_stable hL hR hb (hLand t ht) hB₀ hExp hProfiles
    hModel' hCont hMono (hMem.mono hAdvance) (hMem.mono hConj)
    (hMem.mono hLand) (hMem.mono hFix)
  exact hb.congr' (he.mono fun s hs=>hs.symm)

end GeneralMultibrot.ContinuousRadialMarkPath
