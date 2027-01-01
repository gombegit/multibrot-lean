/- True initial full-plane holomorphic motion for the physical
parameter puzzle: the common fixed marker, every completed marked
periodic ray below the cap, and the entire high Green region. -/
module
public import GeneralMultibrot.ActualParameterPuzzleInitialMarks
public import GeneralMultibrot.ActualParameterPuzzleRaySeparation
public import GeneralMultibrot.ActualMarkedMotionFamily
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualLogRayAnalytic
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance GeneralMultibrot.ActualParameterPuzzleInitialMarks
open GeneralMultibrot.ActualParameterPuzzleRaySeparation GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualMarkedMotionFamily GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterPuzzleInitialMotion
set_option maxHeartbeats 2400000

theorem actual_parameter_base_motion {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hx:ExactPeriodicPoint d a x 1)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    {u₀:ℂ}(hu₀:u₀∈actualLandedPhases d hd a x){R:ℝ}(hR:0<R):
    let A:=actualLandedPhases d hd a x
    let U:=parameterPiece E A (R/(d:ℝ)) a 0
    ∃D:DiskCoordinates U a,∃M:Motion,∃Y:ℂ→ℂ,
      AnalyticOnNhd ℂ Y U∧Y a=x∧
      (∀c∈U,ExactPeriodicPoint d c (Y c) 1∧1<‖cycleMultiplier d c (Y c) q‖)∧
      (∀c∈U,M.H (D.ψ c) x=Y c)∧
      (∀u∈A,∀c∈U,∀t:ℝ,0<t→
        M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)∧
      ∀u:ℂ,‖u‖=1→∀t:ℝ,R≤t→∀c∈U,
        M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  classical
  intro A U
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let B:=ball (0:ℂ) 1
  have hR':0<R/(d:ℝ):=by positivity
  have hGeom:=actual_parameterPiece_geometry hd hq E hE hQ hR' ha 0
  have haU:a∈U:=hGeom.1
  have hUo:IsOpen U:=hGeom.2.1
  have hUs:IsSimplyConnected U:=hGeom.2.2.1
  have hUb:Bornology.IsBounded U:=hGeom.2.2.2.1.isBounded.subset subset_closure
  obtain ⟨D⟩:=actual_disk_coordinates hUo hUs hUb haU
  obtain ⟨Y,hY,hY0,hYp,hLand,hRay⟩:=actual_parameter_base_fixed_marks hd hq E hE ha hx hQ hu₀ hR
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd ha.1 hx.periodic.2
  have hAllowed(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=
    actual_parameter_piece_phase_allowed hd E hE hF hc ⟨hu.1,by simpa using hu⟩
  have hPer(u:ℂ)(hu:u∈A):u^(d^q)=u:=by simpa using (hQ hu).2
  have hHigh(c:ℂ)(hc:c∈U):greenPotential d c 0<R:=by
    have hC:=actual_parameter_piece_critical_height hd E hR hc
    rw [pow_zero,div_one] at hC
    have h0:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
      simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
    rw [h0] at hC
    have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact (le_mul_of_one_le_left (greenPotential_nonneg d hd c 0) hdR).trans_lt hC
  let I:Set (ℂ × ℝ):={p | ‖p.1‖=1 ∧ 0<p.2 ∧ (p.1∈A∨R≤p.2)}
  let G:(ℂ × ℝ)→ℂ→ℂ:=fun p c=>if p.2<R then actualPeriodicRay d χ c p.1 q p.2
                                           else DynamicalRays.rayPt χ c p.1 p.2
  have hGd(p:ℂ × ℝ)(hp:p∈I):DifferentiableOn ℂ (G p) U:=by
    by_cases h:p.2<R
    · have hu:p.1∈A:=hp.2.2.resolve_right (not_le_of_gt h)
      simpa only [G,if_pos h] using (hRay p.1 hu p.2 hp.2.1).differentiableOn
    · have hh:∀c∈U,greenPotential d c 0<(actualRayLog p.1 p.2).re:=by
        intro c hc
        rw [actualRayLog_re]
        exact (hHigh c hc).trans_le (le_of_not_gt h)
      have hD:=logRay_differentiableOn hd hUo differentiableOn_id (differentiableOn_const (actualRayLog p.1 p.2)) hh
      apply hD.congr
      intro c hc
      rw [show G p c=DynamicalRays.rayPt χ c p.1 p.2 from if_neg h]
      exact actual_rayPt_logRay hd hp.1 c p.2
  have hGG(p:ℂ × ℝ)(hp:p∈I)(c:ℂ)(hc:c∈U):greenPotential d c (G p c)=p.2:=by
    by_cases h:p.2<R
    · have hu:p.1∈A:=hp.2.2.resolve_right (not_le_of_gt h)
      rw [show G p c=actualPeriodicRay d χ c p.1 q p.2 from if_pos h]
      exact actualPeriodicRay_green hd (globalChart d hd) hp.1 hq (hPer p.1 hu) (hAllowed p.1 hu c hc) hp.2.1
    · rw [show G p c=DynamicalRays.rayPt χ c p.1 p.2 from if_neg h]
      exact ray_green_any (globalChart d hd) hp.1 ((hHigh c hc).trans_le (le_of_not_gt h))
  have hYg(c:ℂ)(hc:c∈U):greenPotential d c (Y c)=0:=
    greenPotential_zero_of_mem_filled hd (periodicPoint_bounded_orbit (hYp c hc).1.periodic)
  have hLabel(p p':ℂ × ℝ)(hp:p∈I)(hp':p'∈I)(c:ℂ)(hc:c∈U)(he:G p c=G p' c):p=p':=by
    have ht: p.2=p'.2:=by rw [←hGG p hp c hc,←hGG p' hp' c hc,he]
    have hu:p.1=p'.1:=by
      by_cases h:p.2<R
      · have h':p'.2<R:=ht ▸ h
        have hu:p.1∈A:=hp.2.2.resolve_right (not_le_of_gt h)
        have hu':p'.1∈A:=hp'.2.2.resolve_right (not_le_of_gt h')
        have he':actualPeriodicRay d χ c p.1 q p.2=actualPeriodicRay d χ c p'.1 q p'.2:=by
          simpa only [G,if_pos h,if_pos h'] using he
        exact (actual_periodic_ray_labels_eq hd hq hp.1 hp'.1 (hPer p.1 hu) (hPer p'.1 hu')
          (hAllowed p.1 hu c hc) (hAllowed p'.1 hu' c hc) hp.2.1 hp'.2.1 he').1
      · have h':¬p'.2<R:=ht ▸ h
        have he':DynamicalRays.rayPt χ c p.1 p.2=DynamicalRays.rayPt χ c p'.1 p'.2:=by
          simpa only [G,if_neg h,if_neg h'] using he
        exact (actual_high_ray_labels_eq hd hp.1 hp'.1 ((hHigh c hc).trans_le (le_of_not_gt h))
          ((hHigh c hc).trans_le (le_of_not_gt h')) he').1
    exact Prod.ext hu ht
  let T:Set (ℂ → ℂ):={Y∘D.φ}∪(fun p=>G p∘D.φ) '' I
  have hTD:∀f∈T,DifferentiableOn ℂ f B:=by
    intro f hf
    rcases hf with hf|⟨p,hp,rfl⟩
    · rw [mem_singleton_iff.1 hf];exact hY.differentiableOn.comp D.φd D.φb.mapsTo
    · exact (hGd p hp).comp D.φd D.φb.mapsTo
  have hTI:∀f∈T,∀g∈T,∀s∈B,f s=g s→f=g:=by
    intro f hf g hg s hs he
    have hc:D.φ s∈U:=D.φb.mapsTo hs
    rcases hf with hf|⟨p,hp,rfl⟩ <;> rcases hg with hg|⟨p',hp',rfl⟩
    · exact (mem_singleton_iff.1 hf).trans (mem_singleton_iff.1 hg).symm
    · rw [mem_singleton_iff.1 hf] at he
      change Y (D.φ s)=G p' (D.φ s) at he
      exact False.elim (hp'.2.1.ne' (by rw [←hGG p' hp' _ hc,←he,hYg _ hc]))
    · rw [mem_singleton_iff.1 hg] at he
      change G p (D.φ s)=Y (D.φ s) at he
      exact False.elim (hp.2.1.ne' (by rw [←hGG p hp _ hc,he,hYg _ hc]))
    · have hpEq:=hLabel p p' hp hp' _ hc he
      rw [hpEq]
  obtain ⟨M,hM⟩:=motion_of_marked_functions hTD hTI
  have hMY(c:ℂ)(hc:c∈U):M.H (D.ψ c) x=Y c:=by
    have h:=hM (Y∘D.φ) (Or.inl (mem_singleton _)) (D.ψ c) (D.ψb.mapsTo hc)
    simpa only [Function.comp_apply,D.φ0,hY0,D.left c hc] using h
  have hMG(p:ℂ × ℝ)(hp:p∈I)(c:ℂ)(hc:c∈U):M.H (D.ψ c) (G p a)=G p c:=by
    have h:=hM (G p∘D.φ) (Or.inr (mem_image_of_mem _ hp)) (D.ψ c) (D.ψb.mapsTo hc)
    simpa only [Function.comp_apply,D.φ0,D.left c hc] using h
  refine ⟨D,M,Y,hY,hY0,hYp,hMY,?_,?_⟩
  · intro u hu c hc t ht
    let p:ℂ × ℝ:=(u,t)
    have hp:p∈I:=⟨hu.1,ht,Or.inl hu⟩
    have h:=hMG p hp c hc
    by_cases hT:t<R
    · have he:G p a=DynamicalRays.rayPt χ a u t:=by
        change (if t<R then actualPeriodicRay d χ a u q t else DynamicalRays.rayPt χ a u t)=_
        rw [if_pos hT]
        unfold actualPeriodicRay
        rw [dif_pos ha.1]
      rw [he] at h
      simpa only [G,p,if_pos hT] using h
    · have hTc:greenPotential d c 0<t:=(hHigh c hc).trans_le (le_of_not_gt hT)
      have hE:=actualPeriodicRay_eq_high hd (globalChart d hd) hu.1 hq (hPer u hu) (hAllowed u hu c hc) hTc
      rw [hE]
      simpa only [G,p,if_neg hT] using h
  · intro u hu t ht c hc
    have hT:¬t<R:=not_lt_of_ge ht
    let p:ℂ × ℝ:=(u,t)
    have hp:p∈I:=⟨hu,hR.trans_le ht,Or.inr ht⟩
    simpa only [G,p,if_neg hT] using hMG p hp c hc

end GeneralMultibrot.ActualParameterPuzzleInitialMotion
