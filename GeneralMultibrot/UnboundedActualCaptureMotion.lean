/- Exact finite-depth exterior ray and marked-point motion used by
the physical capture chain. Genuine holomorphic motions, no assumed
boundary motion or local connectivity. -/
module
public import GeneralMultibrot.ActualHyperbolicCycleRayMotion
public import GeneralMultibrot.UnboundedActualRayCapture
public import GeneralMultibrot.UnboundedMovingStepData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualMarkedMotionFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedActualCaptureMotion
set_option maxHeartbeats 1400000

/-- One motion simultaneously transports every genuinely marked
function, both finite-depth rays, and indeed all exterior points above
the specified potential. The marked families may use any type;
coincident labels must be identical functions. -/
theorem actual_all_marked_depth_motion {ι:Type*}{d:ℕ}(hd:2≤d)
    {c:ℂ → ℂ}(hc:DifferentiableOn ℂ c (ball 0 1))
    {v:ι → ℂ → ℂ}(hv:∀i,DifferentiableOn ℂ (v i) (ball 0 1))
    (hI:∀i j,∀s∈ball (0:ℂ) 1,v i s=v j s  →  v i=v j)
    (h:ℝ)(hV:∀i,∀s∈ball (0:ℂ) 1,greenPotential d (c s) (v i s)≤h)
    (hCrit:∀s∈ball (0:ℂ) 1,greenPotential d (c s) 0≤h):
    ∃ M:Motion,(∀i,∀s∈ball (0:ℂ) 1,M.H s (v i 0)=v i s)∧
      ∀s∈ball (0:ℂ) 1,∀ζ:ℂ,h<ζ.re  → 
        M.H s (logRay d hd (c 0) ζ)=logRay d hd (c s) ζ:=by
  let U:=ball (0:ℂ) 1
  let ray:=fun ζ:ℂ=>fun μ=>logRay d hd (c μ) ζ
  let T:Set (ℂ → ℂ):=range v∪(ray '' {ζ|h<ζ.re})
  have hRayDom:∀μ∈U,∀ζ:ℂ,h<ζ.re → greenPotential d (c μ) 0<ζ.re:=fun μ hμ ζ hζ=>(hCrit μ hμ).trans_lt hζ
  have hDiff:∀ f∈T,DifferentiableOn ℂ f U:=by
    intro f hf
    rcases hf with ⟨i,rfl⟩|⟨ζ,hζ,rfl⟩
    · exact hv i
    · exact logRay_differentiableOn hd isOpen_ball hc (differentiableOn_const ζ) (fun μ hμ=>hRayDom μ hμ ζ hζ)
  have hInj:∀f∈T,∀g∈T,∀μ∈U,f μ=g μ → f=g:=by
    intro f hf g hg μ hμ he
    rcases hf with ⟨i,rfl⟩|⟨ζ,hζ,rfl⟩ <;> rcases hg with ⟨j,rfl⟩|⟨ζ',hζ',rfl⟩
    · exact hI i j μ hμ he
    · have h1:=hV i μ hμ
      have h2:=logRay_potential hd (hRayDom μ hμ ζ' hζ')
      change v i μ=logRay d hd (c μ) ζ' at he
      rw [he,h2] at h1
      exact (not_le_of_gt hζ' h1).elim
    · have h1:=hV j μ hμ
      have h2:=logRay_potential hd (hRayDom μ hμ ζ hζ)
      change logRay d hd (c μ) ζ=v j μ at he
      rw [←he,h2] at h1
      exact (not_le_of_gt hζ h1).elim
    · have h1:=logRay_coordinate hd (hRayDom μ hμ ζ hζ)
      have h2:=logRay_coordinate hd (hRayDom μ hμ ζ' hζ')
      change logRay d hd (c μ) ζ=logRay d hd (c μ) ζ' at he
      rw [he,h2] at h1
      have hE:exp ζ=exp ζ':=h1.symm
      funext ν
      simp only [ray,logRay,hE]
  obtain ⟨M,hM⟩:=motion_of_marked_functions hDiff hInj
  exact ⟨M,fun i μ hμ=>hM _ (Or.inl ⟨i,rfl⟩) μ hμ,fun μ hμ ζ hζ=>hM _ (Or.inr ⟨ζ,hζ,rfl⟩) μ hμ⟩

end GeneralMultibrot.UnboundedActualCaptureMotion

open GeneralMultibrot.UnboundedMovingStepData GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualOrbitHighRayMotion
namespace GeneralMultibrot.UnboundedActualCaptureMotion

/-- Actual source marked finite-depth step. The finite positive critical
marks may be empty at the splitting center; all old and new periodic
marks are genuinely transported in either case. -/
theorem actual_track_capture_motion {ι:Type*}{d p k:ℕ}{c:ℂ → ℂ}{w:ι → ℂ → ℂ}{a:ℤ → ℂ → ℂ}
    (T:Track d k p c w a)
    (hWP:∀i,∀s∈ball (0:ℂ) 1,PeriodicPointOfPeriod d (c s) (w i s) (p*k))
    (hAP:∀i,∀s∈ball (0:ℂ) 1,PeriodicPointOfPeriod d (c s) (a i s) p)
    (Ncrit:ℕ)(D h:ℝ)(hh:0≤h)(hDepth:h<(d:ℝ)^(-D))
    (hDistinct:∀s∈ball (0:ℂ) 1,InjOn (fun l:ℕ=>criticalOrbit d (c s) l) (Icc 1 Ncrit))
    (hAvoidW:∀s∈ball (0:ℂ) 1,∀l∈Icc 1 Ncrit,∀i,criticalOrbit d (c s) l≠w i s)
    (hAvoidA:∀s∈ball (0:ℂ) 1,∀l∈Icc 1 Ncrit,∀i,criticalOrbit d (c s) l≠a i s)
    (hGreen:∀s∈ball (0:ℂ) 1,(d:ℝ)^Ncrit*greenPotential d (c s) 0≤h)
    (θ:Bool → ℝ):
    ∃ M:Motion,(∀s∈ball (0:ℂ) 1,∀i,M.H s (w i 0)=w i s)∧
      (∀s∈ball (0:ℂ) 1,∀i,M.H s (a i 0)=a i s)∧
      (∀s∈ball (0:ℂ) 1,∀l∈Icc 1 Ncrit,M.H s (criticalOrbit d (c 0) l)=criticalOrbit d (c s) l)∧
      ∀s∈ball (0:ℂ) 1,∀σ t,t≤D  → 
        M.H s (dynamicalDepthPoint d T.hd (c 0) (θ σ) t)=dynamicalDepthPoint d T.hd (c s) (θ σ) t:=by
  let v:Sum ι (Sum ℤ (Fin Ncrit)) → ℂ → ℂ:=fun i=>match i with
    |.inl j=>w j
    |.inr (.inl j)=>a j
    |.inr (.inr j)=>fun s=>criticalOrbit d (c s) ((j:ℕ)+1)
  have hVd:∀i,DifferentiableOn ℂ (v i) (ball 0 1):=by
    rintro (i|(j|j))
    · exact T.wD i
    · exact T.aD j
    · exact (differentiable_criticalOrbit d ((j:ℕ)+1)).comp_differentiableOn T.cD
  have hMem:∀j:Fin Ncrit,(j:ℕ)+1∈Icc 1 Ncrit:=fun j=>⟨by omega,by have:=j.2;omega⟩
  have hVinj:∀i j,∀s∈ball (0:ℂ) 1,v i s=v j s → v i=v j:=by
    rintro (i|(i|i)) (j|(j|j)) s hs he
    · exact T.wI i j s hs he
    · exact (T.wa i j s hs he).elim
    · exact (hAvoidW s hs _ (hMem j) i he.symm).elim
    · exact (T.wa j i s hs he.symm).elim
    · exact T.aI i j s hs he
    · exact (hAvoidA s hs _ (hMem j) i he.symm).elim
    · exact (hAvoidW s hs _ (hMem i) j he).elim
    · exact (hAvoidA s hs _ (hMem i) j he).elim
    · have hij:=hDistinct s hs (hMem i) (hMem j) he
      have hEq:i=j:=Fin.ext (by omega)
      rw [hEq]
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by have:=T.hd;omega)
  have hG:∀i,∀s∈ball (0:ℂ) 1,greenPotential d (c s) (v i s)≤h:=by
    rintro (i|(i|i)) s hs
    · change greenPotential d (c s) (w i s)≤h
      rw [greenPotential_zero_of_mem_filled T.hd (periodicPoint_bounded_orbit (hWP i s hs))]
      exact hh
    · change greenPotential d (c s) (a i s)≤h
      rw [greenPotential_zero_of_mem_filled T.hd (periodicPoint_bounded_orbit (hAP i s hs))]
      exact hh
    · change greenPotential d (c s) ((criticalIter d (c s))^[((i:ℕ)+1)] (0:ℂ))≤h
      rw [greenPotential_iterate d T.hd]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hdR (hMem i).2) (greenPotential_nonneg d T.hd (c s) 0)).trans (hGreen s hs)
  have hCrit:∀s∈ball (0:ℂ) 1,greenPotential d (c s) 0≤h:=
    fun s hs=>(le_mul_of_one_le_left (greenPotential_nonneg d T.hd (c s) 0) (one_le_pow₀ hdR)).trans (hGreen s hs)
  obtain ⟨M,hM,hRay⟩:=actual_all_marked_depth_motion T.hd T.cD hVd hVinj h hG hCrit
  refine ⟨M,fun s hs i=>hM (.inl i) s hs,fun s hs i=>hM (.inr (.inl i)) s hs,?_,?_⟩
  · intro s hs l hl
    have hl1:1≤l:=hl.1
    have hl2:l≤Ncrit:=hl.2
    let j:Fin Ncrit:=⟨l-1,by omega⟩
    have hj:(j:ℕ)+1=l:=by dsimp [j];omega
    simpa only [v,hj] using hM (.inr (.inr j)) s hs
  · intro s hs σ t ht
    have hH:h<(d:ℝ)^(-t):=hDepth.trans_le (Real.rpow_le_rpow_of_exponent_le hdR (by linarith))
    exact hRay s hs _ hH

end GeneralMultibrot.UnboundedActualCaptureMotion
