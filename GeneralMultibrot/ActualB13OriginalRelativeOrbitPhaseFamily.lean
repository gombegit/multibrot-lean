/- The true common ORIGINAL characteristic ray of a paired
periodic divider gives the complete common global ray family
at every chosen original orbit residue, in particular
N(i+1)-1 for an N-return model. This is actual original rational
co-landing, with the entire common eventual phase envelope
derived from that periodic ray, not assumed. -/
module
public import GeneralMultibrot.ActualB13OriginalCompletePhaseMatch
public import GeneralMultibrot.ActualShortestPortraitSector
public import GeneralMultibrot.ActualOldStarMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_original_paired_relative_orbit_phase_family {d p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y u:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (hu:‖u‖=1)(hFix:u^(d^Q)=u)
    (hA:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a u) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b u) (𝓝[>]0) (𝓝 y))
    {ι:Type*}(t:ι→ℕ):
    let X:=range (fun i=>(criticalIter d a)^[t i] x)
    let Y:=range (fun i=>(criticalIter d b)^[t i] y)
    Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y∧
      Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d 0 Q∧
      Prod.fst '' actualRayLandingPairs hd b Y⊆eventualPhaseSet d 0 Q∧
      ∀i j,(criticalIter d a)^[t i] x=(criticalIter d a)^[t j] x↔
        (criticalIter d b)^[t i] y=(criticalIter d b)^[t j] y:=by
  intro X Y
  let u':ι→ℂ:=fun i=>u^(d^(t i))
  let x':ι→ℂ:=fun i=>(criticalIter d a)^[t i] x
  let y':ι→ℂ:=fun i=>(criticalIter d b)^[t i] y
  have huN(i:ι):‖u' i‖=1:=by simp[u',hu]
  have huP(i:ι):(u' i)^(d^Q)=u' i:=by
    dsimp[u']
    rw[←pow_mul,Nat.mul_comm,pow_mul,hFix]
  have huE(i:ι):u' i∈eventualPhaseSet d 0 Q:=⟨huN i,by simpa only[pow_zero,pow_one] using huP i⟩
  have hLA(i:ι):Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a (u' i)) (𝓝[>]0) (𝓝 (x' i)):=
    image_ray_lands hd (globalChart d hd) ha.1 hu (t i) hA
  have hLB(i:ι):Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b (u' i)) (𝓝[>]0) (𝓝 (y' i)):=
    image_ray_lands hd (globalChart d hd) hb.1 hu (t i) hB
  have hAllA(i:ι)(v:ℂ)(hv:‖v‖=1)
      (hL:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a v) (𝓝[>]0) (𝓝 (x' i))):
      v∈eventualPhaseSet d 0 Q:=by
    have hP:ExactPeriodicPoint d a (x' i) p:=exact_periodic_shift hx (t i)
    have hμ:cycleMultiplier d a (x' i) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hP.periodic)).ne')
    have hpv:=periodic_anchor_forces_every_landing_phase hd ha.1 hP hμ hQ (huN i) hv (hLA i) hL (huP i)
    exact ⟨hv,by simpa only[pow_zero,pow_one] using hpv⟩
  have hAllB(i:ι)(v:ℂ)(hv:‖v‖=1)
      (hL:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b v) (𝓝[>]0) (𝓝 (y' i))):
      v∈eventualPhaseSet d 0 Q:=by
    have hP:ExactPeriodicPoint d b (y' i) p:=exact_periodic_shift hy (t i)
    have hμ:cycleMultiplier d b (y' i) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 _ _ hP.periodic)).ne')
    have hpv:=periodic_anchor_forces_every_landing_phase hd hb.1 hP hμ hQ (huN i) hv (hLB i) hL (huP i)
    exact ⟨hv,by simpa only[pow_zero,pow_one] using hpv⟩
  obtain ⟨hEq,hVert⟩:=actual_original_complete_paired_ray_family hd hQ ha hb hCut x' y' u'
    huE hLA hLB hAllA hAllB
  refine ⟨hEq,?_,?_,hVert⟩
  · rintro v ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
    exact hAllA i w hw hL
  · rintro v ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
    exact hAllB i w hw hL

end GeneralMultibrot.ActualNormalizedFilledEnd
