/-
Exact marker normalization of a literal degree-d peripheral return.
Every true marked source ray approaches one true physical ordinary
direction; all map into a single fixed marked direction. The two
reflected strip charts give the same normalized physical real
angle, and all d source marks exhaust the integer-level fiber.
-/
module
public import GeneralMultibrot.ActualDLMarkComplete
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
public import GeneralMultibrot.ActualSatelliteTwoSidedChild
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualDLSameSideOrdinaryDegree
open GeneralMultibrot.ActualDLMarkComplete GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualDLPhysicalMarkDegreeFiberChart
set_option maxHeartbeats 1500000

/-- Actual phase limit transport identifies the d distinct exclusion
marks with the complete degree-d ordinary boundary fiber. No
power law on physical angular lengths is assumed. -/
theorem actual_marked_ordinary_degree_fiber_chart {d:ℕ}(hd:2≤d)
    {K U V:Set ℂ}{φ θ P Q T F:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(hU:U⊆Kᶜ)
    (A:AF U (𝓝ˢ K) P h)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ Q k)
    (Tm:MapsTo T (S h) (S k))(Te:∀z∈S h,Q (T z)=F (P z))
    {b:ℝ→ℝ}(bc:Continuous b)(bm:StrictMono b)(bp:∀x,b (x+1)=b x+(d:ℝ))
    (Tlim:∀x:ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (p:Fin d→ℂ)(hpi:Injective p)(hpN:∀j,‖p j‖=1)(j₀:Fin d)
    (γ:Fin d→ℝ→ℂ)
    (hγ:∀j,∀ᶠ t in 𝓝[>] (0:ℝ),γ j t∈U)
    (hPh:∀j,Tendsto (θ∘γ j) (𝓝[>] 0) (𝓝 (p j)))
    (hTarget:∀j,Tendsto (θ∘F∘γ j) (𝓝[>] 0) (𝓝 (p j₀))):
    ∃g:ℝ→ℝ,∃x:Fin d→ℝ,Continuous g∧StrictMono g∧Surjective g∧g 0=0∧
      (∀u,g (u+1)=g u+(d:ℝ))∧Injective x∧(∀j,x j∈Ico (0:ℝ) 1)∧
      (∀j,p j=p j₀*exp ((-(2*Real.pi*x j):ℝ)*I))∧
      (∀j,∃v:ℤ,g (x j)=v)∧
      (∀u∈Ico (0:ℝ) 1,(∃v:ℤ,g u=v)↔u∈range x)∧
      ∃x₀:ℝ,∃s t:ℝ→ℝ,
        R.axisPhase x₀=p j₀∧Continuous s∧StrictMono s∧Surjective s∧s x₀=0∧(∀x,s (x+1)=s x+1)∧
        Continuous t∧StrictMono t∧Surjective t∧t (b x₀)=0∧(∀x,t (x+1)=t x+1)∧
        (∀x,R.axisPhase x=p j₀*exp ((-(2*Real.pi*s x):ℝ)*I))∧
        (∀x,R'.axisPhase x=p j₀*exp ((-(2*Real.pi*t x):ℝ)*I))∧(∀x,g (s x)=t (b x)):=by
  classical
  obtain ⟨x₀,hx₀⟩:=R.axisPhase_onto_sphere (hpN j₀)
  have hAnchor:R.axisPhase x₀=R'.axisPhase (b x₀):=
    hx₀.trans (actual_ray_intrinsic_mark_cover_transport (Y':=V) E E hU A R R' Tm Te Tlim
      x₀ (hγ j₀) (hx₀.symm ▸ hPh j₀) (hTarget j₀))
  obtain ⟨s,t,g,hsc,hsm,hss,hs0,hsp,htc,htm,hts,ht0,htp,hPhaseS,hPhaseT,
    hgc,hgm,hgs,hg0,hgp,hComm⟩:=
    actual_common_ordinary_axis R R' (e:=(d:ℤ)) (by exact_mod_cast (show 0<d by omega)) bc bm
      (by simpa only[Int.cast_natCast] using bp) x₀ hAnchor
  have hPick(j:Fin d):∃u:ℝ,x₀≤u∧u<x₀+1∧R.axisPhase u=p j:=by
    obtain ⟨w,hw⟩:=R.axisPhase_onto_sphere (hpN j)
    obtain ⟨l,hl,hl'⟩:=normalize_angle_interval x₀ w
    refine ⟨w+(l:ℝ),hl,hl',?_⟩
    rw[R.axisPhase_period,hw]
  choose u hu using hPick
  let x:Fin d→ℝ:=fun j=>s (u j)
  have hxI(j:Fin d):x j∈Ico (0:ℝ) 1:=by
    have hh:=hsp x₀
    rw[hs0,zero_add] at hh
    exact ⟨hs0 ▸ hsm.monotone (hu j).1,hh ▸ hsm (hu j).2.1⟩
  have hpEq(j:Fin d):p j=p j₀*exp ((-(2*Real.pi*x j):ℝ)*I):=by
    rw[←(hu j).2.2,hPhaseS,hx₀]
  have hxi:Injective x:=by
    intro i j he
    exact hpi ((hpEq i).trans (he ▸ (hpEq j).symm))
  have htZ:∀v (j:ℤ),t (v+j)=t v+j:=by
    intro v j
    induction j using Int.induction_on with
    | zero=>simp
    | succ j ih=>push_cast at ih ⊢;rw[show v+((j:ℝ)+1)=v+(j:ℝ)+1 by ring,htp,ih];ring
    | pred j ih=>
      have e:=htp (v+(-j-1:ℤ))
      push_cast at e ih ⊢
      rw[show v+(-(j:ℝ)-1)+1=v+(-(j:ℝ)) by ring,ih] at e
      linarith
  have hZ(j:Fin d):∃v:ℤ,g (x j)=v:=by
    have h':p j₀=R'.axisPhase (b (u j)):=actual_ray_intrinsic_mark_cover_transport (Y':=V) E E hU A R R'
      Tm Te Tlim (u j) (hγ j) ((hu j).2.2.symm ▸ hPh j) (hTarget j)
    have he:R'.axisPhase (b x₀)=R'.axisPhase (b (u j)):=hAnchor.symm.trans (hx₀.trans h')
    obtain ⟨l,hl⟩:=R'.axisPhase_fibers.1 he
    exact ⟨l,by change g (s (u j))=l;rw[hComm,hl,htZ,ht0,zero_add]⟩
  have hgp':∀x:ℝ,g (x+1)=g x+(d:ℝ):=by simpa only[Int.cast_natCast] using hgp
  exact ⟨g,x,hgc,hgm,hgs,hg0,hgp',hxi,hxI,hpEq,hZ,
    actual_complete_integer_mark_fiber (by omega) hgm hg0 hgp' x hxI hxi hZ, x₀,s,t,hx₀,hsc,hsm,hss,hs0,hsp,
    htc,htm,hts,ht0,htp,(fun v=>hx₀ ▸ hPhaseS v),(fun v=>hx₀ ▸ hPhaseT v),hComm⟩

end GeneralMultibrot.ActualDLPhysicalMarkDegreeFiberChart
