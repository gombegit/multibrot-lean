/- Restrict an actual marked primitive universal end to the exact
embedded physical Jordan collar of height s. The resulting annular
coordinate has *that exact height*, not just a lower bound.
Boundary continuity and lifting prevent a lift from crossing the
physical outer contour. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralFunnel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPrimitiveCentralFunnel
namespace GeneralMultibrot.ActualPrimitiveExactFunnelHeight
set_option maxHeartbeats 2800000

theorem actual_funnel_restricted_exact_ring {K Y D:Set ℂ}
    {φ θ P:ℂ→ℂ}{h y:ℝ}(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(hy:0<y)(hyh:y<h)
    (hD:IsOpen D)(hKD:K⊆D)
    (hEx:P '' S y=D\K)
    (hFr:(fun t:ℝ=>P ((t:ℂ)+(y:ℂ)*I)) '' Icc 0 1=frontier D)
    (hFib:∀z∈S y,∀w∈S y,P z=P w→∃n:ℤ,w=z+n):
    ∃C:RingCoordinates D K,C.h=y:=by
  have hDY:D\K⊆Y:=by
    rw [←hEx]
    rintro _ ⟨z,hz,rfl⟩
    exact A.af.maps (S_mono hyh.le hz)
  have hMap:MapsTo P (S y) (D\K):=fun _ hz=>hEx ▸ mem_image_of_mem _ hz
  have hCoverLift:∀C:Set ℂ,IsOpen C→Convex ℝ C→∀g:ℂ→ℂ,DifferentiableOn ℂ g C→
      MapsTo g C (D\K)→∀v∈C,∀a∈S y,P a=g v→
      ∃G:ℂ→ℂ,DifferentiableOn ℂ G C∧MapsTo G C (S y)∧
        (∀w∈C,P (G w)=g w)∧G v=a:=by
    intro C hCo hCc g gd gm v hv a ha hPa
    obtain ⟨G,Gd,Gm,hPG,hGv⟩:=A.af.lift C hCo hCc g gd (fun z hz=>hDY (gm hz))
      v hv a (S_mono hyh.le ha) hPa
    refine ⟨G,Gd,?_,hPG,hGv⟩
    intro w hw
    refine ⟨(Gm hw).1,?_⟩
    by_contra! hBad
    have hG0:(G v).im<y:=by rw [hGv];exact ha.2
    obtain ⟨u,hu,he⟩:=hCc.isPreconnected.intermediate_value hv hw
      (continuous_im.comp_continuousOn Gd.continuousOn)
      (show y∈Icc (G v).im (G w).im from ⟨hG0.le,hBad⟩)
    have hPfr:P (G u)∈frontier D:=hFr ▸ physical_level_mem A.af (Gm hu) he
    exact (hD.frontier_eq ▸ hPfr).2 (hPG u hu ▸ (gm hu).1)
  have hAF:AF (D\K) (𝓝ˢ K) P y:=by
    refine ⟨hy,A.af.diff.mono (S_mono hyh.le),hMap,
      (fun z hz=>A.af.deriv_ne z (S_mono hyh.le hz)),
      (fun z hz=>A.af.period z (S_mono hyh.le hz)),?_,hCoverLift,?_,?_⟩
    · intro z hz
      have hmem:z∈P '' S y:=by rwa [hEx]
      exact hmem
    · intro O hO
      obtain ⟨ε,hε,hNear⟩:=A.af.low O hO
      exact ⟨ε,hε,fun z hz hzi=>hNear z (S_mono hyh.le hz) hzi⟩
    · exact ⟨y,hy,fun z hz w hw _ _ h=>hFib z hz w hw h⟩
  have hOn:∀t>0,∃O∈𝓝ˢ K,O∩(D\K)⊆P '' S (min t y):=by
    intro t ht
    obtain ⟨O,hO,hOsub⟩:=A.onto (min t y) (lt_min ht hy)
    refine ⟨O,hO,?_⟩
    intro z hz
    have hm:=hOsub ⟨hz.1,hDY hz.2⟩
    rwa [min_eq_left ((min_le_right t y).trans hyh.le)] at hm
  obtain ⟨l,ld,le,lp⟩:=A.log_mark
  have hChart:UniversalEnd (D\K) (𝓝ˢ K) θ P y:=
    ⟨hAF,hOn,l,ld.mono (S_mono hyh.le),fun z hz=>le z (S_mono hyh.le hz),
      fun z hz=>lp z (S_mono hyh.le hz)⟩
  exact ⟨⟨φ,θ,P,y,E,hChart,hFib⟩,rfl⟩

end GeneralMultibrot.ActualPrimitiveExactFunnelHeight
