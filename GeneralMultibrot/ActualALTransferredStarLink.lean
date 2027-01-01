/- S5 four actual star-side marks transferred topologically to the
SAME analytic source global cover. The embedded disk map need
only be continuous and injective. Actual full finite ideal
limits and circular alternation give the real linked order and
analytic source width product, without QC width comparison. -/
module
public import GeneralMultibrot.ActualALTopologicalLinkedLift
public import GeneralMultibrot.ActualStarFourGlobalWidths

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualGlobalFlowerLineOrder GeneralMultibrot.ActualGlobalFlowerWidth
open GeneralMultibrot.ActualDiskInclusionAlternation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDiskRectangleExistence
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.SatelliteTwoCoords (chi cay)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

/-- The actual source disk embedding of the selected model star
is a topological lift. At each of the four original model ideal
marks the chosen target source cover limit is exact. Circular
alternation then gives the REAL linked entire source end lines.
Each source pair is the aligned original model pair via hSq. -/
theorem actual_AL_transfer_four_star_linked_widths {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{F:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) F (h i) (k i))
    (base:ι)(hE:InjOn (E base).T (S (h base)))
    (L:ℂ→ℂ)(hLc:ContinuousOn L disk)(hLm:MapsTo L disk (S (h base)))(hLi:InjOn L disk)
    (e:Fin 4→ι)(he:Injective e){T R:Fin 4→ℂ→ℂ}
    (W:∀i:Fin 4,Lift (P (e i)) (P base) (h (e i)) (h base) (T i) (R i))
    (v:Fin 4→ℝ)(j:Fin 4→ℂ)
    (hLim:∀i:Fin 4,Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (j i))
      (𝓝 (chi (hpEndMark H (W i) (v i):ℂ))))
    (hOrder:∃a b c d:ℝ,phaseAngle a=j 0∧phaseAngle b=j 1∧phaseAngle c=j 2∧phaseAngle d=j 3∧
      a<b∧a<c∧a<d∧b<a+1∧c<a+1∧d<a+1∧((b<c∧c<d)∨(d<c∧c<b))):
    ∃U V:Fin 4→ℂ→ℂ,∃W':∀i:Fin 4,Lift (Q (e i)) (Q base) (k (e i)) (k base) (U i) (V i),
      (∀i z,z∈S (h (e i))→U i ((E (e i)).T z)=(E base).T (T i z))∧
      (∀i:Fin 4,Tendsto (chi ∘ se (k base) ∘ (E base).T ∘ L) (𝓝[disk] (j i))
        (𝓝 (chi (hpEndMark K (W' i) ((E (e i)).b (v i)):ℂ))))∧
      RealLinked (hpEndMark K (W' 0) ((E (e 0)).b (v 0))) (hpEndMark K (W' 2) ((E (e 2)).b (v 2)))
        (hpEndMark K (W' 1) ((E (e 1)).b (v 1))) (hpEndMark K (W' 3) ((E (e 3)).b (v 3)))∧
      ∀(A:Rec (global_pair_arc K (W' 0) (W' 2) (he.ne (by decide:(0:Fin 4)≠2))))
        (B:Rec (global_pair_arc K (W' 1) (W' 3) (he.ne (by decide:(1:Fin 4)≠3)))),A.W*B.W≤1:=by
  classical
  choose U V W' hSq using fun i:Fin 4=>actual_AL_topological_any_lift_square H K E (W i)
  let m:=fun i:Fin 4=>hpEndMark K (W' i) ((E (e i)).b (v i))
  let n:=fun i:Fin 4=>chi (m i:ℂ)
  let G:=chi ∘ se (k base) ∘ (E base).T ∘ L
  have hC:ContinuousOn ((E base).T ∘ L) disk:=(E base).cont.comp hLc hLm
  have hMap:MapsTo ((E base).T ∘ L) disk (S (k base)):=(E base).maps.comp hLm
  have hH:MapsTo (se (k base) ∘ (E base).T ∘ L) disk upperHP:=(se_maps (K.pos base)).comp hMap
  have hGc:ContinuousOn G disk:=SatelliteTwoCoords.chi_diff.continuousOn.comp
    ((show Differentiable ℂ (se (k base)) from se_diff (k base)).continuous.continuousOn.comp hC hMap) hH
  have hGm:MapsTo G disk disk:=fun z hz=>SatelliteTwoCoords.chi_mem (hH hz)
  have hGi:InjOn G disk:=by
    intro z hz w hw hEq
    have h1:=SatelliteTwoCoords.chi_inj (hH hz) (hH hw) hEq
    change se (k base) ((E base).T (L z))=se (k base) ((E base).T (L w)) at h1
    have h2: (E base).T (L z)=(E base).T (L w):=by
      have hz' : (E base).T (L z) ∈ S (k base) := hMap hz
      have hw' : (E base).T (L w) ∈ S (k base) := hMap hw
      rw [←sl_se (K.pos base) hz',←sl_se (K.pos base) hw',h1]
    exact hLi hz hw (hE (hLm hz) (hLm hw) h2)
  have hNewLim(i:Fin 4):Tendsto G (𝓝[disk] (j i)) (𝓝 (n i)):=by
    let x:=hpEndMark H (W i) (v i)
    have hChic:ContinuousAt cay (chi (x:ℂ)):=by
      unfold cay
      fun_prop (disch:=exact sub_ne_zero.2 (chi_real_ne_one x).symm)
    have hHP₀:=hChic.tendsto.comp (hLim i)
    rw [cay_chi_real] at hHP₀
    have hHP:Tendsto (se (h base) ∘ L) (𝓝[disk] (j i)) (𝓝[upperHP] (x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · refine hHP₀.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact SatelliteTwoCoords.cay_chi (se_maps (H.pos base) (hLm hz))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact se_maps (H.pos base) (hLm hz)
    have hNewHP: Tendsto (se (k base) ∘ (E base).T ∘ L) (𝓝[disk] (j i)) (𝓝 (m i:ℂ)):=by
      refine ((actual_AL_transferred_HP_mark_limit H K E (W i) (W' i) (hSq i) (v i)).comp hHP).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change se (k base) ((E base).T (sl (h base) (se (h base) (L z))))=se (k base) ((E base).T (L z))
      rw [sl_se (H.pos base) (hLm hz)]
    have hChi:ContinuousAt chi (m i:ℂ):=by unfold chi;fun_prop (disch:=exact real_add_I_ne (m i))
    exact hChi.tendsto.comp hNewHP
  have hNorm(i:Fin 4):‖n i‖=1:=chi_real_norm _
  have hRne {i j:Fin 4}(hij:i≠j):m i≠m j:=by
    intro hEq
    have hi:m i∈wholeLine K (W' i):=mem_range_self ((E (e i)).b (v i))
    have hj:m j∈wholeLine K (W' j):=mem_range_self ((E (e j)).b (v j))
    exact disjoint_left.1 (distinct_wholeLines_disjoint K (W' i) (W' j) (he.ne hij)) hi (by rw [hEq];exact hj)
  have hNe {i j:Fin 4}(hij:i≠j):n i≠n j:=fun hh=>hRne hij (chi_real_injective hh)
  have hn01:=hNe (by decide:(0:Fin 4)≠1)
  have hn02:=hNe (by decide:(0:Fin 4)≠2)
  have hn03:=hNe (by decide:(0:Fin 4)≠3)
  have hn12:=hNe (by decide:(1:Fin 4)≠2)
  have hn13:=hNe (by decide:(1:Fin 4)≠3)
  have hn23:=hNe (by decide:(2:Fin 4)≠3)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hb1,hc1,hd1,hO⟩:=hOrder
  have hLa:Tendsto G (𝓝[disk] (phaseAngle a)) (𝓝 (n 0)):=ha.symm ▸ hNewLim 0
  have hLb:Tendsto G (𝓝[disk] (phaseAngle b)) (𝓝 (n 1)):=hb.symm ▸ hNewLim 1
  have hLc':Tendsto G (𝓝[disk] (phaseAngle c)) (𝓝 (n 2)):=hc.symm ▸ hNewLim 2
  have hLd:Tendsto G (𝓝[disk] (phaseAngle d)) (𝓝 (n 3)):=hd.symm ▸ hNewLim 3
  have hTarget:∃α β γ δ:ℝ,phaseAngle α=n 0∧phaseAngle β=n 1∧phaseAngle γ=n 2∧phaseAngle δ=n 3∧
      α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧((β<γ∧γ<δ)∨(δ<γ∧γ<β)):=by
    rcases hO with ⟨hbc,hcd⟩|⟨hdc,hcb⟩
    · exact actual_inclusion_preserves_alternation hGc hGm hGi hab hbc hcd hd1
        (hNorm 0) (hNorm 1) (hNorm 2) (hNorm 3) hn01 hn02 hn03 hn12 hn13 hn23 hLa hLb hLc' hLd
    · obtain ⟨α,δ,γ,β,hα,hδ,hγ,hβ,hαδ,hαγ,hαβ,hδ1,hγ1,hβ1,hO⟩:=
        actual_inclusion_preserves_alternation hGc hGm hGi had hdc hcb hb1
          (hNorm 0) (hNorm 3) (hNorm 2) (hNorm 1) hn03 hn02 hn01 hn23.symm hn13.symm hn12.symm hLa hLd hLc' hLb
      exact ⟨α,β,γ,δ,hα,hβ,hγ,hδ,hαβ,hαγ,hαδ,hβ1,hγ1,hδ1,hO.symm⟩
  have hh01:=hRne (by decide:(0:Fin 4)≠1)
  have hh02:=hRne (by decide:(0:Fin 4)≠2)
  have hh03:=hRne (by decide:(0:Fin 4)≠3)
  have hh12:=hRne (by decide:(1:Fin 4)≠2)
  have hh13:=hRne (by decide:(1:Fin 4)≠3)
  have hh23:=hRne (by decide:(2:Fin 4)≠3)
  have hReal:RealLinked (m 0) (m 2) (m 1) (m 3):=
    real_linked_of_actual_circle hh02 hh01 hh03 hh12.symm hh23 hh13 hTarget
  refine ⟨U,V,W',hSq,hNewLim,hReal,?_⟩
  intro A B
  exact actual_linked_whole_flower_widths K (W' 0) (W' 1) (W' 2) (W' 3)
    (he.ne (by decide:(0:Fin 4)≠1)) (he.ne (by decide:(0:Fin 4)≠2))
    (he.ne (by decide:(0:Fin 4)≠3)) (he.ne (by decide:(1:Fin 4)≠2))
    (he.ne (by decide:(1:Fin 4)≠3)) (he.ne (by decide:(2:Fin 4)≠3))
    ((E (e 0)).b (v 0)) ((E (e 1)).b (v 1)) ((E (e 2)).b (v 2)) ((E (e 3)).b (v 3)) hReal A B

end GeneralMultibrot.ActualALMeasuredSelection
