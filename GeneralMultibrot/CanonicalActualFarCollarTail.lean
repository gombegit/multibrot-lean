/-
Private general-degree Multibrot AL6.6. A genuine lower ideal tail
in the second end's canonical strip transports to the exact FAR
ideal line of the SAME chosen nontrivial arc in the first strip.
This supplies the correct far collar for simultaneous-cut avoidance;
no change of cover sheet or prescribed boundary winding is allowed.
-/
module
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualFarCollarTail
set_option maxHeartbeats 1400000

/-- Exact same far line, with full positive time projection equality. -/
theorem actual_far_collar_tail {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){x:ℝ}{w:ℂ}
    (β:Path (x:ℂ) w)(hβ:∀t:I,0<t→β t∈S (h a.f)):
    ∃r∈a.J,∃α:Path ((r:ℂ)+h a.e*Complex.I) (a.T' w),
      ∀t:I,0<t→α t∈S (h a.e)∧P a.e (α t)=P a.f (β t):=by
  obtain ⟨r,_,_,hR,hr,_⟩:=actual_far_boundary_both H a
  let g:ℝ→ℂ:=β.extend
  have gm:MapsTo g (Ioo 0 1) (S (h a.f)):=by
    intro t ht;change β.extend t∈S (h a.f);rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hβ _ ht.1
  have hw:w∈S (h a.f):=by simpa using hβ 1 (by norm_num)
  have g0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S (h a.f)] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g,Path.extend_zero] using β.continuous_extend.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using gm ht
  have g1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] w):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g,Path.extend_one] using β.continuous_extend.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using gm ht
  have hc:ContinuousOn (a.T'∘g) (Ioo 0 1):=a.L.d'.continuousOn.comp β.continuous_extend.continuousOn gm
  have h0:Tendsto (a.T'∘g) (𝓝[>] (0:ℝ)) (𝓝 ((r x:ℂ)+h a.e*Complex.I)):=((hr x).mono_right nhdsWithin_le_nhds).comp g0
  have h1:Tendsto (a.T'∘g) (𝓝[<] (1:ℝ)) (𝓝 (a.T' w)):=(a.L.d'.continuousOn w hw).tendsto.comp g1
  let α:=Path.ofContinuousOnIoo one_pos hc h0 h1
  refine ⟨r x,hR (mem_univ x),α,?_⟩
  intro t ht
  have he:α t=a.T' (β t):=by
    rcases lt_or_eq_of_le t.2.2 with h|h
    · have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hc h0 h1 (show t∈Ioo (0:I) 1 from ⟨ht,h⟩)
      simpa [α,g,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.2] using he
    · have he':t=1:=Subtype.ext h;subst t;simp [α]
  rw [he]
  exact ⟨a.L.m' (hβ t ht),a.L.symm.c _ (hβ t ht)⟩

end GeneralMultibrot.CanonicalActualFarCollarTail
