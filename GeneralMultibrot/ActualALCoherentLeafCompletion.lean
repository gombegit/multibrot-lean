/- True completion of the positive-time source leaf in the actual
filled domain, only after terminal compact escape is excluded. The
same source and target completed path project at ALL parameters,
not just the open interval and not up to homotopy.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALCoherentCuspMask
public import GeneralMultibrot.CanonicalActualPartialLiftLanding

@[expose] public section
open Set Topology Filter Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1700000

/-- Equality of the two actual completed continuous curves follows
from their equality on the literal positive-time parameters. -/
theorem actual_AL_closed_unit_path_eq {f g:I→ℂ}(hf:Continuous f)(hg:Continuous g)
    (h:EqOn f g (Ioo (0:I) 1)):∀t:I,f t=g t:=by
  have hI:((↑):I→ℝ) '' Ioo (0:I) 1=Ioo (0:ℝ) 1:=by
    ext u;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht.1,ht.2⟩
    · intro hu
      exact ⟨⟨u,hu.1.le,hu.2.le⟩,hu,rfl⟩
  intro t
  have ht:t∈closure (Ioo (0:I) 1):=by
    rw [closure_subtype,hI,closure_Ioo (show (0:ℝ)≠1 by norm_num)]
    exact t.property
  exact closure_minimal (show Ioo (0:I) 1⊆{u:I|f u=g u} from h)
    (isClosed_eq hf hg) ht

variable {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (J:NestedInclusion A B){X:ℝ}{q:ℂ→ℂ}{F₀ F₁:Set ℂ}

theorem actual_AL_complete_marked_leaf
    (L:MarkedInitialLift X q J.G A.D)(hF₀:F₀⊆K')(hF₁:F₁⊆K')
    (hFc:IsCompact F₀){x:ℝ}{p r:ℂ}
    (hp:Tendsto (fun t:ℝ=>L.endpoint (linePt x t)) (𝓝[>] 0) (𝓝 p))
    (hr:Tendsto (fun t:ℝ=>L.endpoint (linePt x t)) (𝓝[<] 1) (𝓝 r))
    (hStart:Tendsto (fun t:ℝ=>L.endpoint (linePt x t)) (𝓝[>] 0) (𝓝ˢ (A.H '' F₀)))
    (hRoof:r∈A.D)
    (hGood:∀t∈Ioo (0:ℝ) 1,linePt x t∈L.Good)
    (β:C(I,ℂ))(hβ0:β 0∈B.H '' F₀)(hβ1:β 1∈B.H '' F₁)
    (hβ:∀t∈Ioo (0:I) 1,β t=q (linePt x (t:ℝ))):
    ∃γ:Path p r,(∀t,γ t∈A.D)∧p∈A.H '' F₀∧r∈A.H '' F₁∧
      (∀t∈Ioo (0:I) 1,γ t=L.endpoint (linePt x (t:ℝ)))∧∀t:I,J.G (γ t)=β t:=by
  have hpF:p∈A.H '' F₀:=actual_compact_end_limit_mem (hFc.image A.H.continuous) hp hStart
  have hpD:p∈A.D:=J.AO ((image_mono (hF₀.trans J.KO)) hpF)
  let g:=fun t:ℝ=>L.endpoint (linePt x t)
  have hd:ContinuousOn g (Ioo (0:ℝ) 1):=
    L.actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp
      (linePt_continuous x).continuousOn hGood
  let γ:=Path.ofContinuousOnIoo one_pos hd hp hr
  have he:∀t∈Ioo (0:I) 1,γ t=g (t:ℝ):=by
    intro t ht
    simpa [γ,AffineMap.lineMap_apply_ring] using
      Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hd hp hr ht
  have hγ:∀t:I,γ t∈A.D:=by
    intro t
    by_cases h0:t=0
    · simpa [h0] using hpD
    by_cases h1:t=1
    · simpa [h1] using hRoof
    have ht:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),lt_of_le_of_ne t.2.2 h1⟩
    rw [he t ht]
    exact (L.endpoint_maps_eq (hGood _ ⟨ht.1,ht.2⟩)).1
  have hc:Continuous (J.G∘γ):=continuousOn_univ.mp
    (J.diff.continuousOn.comp γ.continuous.continuousOn (fun t _=>hγ t))
  have hEq:∀t:I,J.G (γ t)=β t:=actual_AL_closed_unit_path_eq hc β.continuous (by
    intro t ht
    change J.G (γ t)=β t
    rw [he t ht,hβ t ht]
    exact (L.endpoint_maps_eq (hGood _ ⟨ht.1,ht.2⟩)).2)
  have hrF:r∈A.H '' F₁:=by
    have hM:r∈A.D ∩ J.G⁻¹'(B.H '' F₁):=⟨hRoof,by
      have h1:=hEq 1
      rw [γ.target] at h1
      change J.G r∈B.H '' F₁
      rwa [h1]⟩
    exact J.earlier F₁ hF₁ ▸ hM
  exact ⟨γ,hγ,hpF,hrF,he,hEq⟩

end GeneralMultibrot.ActualALMeasuredSelection
