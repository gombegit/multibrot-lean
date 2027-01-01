/- Literal near-half of a proper two-ended reference, ending
at the OLD fixed divider. Its parameter is a continuous
piecewise affine map of I to [0,3/8], with exact matching
physical prefix and exact first half of the star connector. -/
module
public import GeneralMultibrot.ActualDLReferenceExactBothTails
@[expose] public section
open Set Function Topology Complex unitInterval Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

def nearReferenceParam (t:I):I:=
  ⟨min ((t:ℝ)/2) ((t:ℝ)/4+1/8),le_min (by linarith [t.2.1]) (by linarith [t.2.1]),
    (min_le_left _ _).trans (by linarith [t.2.2])⟩

theorem nearReferenceParam_continuous:Continuous nearReferenceParam:=
  ((continuous_subtype_val.div_const _).min ((continuous_subtype_val.div_const _).add continuous_const)).subtype_mk _

theorem nearReferenceParam_zero:nearReferenceParam 0=0:=Subtype.ext (by norm_num [nearReferenceParam])
theorem nearReferenceParam_one:nearReferenceParam 1=⟨3/8,by norm_num,by norm_num⟩:=Subtype.ext (by norm_num [nearReferenceParam])

theorem nearReferenceParam_pos (t:I)(ht:0<t):nearReferenceParam t∈Ioo (0:I) 1:=by
  have h0:0<(t:ℝ):=ht
  change 0<min ((t:ℝ)/2) ((t:ℝ)/4+1/8) ∧ min ((t:ℝ)/2) ((t:ℝ)/4+1/8)<1
  exact ⟨lt_min (by linarith) (by linarith),(min_le_left _ _).trans_lt (by linarith [t.2.2])⟩

/-- Exact literal physical near-reference path under the same
proper path projection, including the common divider. -/
theorem actual_H4_near_parameter_physical {p u v α:ℂ}(Λ:Path p u)(lp₀:Path u α)(lp₁:Path v α)
    {ζ:I → ℂ}{P:ℂ → ℂ}
    (hNear:∀t:I,0<t → P (ζ ⟨(t:ℝ)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩)=Λ t)
    (hMid:∀t:I,P (ζ ⟨((t:ℝ)+1)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩)=(lp₀.trans lp₁.symm) t):
    ∀t:I,0<t → P (ζ (nearReferenceParam t))=(Λ.trans lp₀) t:=by
  intro t ht
  have ht0:0<(t:ℝ):=ht
  rw [Path.trans_apply]
  split_ifs with h
  · let v:I:=⟨2*(t:ℝ),by linarith [t.2.1],by linarith⟩
    have hv:0<v:=by change 0<2*(t:ℝ);linarith
    have he:nearReferenceParam t=⟨(v:ℝ)/4,by constructor <;> linarith [v.2.1,v.2.2]⟩:=Subtype.ext (by
      dsimp [nearReferenceParam,v];rw [min_eq_left (by linarith)];ring)
    rw [he];exact hNear _ hv
  · let v:I:=⟨(t:ℝ)-1/2,by linarith,by linarith [t.2.2]⟩
    have he:nearReferenceParam t=⟨((v:ℝ)+1)/4,by constructor <;> linarith [v.2.1,v.2.2]⟩:=Subtype.ext (by
      dsimp [nearReferenceParam,v];rw [min_eq_right (by linarith [lt_of_not_ge h])];ring)
    rw [he,hMid,Path.trans_apply,dif_pos (by dsimp [v];linarith [t.2.2])]
    congr 1
    apply Subtype.ext
    dsimp [v]
    ring

/-- The true near reparameterization approaches the positive
real ideal lower limit with exactly the usual one-sided filter. -/
theorem actual_H4_near_parameter_tendsto:
    Tendsto (fun t:ℝ=>(nearReferenceParam (Set.projIcc 0 1 zero_le_one t):ℝ))
      (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  have he:(fun t:ℝ=>(nearReferenceParam (Set.projIcc 0 1 zero_le_one t):ℝ))=ᶠ[𝓝[>] (0:ℝ)] (fun t:ℝ=>t/2):=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with t ht
    rw [projIcc_of_mem _ (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,by linarith [ht.2]⟩)]
    change min (t/2) (t/4+1/8)=t/2
    exact min_eq_left (by linarith [ht.2])
  apply Tendsto.congr' he.symm ?_
  apply (actual_positive_scale_lower_nhds (show (0:ℝ)<1/2 by norm_num)).congr
  intro t;ring

end GeneralMultibrot.ActualDLRealAttachment
