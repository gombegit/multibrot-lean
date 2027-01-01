/-  Exact ambient-to-piece correction. The finite thick core is
mapped by the genuine ambient near-identity homeomorphism. Its
inner/outer tails are replaced by the LITERAL annular coordinate
maps. All overlap equalities are pointwise on open bands. -/
module
public import GeneralMultibrot.ActualB14PieceQcAmbientDiskImage
public import GeneralMultibrot.ActualB14PieceQcRelativeMaps
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3500000

structure RoundAtlas (ι:Type*)(r:ℝ) where
  A:ℂ≃ₜℂ
  B:ι→ℂ≃ₜℂ
  nest:∀i z,‖B i z‖<r→‖A z‖≤1/r
  sib:∀i j,i≠j→∀z,‖B i z‖<r → r≤‖B j z‖
  dA:DifferentiableOn ℂ A.symm (pieAnn r)
  dB:∀i,DifferentiableOn ℂ (B i).symm (pieAnn r)

variable {ι:Type*}[Fintype ι]{r ρ:ℝ}(P Q:RoundAtlas ι r)

def patchOuter (z:ℂ):ℂ:=Q.A.symm (P.A z)
def patchInner (i:ι)(z:ℂ):ℂ:=(Q.B i).symm (P.B i z)

def roundPatch (H:ℂ≃ₜℂ)(z:ℂ):ℂ:=by
  classical
  exact if 1<‖P.A z‖ then patchOuter P Q z
    else if h:∃i:ι,‖P.B i z‖<1 then patchInner P Q (Classical.choose h) z else H z

private theorem inv_lt_one_of_one_lt {ν:ℝ}(hν:1<ν):1/ν<1:=by
  rw[div_lt_iff₀ (zero_lt_one.trans hν)];simpa

theorem roundPatch_outer (H:ℂ≃ₜℂ){z:ℂ}(hz:1<‖P.A z‖):
    roundPatch P Q H z=patchOuter P Q z:=by rw[roundPatch,if_pos hz]

theorem roundPatch_inner (hr:1<r)(H:ℂ≃ₜℂ){z:ℂ}{i:ι}(hz:‖P.B i z‖<1):
    roundPatch P Q H z=patchInner P Q i z:=by
  have hA:¬1<‖P.A z‖:=not_lt_of_ge ((P.nest i z (hz.trans hr)).trans (inv_lt_one_of_one_lt hr).le)
  have h:∃j:ι,‖P.B j z‖<1:=⟨i,hz⟩
  have he:Classical.choose h=i:=by
    by_contra hn
    exact (not_lt_of_ge (P.sib (Classical.choose h) i hn z ((Classical.choose_spec h).trans hr))) (hz.trans hr)
  rw[roundPatch,if_neg hA,dif_pos h,he]

theorem roundPatch_core (H:ℂ≃ₜℂ){z:ℂ}(hA:‖P.A z‖≤1)(hB:∀i,1≤‖P.B i z‖):
    roundPatch P Q H z=H z:=by
  rw[roundPatch,if_neg (not_lt_of_ge hA),dif_neg (by simpa only[not_exists,not_lt] using hB)]

/-- The exact ambient band alignment in un-inverted physical
coordinates. It is imposed only on a central closed band. -/
def RoundBandAlignment (H:ℂ≃ₜℂ)(ρ:ℝ):Prop:=
  (∀z,1/ρ≤‖P.A z‖→‖P.A z‖≤ρ→H z=patchOuter P Q z)∧
  (∀i z,1/ρ≤‖P.B i z‖→‖P.B i z‖≤ρ→H z=patchInner P Q i z)

theorem roundBandAlignment_symm (H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ):
    RoundBandAlignment Q P H.symm ρ:=by
  constructor
  · intro z hz hz'
    let x:=P.A.symm (Q.A z)
    have hA:P.A x=Q.A z:=P.A.apply_symm_apply _
    have he:H x=z:=by rw[h.1 x (hA.symm ▸ hz) (hA.symm ▸ hz'),patchOuter,hA,Q.A.symm_apply_apply]
    change H.symm z=x
    rw[←he,H.symm_apply_apply]
  · intro i z hz hz'
    let x:=(P.B i).symm (Q.B i z)
    have hA:P.B i x=Q.B i z:=(P.B i).apply_symm_apply _
    have he:H x=z:=by rw[h.2 i x (hA.symm ▸ hz) (hA.symm ▸ hz'),patchInner,hA,(Q.B i).symm_apply_apply]
    change H.symm z=x
    rw[←he,H.symm_apply_apply]

theorem roundPatch_extended_core (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ){z:ℂ}
    (hA:‖P.A z‖≤ρ)(hB:∀i,1/ρ≤‖P.B i z‖):roundPatch P Q H z=H z:=by
  by_cases h₁:1<‖P.A z‖
  · rw[roundPatch_outer P Q H h₁]
    exact (h.1 _ ((inv_lt_one_of_one_lt hρ).le.trans h₁.le) hA).symm
  · by_cases hi:∃i,‖P.B i z‖<1
    · obtain ⟨i,hi⟩:=hi
      rw[roundPatch_inner P Q (hρ.trans hρr) H hi]
      exact (h.2 i z (hB i) (hi.trans hρ).le).symm
    · exact roundPatch_core P Q H (le_of_not_gt h₁) (by simpa only[not_exists,not_lt] using hi)

/-- A thick outer-open neighborhood carries exactly the chart
formula, including the overlap with the global ambient map. -/
theorem roundPatch_extended_outer (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ)
    {z:ℂ}(hz:1/ρ<‖P.A z‖):roundPatch P Q H z=patchOuter P Q z:=by
  by_cases hA:1<‖P.A z‖
  · exact roundPatch_outer P Q H hA
  · have hB:∀i,1≤‖P.B i z‖:=by
      intro i;by_contra hn
      have he:=P.nest i z ((not_le.1 hn).trans (hρ.trans hρr))
      have hk:1/r<1/ρ:=one_div_lt_one_div_of_lt (zero_lt_one.trans hρ) hρr
      linarith
    rw[roundPatch_core P Q H (le_of_not_gt hA) hB]
    exact h.1 _ hz.le ((le_of_not_gt hA).trans hρ.le)

theorem roundPatch_extended_inner (hρ:1<ρ)(hρr:ρ<r)(H:ℂ≃ₜℂ)(h:RoundBandAlignment P Q H ρ)
    {z:ℂ}{i:ι}(hz:‖P.B i z‖<ρ):roundPatch P Q H z=patchInner P Q i z:=by
  by_cases hB:‖P.B i z‖<1
  · exact roundPatch_inner P Q (hρ.trans hρr) H hB
  · have hA:‖P.A z‖≤1:=(P.nest i z (hz.trans hρr)).trans (inv_lt_one_of_one_lt (hρ.trans hρr)).le
    have hBs:∀j,1≤‖P.B j z‖:=by
      intro j
      by_cases he:j=i
      · subst j;exact le_of_not_gt hB
      · exact (hρ.trans hρr).le.trans (P.sib i j (Ne.symm he) z (hz.trans hρr))
    rw[roundPatch_core P Q H hA hBs]
    exact h.2 i z ((inv_lt_one_of_one_lt hρ).le.trans (le_of_not_gt hB)) hz.le

end GeneralMultibrot.ActualB14PieceQc
