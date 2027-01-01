/- Actual quantitative marked low-band comparison. The QC strip maps
are those obtained by degree-normalizing the actual corrected return
and its inverse. The analytic end inclusion is the literal
intermediate physical collar chart. The constants are independent of
the absolute period and of the total annulus heights. -/
module
public import GeneralMultibrot.ActualPrimitiveSmallQCStripUniform
public import GeneralMultibrot.ActualPrimitiveLowBandNumerics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
open GeneralMultibrot.ActualPrimitiveSmallQCStripUniform
open GeneralMultibrot.ActualPrimitiveLowBandNumerics
open GeneralMultibrot.ActualPrimitiveStripGain
namespace GeneralMultibrot.ActualPrimitiveQCLowBandGain
set_option maxHeartbeats 3200000

/-- The normalized inverse map on the outer low band lands in the
literal lower half of every phase annulus. The critical phase has
a uniform positive gain below the chosen target level. The forward
map carries one fixed positive inner analytic band into the same
pulled-back collar. -/
theorem actual_QC_low_band_gain {d:ℕ}(hd:2≤d){ν:ℝ}(hν:0<ν):
    ∃s γ t δ:ℝ,0<s∧0<γ∧γ<s∧0<t∧t<s/(d:ℝ)∧0<δ∧s<ν/8∧
      ∀{h k b K:ℝ}{m:ℕ},ν≤h→0<b→0<m→m≤d→1≤K→K≤1+δ→
      h/((m:ℝ)*K)≤k→k≤K*h/(m:ℝ)→
      ∀{R T J:ℂ→ℂ}{e:ℤ},(e=1∨e=-1)→
      QCStripMap (h/(m:ℝ)) k ((K-1)/(K+1)) R e→
      QCStripMap k (h/(m:ℝ)) ((K-1)/(K+1)) T e→
      (∀z∈verticalStrip (h/(m:ℝ)),T (R z)=z)→
      (∀z∈verticalStrip k,R (T z)=z)→
      EndMap J k→(∀z∈verticalStrip k,(J z).re<b)→
      e=1∧
      (∀z∈verticalStrip (h/(m:ℝ)),z.re≤s/(m:ℝ)→
        0<(J (R z)).re∧(J (R z)).re<b/2)∧
      (m=d→b=h→∀z∈verticalStrip (h/(m:ℝ)),z.re≤s/(m:ℝ)→
        (J (R z)).re≤s-γ)∧
      (∀z∈verticalStrip k,z.re<t→(T z).re<s/(m:ℝ)):=by
  obtain ⟨s,γ,t,a,ε,hs,hγ,hγs,ht,ht',ha,hε,hε1,hsmall,hNumeric⟩:=
    actual_primitive_low_band_numerics hd hν
  have hD:0<(d:ℝ):=by exact_mod_cast (by omega:0<d)
  have hν':0<ν/(2*(d:ℝ)):=div_pos hν (by positivity)
  obtain ⟨δ₀,hδ₀,hQC⟩:=actual_small_QC_strip_uniform hν' hs ha
  let δ:=min δ₀ ε
  have hδ:0<δ:=lt_min hδ₀ hε
  refine ⟨s,γ,t,δ,hs,hγ,hγs,ht,ht',hδ,hsmall,?_⟩
  intro h k b K m hh hb hm hmD hK hKδ hkl hku R T J e he AR AT hTR hRT H hTop
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hmD':(m:ℝ)≤d:=by exact_mod_cast hmD
  have hh0:0<h:=hν.trans_le hh
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hKε:K≤1+ε:=hKδ.trans (add_le_add_right (min_le_right _ _) _)
  have hK2:K≤2:=by linarith
  have hKδ₀:K≤1+δ₀:=hKδ.trans (add_le_add_right (min_le_left _ _) _)
  have hHK:ν/(2*(d:ℝ))≤h/(m:ℝ):=by
    apply (div_le_div_iff₀ (by positivity) hmR).2
    nlinarith[mul_le_mul_of_nonneg_left hmD' hν.le,mul_le_mul_of_nonneg_right hh hD.le]
  have hKK:ν/(2*(d:ℝ))≤k:=by
    apply le_trans _ hkl
    apply (div_le_div_iff₀ (by positivity) (mul_pos hmR hK0)).2
    have hMK:(m:ℝ)*K≤(d:ℝ)*2:=mul_le_mul hmD' hK2 hK0.le hD.le
    nlinarith[mul_le_mul_of_nonneg_left hMK hν.le,mul_le_mul_of_nonneg_right hh hD.le]
  have hk:0<k:=hν'.trans_le hKK
  obtain ⟨he1,hR⟩:=hQC hHK hk hK hKδ₀ he AR AT hTR hRT
  obtain ⟨_,hT⟩:=hQC hKK (div_pos hh0 hmR) hK hKδ₀ he AT AR hRT hTR
  exact ⟨he1,hNumeric hh hb hm hmD hK hKε hkl hku AR.maps AT.maps hR hT H hTop⟩

end GeneralMultibrot.ActualPrimitiveQCLowBandGain
