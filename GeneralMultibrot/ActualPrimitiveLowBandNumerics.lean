/- Actual low-band numerical/analytic gain independent of the QC
extension construction. The input estimates concern the literal
degree-normalized inverse strip maps, not physical collar geometry. -/
module
public import GeneralMultibrot.ActualPrimitiveQCFunnelGain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveQCFunnelGain
open GeneralMultibrot.ActualPrimitiveStripGain
namespace GeneralMultibrot.ActualPrimitiveLowBandNumerics
set_option maxHeartbeats 3200000

theorem actual_primitive_low_band_numerics {d:ℕ}(hd:2≤d){ν:ℝ}(hν:0<ν):
    ∃s γ t a ε:ℝ,0<s∧0<γ∧γ<s∧0<t∧t<s/(d:ℝ)∧0<a∧0<ε∧ε≤1/4∧s<ν/8∧
      ∀{h k b K:ℝ}{m:ℕ},ν≤h→0<b→0<m→m≤d→1≤K→K≤1+ε→
      h/((m:ℝ)*K)≤k→k≤K*h/(m:ℝ)→
      ∀{R T J:ℂ→ℂ},
      MapsTo R (verticalStrip (h/(m:ℝ))) (verticalStrip k)→
      MapsTo T (verticalStrip k) (verticalStrip (h/(m:ℝ)))→
      (∀z∈verticalStrip (h/(m:ℝ)),z.re≤s→|(R z).re-z.re|<a)→
      (∀z∈verticalStrip k,z.re≤s→|(T z).re-z.re|<a)→
      EndMap J k→(∀z∈verticalStrip k,(J z).re<b)→
      (∀z∈verticalStrip (h/(m:ℝ)),z.re≤s/(m:ℝ)→
        0<(J (R z)).re∧(J (R z)).re<b/2)∧
      (m=d→b=h→∀z∈verticalStrip (h/(m:ℝ)),z.re≤s/(m:ℝ)→
        (J (R z)).re≤s-γ)∧
      (∀z∈verticalStrip k,z.re<t→(T z).re<s/(m:ℝ)):=by
  obtain ⟨s,γ,ε,hs,hγ,hγs,hε,hsmall,hGain⟩:=actual_primitive_QC_critical_gain hd hν
  have hD:0<(d:ℝ):=by exact_mod_cast (by omega:0<d)
  have hD1:1≤(d:ℝ):=by exact_mod_cast (by omega:1≤d)
  let t:=s/(4*(d:ℝ))
  let ε':=min ε (1/4:ℝ)
  let a:=min (ε'*s/(d:ℝ)) t
  have ht:0<t:=div_pos hs (by positivity)
  have ht':t<s/(d:ℝ):=by dsimp[t];apply div_lt_div_of_pos_left hs hD;linarith
  have hε':0<ε':=lt_min hε (by norm_num)
  have hε1:ε'≤1/4:=min_le_right _ _
  have ha:0<a:=lt_min (div_pos (mul_pos hε' hs) hD) ht
  have haε:a≤ε'*s/(d:ℝ):=min_le_left _ _
  have hat:a≤t:=min_le_right _ _
  refine ⟨s,γ,t,a,ε',hs,hγ,hγs,ht,ht',ha,hε',hε1,hsmall,?_⟩
  intro h k b K m hh hb hm hmD hK hKε hkl hku R T J AR AT hR hT H hTop
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by exact_mod_cast (by omega:1≤m)
  have hmD':(m:ℝ)≤d:=by exact_mod_cast hmD
  have hh0:0<h:=hν.trans_le hh
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hk:0<k:=(div_pos hh0 (mul_pos hmR hK0)).trans_le hkl
  have hsm:s/(m:ℝ)≤s:=div_le_self hs.le hm1
  have hEpsm:a≤ε'*s/(m:ℝ):=haε.trans (div_le_div_of_nonneg_left (by positivity) hmR hmD')
  have hRplus:∀z∈verticalStrip (h/(m:ℝ)),z.re≤s/(m:ℝ)→
      (R z).re≤(1+ε')*s/(m:ℝ):=by
    intro z hz hzs
    have hErr: (R z).re-z.re<a:=(abs_lt.1 (hR z hz (hzs.trans hsm))).2
    calc (R z).re≤z.re+a:=by linarith
      _≤s/(m:ℝ)+ε'*s/(m:ℝ):=add_le_add hzs hEpsm
      _=(1+ε')*s/(m:ℝ):=by ring
  refine ⟨?_,?_,?_⟩
  · intro z hz hzs
    have hRk:=AR hz
    have hRp:=hRplus z hz hzs
    have hHalf:(R z).re<k/2:=by
      have hNum:(1+ε')*s*K<h/2:=by
        have hεK:(1+ε')*K≤2:=by
          nlinarith[mul_le_mul_of_nonneg_left hKε (by linarith:0≤1+ε'),
            mul_nonneg hε'.le (sub_nonneg.mpr hε1)]
        have hN:=mul_le_mul_of_nonneg_right hεK hs.le
        nlinarith
      have hRk':(1+ε')*s/(m:ℝ)<k/2:=by
        have hhK:h≤((m:ℝ)*K)*k:=(div_le_iff₀ (mul_pos hmR hK0)).1 hkl |>.trans_eq (mul_comm _ _)
        have hHalf':(1+ε')*s*K<((m:ℝ)*K)*k/2:=hNum.trans_le (div_le_div_of_nonneg_right hhK (by norm_num))
        have hHalf'':(1+ε')*s<(m:ℝ)*k/2:=by
          apply lt_of_mul_lt_mul_right _ hK0.le
          rwa[show (m:ℝ)*k/2*K=((m:ℝ)*K)*k/2 by ring]
        exact (div_lt_iff₀ hmR).2 (by linarith)
      exact hRp.trans_lt hRk'
    refine ⟨H.pos _ hRk,(end_linear_upper H hTop hRk).trans_lt ?_⟩
    calc b/k*(R z).re<b/k*(k/2):=mul_lt_mul_of_pos_left hHalf (div_pos hb hk)
      _=b/2:=by field_simp
  · intro hmd hbh z hz hzs
    subst m;subst b
    have hLower:h/((d:ℝ)*(1+ε))≤k:=by
      apply le_trans _ hkl
      apply div_le_div_of_nonneg_left hh0.le (mul_pos hD hK0)
      gcongr
      exact hKε.trans (add_le_add_right (min_le_left _ _) _)
    have hUpper:k≤(1+ε)*h/(d:ℝ):=hku.trans (by
      gcongr
      exact hKε.trans (add_le_add_right (min_le_left _ _) _))
    have hRz:=AR hz
    exact hGain hh hLower hUpper H hTop _ hRz.1
      ((hRplus z hz hzs).trans (by gcongr;exact min_le_left _ _))
  · intro z hz hzt
    have hts:t≤s:=ht'.le.trans (div_le_self hs.le hD1)
    have hErr:(T z).re-z.re<a:=(abs_lt.1 (hT z hz (hzt.le.trans hts))).2
    have hTwo:t+t<s/(m:ℝ):=by
      have hEq:t+t=s/(2*(d:ℝ)):=by dsimp[t];ring
      rw[hEq]
      exact div_lt_div_of_pos_left hs hmR (by linarith)
    calc (T z).re<z.re+a:=by linarith
      _≤t+t:=add_le_add hzt.le hat
      _<s/(m:ℝ):=hTwo

end GeneralMultibrot.ActualPrimitiveLowBandNumerics
