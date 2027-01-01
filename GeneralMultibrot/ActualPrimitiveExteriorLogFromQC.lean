/- The actual exterior round homeomorphism has one continuous
logarithm of its quotient by w, since a true orientation-preserving
QC round extension agrees on a high annulus. The logarithm is
obtained on the open logarithmic half-plane, the deck increment
is fixed by the real extension, and it descends using local
analytic logarithms (never principal-log continuity across its cut). -/
module
public import GeneralMultibrot.ActualAKLSGeneralPowerLift
public import GeneralMultibrot.CanonicalWinding
import GeneralMultibrot.UnboundedPLYLinearize
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualAKLSGeneralPowerLift
namespace GeneralMultibrot.ActualPrimitiveExteriorLogFromQC
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_exterior_log_from_high_extension
    {A Q:ℂ→ℂ}(hA:ContinuousOn A {w:ℂ|1<‖w‖})
    (hAN:∀w,1<‖w‖→A w≠0)
    (hQ:NoWanderingDomains.SensePreserving Q)(hQ0:Q 0=0)
    {r:ℝ}(hr:1<r)(hHigh:∀w,r≤‖w‖→A w=Q w):
    ∃L:ℂ→ℂ,ContinuousOn L {w:ℂ|1<‖w‖}∧
      ∀w,1<‖w‖→exp (L w)=A w/w:=by
  let H:={z:ℂ|0<z.re}
  let V:={w:ℂ|1<‖w‖}
  let T:ℂ:=2*(Real.pi:ℂ)*I
  have hTr:T.re=0:=by simp[T,mul_re]
  have hTe:exp T=1:=exp_two_pi_mul_I
  have hHo:IsOpen H:=continuous_re.isOpen_preimage _ isOpen_Ioi
  have hHc:Convex ℝ H:=(convex_Ioi 0).linear_preimage Complex.reLm
  have hH1:(1:ℂ)∈H:=by simp[H]
  have hMap:MapsTo exp H V:=fun z hz=>by
    change 1<‖exp z‖
    rw[norm_exp]
    exact Real.one_lt_exp_iff.mpr hz
  let F:=A∘exp
  have hFc:ContinuousOn F H:=hA.comp continuous_exp.continuousOn hMap
  obtain ⟨L,hL,hExp⟩:=Complex.exists_continuousOn_eqOn_exp_comp
    (hHc.isSimplyConnected ⟨1,hH1⟩) hHo hFc
    (by rintro ⟨z,hz,he⟩;exact hAN _ (hMap hz) he)
  have hLE(z:ℂ)(hz:z∈H):exp (L z)=A (exp z):=hExp hz
  obtain ⟨B,hB,hBE,hBPer⟩:=actual_homeomorph_log_winding hQ
  let B₀:ℂ→ℂ:=fun z=>B (0,z)
  have hBc:Continuous B₀:=hB.comp (continuous_const.prodMk continuous_id)
  have hB₀E(z:ℂ):exp (B₀ z)=Q (exp z):=by rw[show B₀ z=B (0,z) from rfl,hBE,zero_add,hQ0,sub_zero]
  have hB₀Per(z:ℂ):B₀ (z+T)-B₀ z=T:=hBPer 0 z
  let S:={z:ℂ|Real.log r<z.re}
  have hLogr:0<Real.log r:=Real.log_pos hr
  have hSub:S⊆H:=fun _ hz=>hLogr.trans hz
  have hSc:Convex ℝ S:=(convex_Ioi _).linear_preimage Complex.reLm
  let z₀:ℂ:=(Real.log r+1:ℝ)
  have hz₀:z₀∈S:=by change Real.log r<Real.log r+1;linarith
  have hShiftS:MapsTo (fun z:ℂ=>z+T) S S:=fun z hz=>by
    change Real.log r<(z+T).re
    rwa[add_re,hTr,add_zero]
  have hEq:∀z∈S,exp (L z)=exp (B₀ z):=by
    intro z hz
    rw[hLE _ (hSub hz),hB₀E,hHigh]
    rw[norm_exp,←Real.exp_log (zero_lt_one.trans hr)]
    exact Real.exp_le_exp.mpr hz.le
  have hP0:L (z₀+T)-L z₀=T:=by
    have he:=log_unique hSc.isPreconnected (hL.mono hSub) hBc.continuousOn hEq hz₀ (hShiftS hz₀)
    change L (z₀+T)-L z₀=B₀ (z₀+T)-B₀ z₀ at he
    exact he.trans (hB₀Per z₀)
  have hShift:MapsTo (fun z:ℂ=>z+T) H H:=fun z hz=>by
    change 0<(z+T).re
    rwa[add_re,hTr,add_zero]
  have hDeck(z:ℂ)(hz:z∈H):L (z+T)-L z=T:=by
    have he:=log_unique hHc.isPreconnected
      (hL.comp (continuous_id.add continuous_const).continuousOn hShift) hL
      (fun z hz=>by
        change exp (L (z+T)) = exp (L z)
        rw [hLE (z+T) (hShift hz),hLE z hz,exp_add,hTe,mul_one]) (hSub hz₀) hz
    change L (z+T)-L (z₀+T)=L z-L z₀ at he
    linear_combination he+hP0
  let l:ℂ→ℂ:=fun z=>if z∈H then L z-z else 0
  have hl:ContinuousOn l H:=(hL.sub continuousOn_id).congr fun z hz=>by simp[l,hz]
  have hlE(z:ℂ)(hz:z∈H):exp (l z)=A (exp z)/exp z:=by
    simp[l,hz,exp_sub,hLE z hz]
  have hlP:Function.Periodic l T:=by
    intro z
    have he:(z+T)∈H↔z∈H:=by simp [H,hTr]
    by_cases hz:z∈H
    · simp only[l,if_pos (he.2 hz),if_pos hz]
      linear_combination hDeck z hz
    · simp only[l,if_neg (fun hh=>hz (he.1 hh)),if_neg hz]
  have hFiber(a b:ℂ)(he:exp a=exp b):l a=l b:=by
    obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.1 he
    have heq:a=b+k • T:=by dsimp[T];rw[zsmul_eq_mul];linear_combination hk
    rw[heq]
    exact (hlP.zsmul k) b
  let q:ℂ→ℂ:=fun w=>l (log w)
  have hLogH(w:ℂ)(hw:w∈V):log w∈H:=by
    change 0<(log w).re
    rw[Complex.log_re]
    exact Real.log_pos hw
  have hqE(w:ℂ)(hw:w∈V):exp (q w)=A w/w:=by
    unfold q
    rw[hlE _ (hLogH w hw),exp_log (norm_pos_iff.1 (zero_lt_one.trans hw))]
  have hqC:ContinuousOn q V:=by
    intro w hw
    have hVo:IsOpen V:=isOpen_lt continuous_const continuous_norm
    obtain ⟨η,hη,hηV⟩:=Metric.mem_nhds_iff.1 (hVo.mem_nhds hw)
    obtain ⟨N,hNd,hNE⟩:=GeneralMultibrot.UnboundedPLYLin.exists_log isOpen_ball (convex_ball w η)
      ⟨w,mem_ball_self hη⟩ (f:=id) differentiableOn_id
      (fun z hz=>norm_pos_iff.1 (zero_lt_one.trans (hηV hz)))
    have hNH:MapsTo N (ball w η) H:=by
      intro z hz
      change 0<(N z).re
      have hh:=norm_exp (N z)
      rw[hNE _ hz] at hh
      apply Real.one_lt_exp_iff.mp
      exact hh ▸ hηV hz
    have hEq:EqOn (l∘N) q (ball w η):=by
      intro z hz
      change l (N z)=l (log z)
      exact hFiber _ _ ((hNE _ hz).trans (exp_log (norm_pos_iff.1 (zero_lt_one.trans (hηV hz)))).symm)
    have hqOn:ContinuousOn q (ball w η):=(hl.comp hNd.continuousOn hNH).congr
      (fun z hz=>(hEq hz).symm)
    exact (hqOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hη))).continuousWithinAt
  exact ⟨q,hqC,hqE⟩
end GeneralMultibrot.ActualPrimitiveExteriorLogFromQC
