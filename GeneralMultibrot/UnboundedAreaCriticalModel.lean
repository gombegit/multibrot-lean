/- Actual critical-point disk chart over an arbitrary complex
attracting multiplier, retaining the degree-d critical-radius
equation and true phase-disjointness. -/
module
public import GeneralMultibrot.UnboundedDelayBasinRatio
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.BasinBlaschkeReal GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.UnboundedDelayBasinRatio
namespace GeneralMultibrot.UnboundedAreaCriticalModel
set_option maxHeartbeats 1800000
structure Crit (d p:ℕ)(c:ℂ)(lam:ℝ) where
  g:ℂ → ℂ
  B:ℂ → ℂ
  u:ℂ
  hu:‖u‖<1
  gd:DifferentiableOn ℂ g (ball 0 1)
  gi:InjOn g (ball 0 1)
  gu:g u=0
  Bd:DifferentiableOn ℂ B (ball 0 1)
  Bm:MapsTo B (ball 0 1) (ball 0 1)
  B0:B 0=0
  Bu:‖B u‖=‖u‖^d
  mult:lam*(1-‖u‖^(2*d))=(d:ℝ)*‖u‖^(d-1)*(1-‖u‖^2)
  conj:∀w∈ball (0:ℂ) 1,orbitPoint d c (g w) p=g (B w)
  out:∀i:ℕ,¬(p∣i) → orbitPoint d c 0 i ∉ g '' ball 0 1

theorem actual_critical_model {d p:ℕ}(hd:2≤d){c z:ℂ}(hz:ExactPeriodicPoint d c z p)
    (hμ:‖cycleMultiplier d c z p‖<1):Nonempty (Crit d p c ‖cycleMultiplier d c z p‖):=by
  let μ:=cycleMultiplier d c z p
  obtain ⟨a,ha,haP,haM,hc,hPer,hMin⟩:=actual_attracting_criticalValue_period hd hz hμ
  have h0P:0<p:=hz.1
  let f:=criticalIter d c
  let U:=fatouComponent d c c
  let C:=fatouComponent d c 0
  let A:=f^[p-1]
  obtain ⟨h0,hA,I,hI,hIC,hIL,hIR⟩:=criticalValue_firstReturn_prefix hd hc h0P hPer hMin
  obtain ⟨D⟩:=fatou_basin_disc hd c a (connectedComponentIn_subset _ _ ha)
  have hUeq:fatouComponent d c c=fatouComponent d c a:=connectedComponentIn_eq ha
  let G:BasinDisc U a:=by
    change BasinDisc (fatouComponent d c c) a
    rw [hUeq]
    exact D
  obtain ⟨u,v,χ,hu,hv,hχ,hvC,huCrit,hvPow,hEq⟩:=actual_return_blaschke hd hc h0P hPer hMin ha haP.periodic.2 G
  let B:ℂ → ℂ:=fun w=>G.φ (f^[p] (G.ψ w))
  let g:ℂ → ℂ:=fun w=>A (G.ψ w)
  have hFm:MapsTo f^[p] U U:=by
    intro w hw
    change (criticalIter d c)^[p] w∈fatouComponent d c c
    rw [←hPer]
    exact mem_image_of_mem _ hw
  have hB:DifferentiableOn ℂ B (ball 0 1):=
    G.normφ.differentiableOn.comp ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
      (hFm.comp G.ψbij.mapsTo)
  have hBm:MapsTo B (ball 0 1) (ball 0 1):=G.normφ.mapsTo.comp (hFm.comp G.ψbij.mapsTo)
  have hB0:B 0=0:=by dsimp [B];rw [G.ψ0,show f^[p] a=a from haP.periodic.2,G.normφ.map_base]
  have hRel:∀ w∈ball (0:ℂ) 1,m v (B w)=χ*(m u w)^d:=by
    intro w hw
    have ha':‖-v‖<1:=by simpa
    have hD':χ*(m u w)^d∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hw)) (by omega)
    have hh:=m_inv ha' hD'
    simp only [neg_neg] at hh
    rw [show B w=m (-v) (χ*(m u w)^d) from hEq w hw]
    exact hh
  have hNorm:‖B u‖=‖u‖^d:=by
    have he:=hRel u (mem_ball_zero_iff.2 hu)
    rw [m_self,zero_pow (by omega:d≠0),mul_zero] at he
    have hvE:B u=v:=m_inj hv (hBm (mem_ball_zero_iff.2 hu)) (mem_ball_zero_iff.2 hv) (he.trans (m_self v).symm)
    rw [hvE]
    simpa [norm_mul,norm_pow,hχ] using congrArg norm hvPow
  have hBM:=blaschke_multiplier_norm hd hu hv hχ hvPow hB hB0 hRel
  have hD:deriv B 0=μ:=by
    rw [show B=G.φ ∘ f^[p] ∘ G.ψ from rfl,chart_multiplier (fatouComponent_isOpen _ _ _) G (iterate_holo d c p).differentiableOn haP.periodic.2,
      deriv_iterate_eq_cycleMultiplier,haM]
  rw [hD,mul_comm] at hBM
  have hg:DifferentiableOn ℂ g (ball 0 1):=(iterate_holo d c (p-1)).differentiableOn.comp G.ψholo (mapsTo_univ _ _)
  have hgi:InjOn g (ball 0 1):=hA.injOn.comp G.ψbij.injOn G.ψbij.mapsTo
  have hg0:g u=0:=huCrit
  have hConj:∀ w∈ball (0:ℂ) 1,orbitPoint d c (g w) p=g (B w):=by
    intro w hw
    change f^[p] (f^[p-1] (G.ψ w))=f^[p-1] (G.ψ (B w))
    rw [show G.ψ (B w)=f^[p] (G.ψ w) from G.inv.2 (hFm (G.ψbij.mapsTo hw)),←iterate_add_apply,←iterate_add_apply,add_comm]
  have hOut:∀ i:ℕ,¬ (p ∣ i) → orbitPoint d c 0 i∉g '' ball 0 1:=by
    intro i hi
    rintro ⟨w,hw,hew⟩
    have hCi:orbitPoint d c 0 i∈C:=hew ▸ hA.mapsTo (G.ψbij.mapsTo hw)
    have hf0:f 0=c:=by simp [f,criticalIter,zero_pow (by omega:d≠0)]
    have hCU:f '' C=U:=by
      change (criticalIter d c) '' fatouComponent d c 0=fatouComponent d c c
      rw [image_fatouComponent hd h0]
      exact congrArg (fatouComponent d c) hf0
    have hFic:f^[i] c=f (orbitPoint d c 0 i):=by
      calc
        _=f^[i] (f 0):=congrArg (f^[i]) hf0.symm
        _=f (f^[i] 0):=by rw [←iterate_succ_apply,iterate_succ_apply']
        _=_:=rfl
    have hUic:f^[i] c∈U:=by rw [hFic,←hCU];exact mem_image_of_mem _ hCi
    have hFam:f^[i] '' U=fatouComponent d c (f^[i] c):=iterate_image_fatouComponent hd hc i
    have hFamEq:fatouComponent d c (f^[i] c)=U:=(connectedComponentIn_eq hUic).symm
    rw [hFamEq] at hFam
    have hPer' : f^[p] '' U=U:=hPer
    have hImg:∀j:ℕ,f^[p*j] '' U=U:=by
      intro j;induction j with
      | zero=>simp
      | succ j ih=>rw [Nat.mul_succ,Function.iterate_add,image_comp,hPer',ih]
    have hResid:f^[(i % p)] '' U=U:=by
      have h:=hFam
      rw [←Nat.mod_add_div i p,Function.iterate_add,image_comp,hImg] at h
      exact h
    have hmPos : 0 < (i % p) :=Nat.pos_of_ne_zero (fun he=>hi (Nat.dvd_of_mod_eq_zero he))
    exact hMin _ hmPos (Nat.mod_lt _ h0P) hResid
  exact ⟨⟨g,B,u,hu,hg,hgi,hg0,hB,hBm,hB0,hNorm,hBM,hConj,hOut⟩⟩

namespace Crit
variable {d p:ℕ}{c:ℂ}{lam:ℝ}(M:Crit d p c lam)

theorem shrink (z:ℂ)(hz:z∈ball (0:ℂ) 1):‖M.B z‖≤‖z‖:=
  Complex.norm_le_norm_of_mapsTo_ball M.Bd (M.Bm.mono_right ball_subset_closedBall) M.B0 (mem_ball_zero_iff.1 hz)

theorem orbit (hd:2≤d)(j:ℕ):
    M.B^[j+1] M.u∈ball (0:ℂ) 1∧‖M.B^[j+1] M.u‖≤‖M.u‖^d∧
      orbitPoint d c 0 (p*(j+1))=M.g (M.B^[j+1] M.u):=by
  have hU:M.u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 M.hu
  induction j with
  | zero=>
    simp only [Nat.zero_add,Nat.mul_one,Function.iterate_one]
    exact ⟨M.Bm hU,M.Bu.le,by simpa only [M.gu] using M.conj M.u hU⟩
  | succ j ih=>
    obtain ⟨hm,hn,he⟩:=ih
    rw [iterate_succ_apply' M.B (j+1)]
    refine ⟨M.Bm hm,(M.shrink _ hm).trans hn,?_⟩
    rw [show p*(j+1+1)=p+p*(j+1) by ring]
    change (criticalIter d c)^[p+p*(j+1)] 0=M.g (M.B (M.B^[j+1] M.u))
    rw [iterate_add_apply]
    change (criticalIter d c)^[p] (orbitPoint d c 0 (p*(j+1)))=_
    rw [he];exact M.conj _ hm

theorem multiplier_lower (hd:2≤d)(hlam:0≤lam):
    ‖M.u‖^(d-1)≤lam:=by
  let r:=‖M.u‖
  have hr:0≤r:=norm_nonneg _
  have hr1:r<1:=M.hu
  have hA:1-r^(2*d)≤(d:ℝ)*(1-r^2):=by rw [pow_mul];exact one_sub_pow_le (sq_nonneg _) (pow_le_one₀ hr hr1.le) _
  have hh:=mul_le_mul_of_nonneg_left hA hlam
  change lam*(1-‖M.u‖^(2*d))≤_ at hh
  rw [M.mult] at hh
  have hr2:r^2 < 1:=pow_lt_one₀ hr hr1 (by norm_num)
  have hdR:0 < (d:ℝ):=by exact_mod_cast (show 0 < d by omega)
  exact le_of_mul_le_mul_right (show r^(d-1)*((d:ℝ)*(1-r^2))≤lam*((d:ℝ)*(1-r^2)) by dsimp [r] at *;nlinarith) (mul_pos hdR (sub_pos.mpr hr2))

end Crit
end GeneralMultibrot.UnboundedAreaCriticalModel
