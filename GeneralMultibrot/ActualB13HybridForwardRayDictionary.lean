/- True forward phase dictionary in the SAME fixed prefix
hybrid chart. The original external phase is raised by
d^(N*m) and the model phase by d^m. Exact local conjugacy
holds on a finite sufficiently small physical ray tail
inside V0; Böttcher maps and true height reparametrization
then give the actual model phase limit and landed forward
vertex. No global model conjugacy or normalized ray motion
is assumed. This supplies the actual E forward ray family. -/
module
public import GeneralMultibrot.ActualB13HybridPreperiodicLogCone
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleReturnStraightening
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_hybrid_forward_ray_dictionary {d N:ℕ}(hd:2≤d)(hN:0<N)
    {c a x u v:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    (K:LittleReturn d c N)(J:ℂ≃ₜℂ){V0:Set ℂ}
    (hVo:IsOpen V0)(hKV:littleFill K⊆V0)
    (hConj:∀z∈V0,J ((criticalIter d c)^[N] z)=criticalIter d a (J z))
    (hImg:J '' littleFill K=filledJuliaSet d a)(hx:x∈littleFill K)
    (hu:‖u‖=1)(hv:‖v‖=1)
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x))
    (hV:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (J x)))
    (hLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>]0) (𝓝 v))
    (m:ℕ):
    let f:=criticalIter d c
    let F:=f^[N]
    let g:=criticalIter d a
    let y:=F^[m] x
    let u':=u^(d^(N*m))
    let v':=v^(d^m)
    y∈littleFill K∧J y=g^[m] (J x)∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u') (𝓝[>]0) (𝓝 y)∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v') (𝓝[>]0) (𝓝 (J y))∧
    Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u' t))) (𝓝[>]0) (𝓝 v'):=by
  intro f F g y u' v'
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let S:=rayPt (fun p=>globalChi d hd p.1 p.2) c u'
  let D:ℝ:=(d:ℝ)^(N*m)
  have hD:0<D:=by dsimp[D];positivity
  have hKs:littleFill K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hN K
    (mem_littleCycle.2 ⟨0,hN,z,hz,rfl⟩)
  have hBk:∀i:ℕ,F^[i] x∈littleFill K:=by
    intro i j
    rw[←Function.iterate_add_apply]
    exact hx _
  have hJk:∀i:ℕ,J (F^[i] x)=g^[i] (J x):=by
    intro i;induction i with
    | zero=>rfl
    | succ i ih=>rw[Function.iterate_succ_apply',Function.iterate_succ_apply',hConj _ (hKV (hBk i)),ih]
  have hyRay:Tendsto S (𝓝[>]0) (𝓝 y):=by
    have H:=image_ray_lands hd (globalChart d hd) hc hu (N*m) hRay
    have he:f^[N*m] x=y:=by dsimp[y,F];rw[Function.iterate_mul]
    change Tendsto S (𝓝[>]0) (𝓝 (f^[N*m] x)) at H
    rwa[he] at H
  have hvRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v') (𝓝[>]0) (𝓝 (J y)):=by
    rw[hJk m]
    exact image_ray_lands hd (globalChart d hd) ha hv m hV
  have hFC:Continuous F:=return_continuous d c N
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),∀i∈Finset.range (m+1),F^[i] (R t)∈V0:=by
    apply (eventually_all_finset _).2
    intro i hi
    have H:=((hFC.iterate i).continuousAt.tendsto (x:=x)).comp hRay
    exact H.eventually (hVo.mem_nhds (hKV (hBk i)))
  obtain ⟨r,hr,hr'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  have hConjI(t:ℝ)(ht:t∈Ioo 0 r):∀i≤m,g^[i] (J (R t))=J (F^[i] (R t)):=by
    intro i;induction i with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hi
      rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      exact (hConj _ (hr' ht i (Finset.mem_range.mpr (by omega)))).symm
  have hMap(t:ℝ)(ht:t∈Ioo 0 r):g^[m] (J (R t))=J (S (D*t)):=by
    rw[hConjI t ht m le_rfl]
    congr 1
    dsimp[F,f]
    rw[←Function.iterate_mul]
    exact map_iterate_ray hd (globalChart d hd) hc hu ht.1 (N*m)
  have hDom(t:ℝ)(ht:0<t):(a,J (R t))∈dynamicalDomain d:=by
    have hOut:J (R t)∈(filledJuliaSet d a)ᶜ:=by
      intro he
      obtain ⟨z,hz,hEq⟩:=hImg.symm ▸ he
      have hRfilled:R t∈filledJuliaSet d c:=J.injective hEq ▸ hKs hz
      exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht hRfilled
    change greenPotential d a 0<greenPotential d a (J (R t))
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd hOut
  have hPow(t:ℝ)(ht:t∈Ioo 0 r):
      globalPhi d hd a (J (S (D*t)))=(globalPhi d hd a (J (R t)))^(d^m):=by
    have H:=globalPhi_iterate d hd (hDom t ht.1) m
    change globalPhi d hd a (g^[m] (J (R t)))=(globalPhi d hd a (J (R t)))^(d^m) at H
    rw[hMap t ht] at H
    exact H
  have hDiv:Tendsto (fun t:ℝ=>t/D) (𝓝[>]0) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only[zero_div,id_eq] using (show Tendsto (id:ℝ→ℝ) (𝓝[>]0) (𝓝 0) from nhdsWithin_le_nhds).div_const D
    · filter_upwards[self_mem_nhdsWithin] with t ht using div_pos ht hD
  have hGoal:Tendsto (fun t=>globalPhi d hd a (J (S t))) (𝓝[>]0) (𝓝 v'):=by
    refine ((hLim.pow (d^m)).comp hDiv).congr' ?_
    filter_upwards[hDiv.eventually (Ioo_mem_nhdsGT hr)] with t ht
    have he:=hPow (t/D) ht
    rw[mul_comm D,div_mul_cancel₀ t hD.ne'] at he
    exact he.symm
  exact ⟨hBk m,hJk m,hyRay,hvRay,hGoal⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
